import argparse, ast as P, importlib, os, re, shutil, subprocess, sys, tempfile

class N: pass
class Program(N):
    def __init__(s, x): s.stmts = x
class VarDecl(N):
    def __init__(s, n, e): s.name, s.expr = n, e
class FuncDecl(N):
    def __init__(s, n, p, b): s.name, s.params, s.body = n, p, b
class Return(N):
    def __init__(s, e): s.expr = e
class If(N):
    def __init__(s, c, t, o=None): s.cond, s.then, s.otherwise = c, t, o
class While(N):
    def __init__(s, c, b): s.cond, s.body = c, b
class For(N):
    def __init__(s, v, i, b): s.var, s.iter, s.body = v, i, b
class Loop(N):
    def __init__(s, b): s.body = b
class Repeat(N):
    def __init__(s, c, b): s.count, s.body = c, b
class Until(N):
    def __init__(s, c, b): s.cond, s.body = c, b
class Break(N): pass
class Continue(N): pass
class Out(N):
    def __init__(s, p, nl=True): s.parts, s.newline = p, nl
class Import(N):
    def __init__(s, m, nat): s.module, s.is_native = m, nat
class RawBlock(N):
    def __init__(s, lang, src): s.lang, s.source = lang, src
class BinOp(N):
    def __init__(s, o, l, r): s.op, s.l, s.r = o, l, r
class UnaryOp(N):
    def __init__(s, o, e): s.op, s.e = o, e
class Num(N):
    def __init__(s, v): s.v = v
class Str(N):
    def __init__(s, v): s.v = v
class Lit(N):
    def __init__(s, v): s.v = v
class Var(N):
    def __init__(s, n): s.n = n
class Attr(N):
    def __init__(s, o, a): s.obj, s.name = o, a
class Call(N):
    def __init__(s, f, a): s.fn, s.args = f, a
class ListLit(N):
    def __init__(s, i): s.items = i
class DictLit(N):
    def __init__(s, p): s.pairs = p
class Range(N):
    def __init__(s, a, b, inc): s.start, s.end, s.inclusive = a, b, inc

_KWS = {'out','put','imp','if','elif','else','while','for','in','loop','repeat',
        'until','return','ret','brk','cont','and','or','not','mod',
        'yes','no','none','nil','true','false','c','cpp'}

class Tok:
    __slots__ = ('type','value','pos')
    def __init__(s, t, v, p=0): s.type, s.value, s.pos = t, v, p
    def __repr__(s): return f"Tok({s.type},{s.value!r})"

def _unesc(x):
    try: return P.literal_eval(x)
    except Exception: return x[1:-1]

def _scan_balanced(src, brace_pos):
    depth, i, n = 0, brace_pos, len(src)
    while i < n:
        c = src[i]
        if c in ('"', "'"):
            q = c; i += 1
            while i < n and src[i] != q:
                i += 2 if src[i] == '\\' else 1
            i += 1; continue
        if src.startswith('//', i):
            while i < n and src[i] != '\n': i += 1
            continue
        if src.startswith('/*', i):
            e = src.find('*/', i + 2)
            i = e + 2 if e >= 0 else n; continue
        if c == '{': depth += 1
        elif c == '}':
            depth -= 1
            if depth == 0: return src[brace_pos+1:i], i+1
        i += 1
    raise SyntaxError("unclosed raw block")

def tokenize(src):
    toks, pos, n = [], 0, len(src)
    while pos < n:
        ch = src[pos]
        if ch in ' \t': pos += 1; continue
        if ch == '\n': toks.append(Tok('NEWLINE','\n',pos)); pos += 1; continue
        if ch == '#':
            while pos < n and src[pos] != '\n': pos += 1
            continue
        if src.startswith('/*', pos):
            e = src.find('*/', pos+2); pos = e+2 if e >= 0 else n; continue
        if ch == 'c' or src.startswith('cpp', pos):
            word = 'cpp' if src.startswith('cpp', pos) else 'c'
            endw = pos + len(word)
            if endw >= n or not (src[endw].isalnum() or src[endw] == '_'):
                j = endw
                while j < n and src[j] in ' \t': j += 1
                if j < n and src[j] == '{':
                    body, end = _scan_balanced(src, j)
                    toks.append(Tok('RAW', (word, body), pos))
                    pos = end; continue
        if src.startswith('"""', pos):
            e = src.find('"""', pos+3)
            if e < 0: raise SyntaxError('unterminated """')
            toks.append(Tok('MULTISTR', src[pos:e+3], pos)); pos = e+3; continue
        if ch == '"':
            j = pos + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            toks.append(Tok('STRING', src[pos:j+1], pos)); pos = j+1; continue
        if ch.isdigit():
            j = pos
            while j < n and (src[j].isdigit() or src[j] == '.'): j += 1
            toks.append(Tok('NUMBER', src[pos:j], pos)); pos = j; continue
        if ch.isalpha() or ch == '_':
            j = pos
            while j < n and (src[j].isalnum() or src[j] == '_'): j += 1
            w = src[pos:j]
            toks.append(Tok('KEYWORD' if w in _KWS else 'ID', w, pos)); pos = j; continue
        m = False
        for op in ('...','..','==','!=','<=','>=','&&','||','=>'):
            if src.startswith(op, pos):
                toks.append(Tok('OP', op, pos)); pos += len(op); m = True; break
        if m: continue
        if ch in '+-*/%=<>!': toks.append(Tok('OP', ch, pos)); pos += 1; continue
        if ch == ':': toks.append(Tok('COLON', ':', pos)); pos += 1; continue
        if ch == '.': toks.append(Tok('DOT', '.', pos)); pos += 1; continue
        if ch == '{': toks.append(Tok('LBRACE', '{', pos)); pos += 1; continue
        if ch == '}': toks.append(Tok('RBRACE', '}', pos)); pos += 1; continue
        if ch == '(': toks.append(Tok('LPAREN', '(', pos)); pos += 1; continue
        if ch == ')': toks.append(Tok('RPAREN', ')', pos)); pos += 1; continue
        if ch == '[': toks.append(Tok('LBRACKET', '[', pos)); pos += 1; continue
        if ch == ']': toks.append(Tok('RBRACKET', ']', pos)); pos += 1; continue
        if ch == ',': toks.append(Tok('COMMA', ',', pos)); pos += 1; continue
        if ch == ';': toks.append(Tok('NEWLINE', '\n', pos)); pos += 1; continue
        raise SyntaxError(f"Unexpected char {ch!r} at {pos}")
    toks.append(Tok('EOF', '', n))
    return toks

class Parser:
    _PREC = {'||':1,'&&':2,'==':3,'!=':3,'<':4,'>':4,'<=':4,'>=':4,
             '+':5,'-':5,'*':6,'/':6,'%':6,'..':0,'...':0}
    _STMT = (Return,If,While,For,Loop,Repeat,Until,Break,Continue,
             Out,Import,VarDecl,FuncDecl,RawBlock)

    def __init__(s, t): s.t, s.i = t, 0
    def pk(s, k=0): return s.t[s.i+k]
    def cs(s, ty=None, v=None):
        x = s.t[s.i]
        if ty and x.type != ty: raise SyntaxError(f"expected {ty}, got {x.type} ({x.value!r})")
        if v and x.value != v: raise SyntaxError(f"expected '{v}', got '{x.value}'")
        s.i += 1; return x
    def sk(s):
        while s.pk().type == 'NEWLINE': s.i += 1

    def parse(s):
        s.sk(); st = []
        while s.pk().type != 'EOF': st.append(s.stmt()); s.sk()
        return Program(st)

    def stmt(s):
        x = s.pk()
        if x.type == 'RAW': s.cs(); return RawBlock(*x.value)
        if x.type == 'KEYWORD':
            v = x.value
            if v in ('out','put'): return s.out()
            if v == 'imp': return s.imp()
            if v in ('if','elif'): return s.iff(v)
            if v == 'while': return s.whl()
            if v == 'for': return s.fr()
            if v == 'loop': return s.lp()
            if v == 'repeat': return s.rp()
            if v == 'until': return s.ut()
            if v in ('return','ret'): s.cs(); return Return(s.expr())
            if v == 'brk': s.cs(); return Break()
            if v == 'cont': s.cs(); return Continue()
        if x.type == 'ID':
            if s.pk(1).type == 'LBRACE':
                name = s.cs('ID').value; b = s._body(); s._ar(b)
                return FuncDecl(name, [], b)
            return s.decl()
        return s.expr()

    def decl(s):
        name = s.cs('ID').value
        x = s.pk()
        if x.type == 'COLON': s.cs()
        elif x.type == 'OP' and x.value == '=': s.cs()
        else: raise SyntaxError(f"expected ':' or '=' after {name}")
        if s.pk().type == 'STRING':
            sav = s.i; pr = []
            while s.pk().type == 'STRING': pr.append(_unesc(s.cs('STRING').value))
            nxt = s.pk()
            if pr and nxt.type == 'LBRACE':
                b = s._body(); s._ar(b)
                return FuncDecl(name, pr, b)
            if pr and nxt.type == 'OP' and nxt.value == '=>':
                s.cs(); return FuncDecl(name, pr, [Return(s.expr())])
            s.i = sav
        return VarDecl(name, s.expr())

    def _ar(s, b):
        if b and not isinstance(b[-1], s._STMT): b[-1] = Return(b[-1])

    def _body(s):
        s.cs('LBRACE'); s.sk(); b = []
        while s.pk().type != 'RBRACE': b.append(s.stmt()); s.sk()
        s.cs('RBRACE'); return b

    def out(s):
        kw = s.cs('KEYWORD').value; s.cs('COLON'); pt = []
        while s.pk().type not in ('NEWLINE','EOF','RBRACE'):
            ty = s.pk().type
            if ty == 'STRING': pt.append(Str(_unesc(s.cs('STRING').value)))
            elif ty == 'MULTISTR': pt.append(Str(s.cs('MULTISTR').value[3:-3]))
            else: pt.append(s.expr())
        return Out(pt, nl=(kw == 'out'))

    def imp(s):
        s.cs('KEYWORD','imp')
        if s.pk().type == 'STRING':
            p = _unesc(s.cs('STRING').value)
            if not (p.endswith('.h') or p.endswith('.hpp')):
                raise SyntaxError(f"Native import must end with .h/.hpp, got {p!r}")
            return Import(p, True)
        return Import(s.cs('ID').value, False)

    def iff(s, kw='if'):
        s.cs('KEYWORD', kw); c = s.expr(); th = s._body(); s.sk(); o = None
        if s.pk().type == 'KEYWORD' and s.pk().value == 'elif': o = [s.iff('elif')]
        elif s.pk().type == 'KEYWORD' and s.pk().value == 'else':
            s.cs(); o = s._body()
        return If(c, th, o)

    def whl(s): s.cs('KEYWORD','while'); c = s.expr(); return While(c, s._body())
    def fr(s):
        s.cs('KEYWORD','for'); v = s.cs('ID').value; s.cs('KEYWORD','in')
        return For(v, s.expr(), s._body())
    def lp(s): s.cs('KEYWORD','loop'); return Loop(s._body())
    def rp(s): s.cs('KEYWORD','repeat'); c = s.expr(); return Repeat(c, s._body())
    def ut(s): s.cs('KEYWORD','until'); c = s.expr(); return Until(c, s._body())

    def expr(s): return s.bin(0)

    def bin(s, mp):
        l = s.un()
        while True:
            x = s.pk(); op = None
            if x.type == 'OP' and x.value in s._PREC: op = x.value; s.cs()
            elif x.type == 'KEYWORD' and x.value == 'in': op = 'in'; s.cs()
            elif x.type == 'KEYWORD' and x.value == 'not' and s.pk(1).value == 'in':
                op = 'not in'; s.cs(); s.cs()
            elif x.type == 'KEYWORD' and x.value in ('and','or','mod'):
                op = {'and':'&&','or':'||','mod':'%'}[x.value]; s.cs()
            if op is None: break
            p = s._PREC.get(op, 3)
            if p < mp: break
            r = s.bin(p + 1)
            l = Range(l, r, op == '...') if op in ('..','...') else BinOp(op, l, r)
        return l

    def un(s):
        x = s.pk()
        if x.type == 'OP' and x.value in ('-','!'): s.cs(); return UnaryOp(x.value, s.un())
        if x.type == 'KEYWORD' and x.value == 'not': s.cs(); return UnaryOp('!', s.un())
        return s.pr()

    def pr(s):
        x = s.pk()
        if x.type == 'NUMBER':
            s.cs(); return Num(float(x.value) if '.' in x.value else int(x.value))
        if x.type == 'STRING': s.cs(); return Str(_unesc(x.value))
        if x.type == 'MULTISTR': s.cs(); return Str(x.value[3:-3])
        if x.type == 'KEYWORD' and x.value in ('yes','no','none','nil','true','false'):
            s.cs()
            return Lit(True) if x.value in ('yes','true') else Lit(False) if x.value in ('no','false') else Lit(None)
        if x.type == 'LPAREN': s.cs(); e = s.expr(); s.cs('RPAREN'); return e
        if x.type == 'LBRACKET':
            s.cs(); it = []
            while s.pk().type != 'RBRACKET':
                it.append(s.expr())
                if s.pk().type == 'COMMA': s.cs()
            s.cs('RBRACKET'); return ListLit(it)
        if x.type == 'LBRACE':
            s.cs(); pr = []
            while s.pk().type != 'RBRACE':
                if s.pk().type == 'ID' and s.pk(1).type == 'COLON':
                    k = Str(s.cs('ID').value); s.cs('COLON')
                else: k = s.expr(); s.cs('COLON')
                pr.append((k, s.expr()))
                if s.pk().type == 'COMMA': s.cs()
            s.cs('RBRACE'); return DictLit(pr)
        if x.type == 'ID':
            n = Var(s.cs().value)
            while s.pk().type == 'DOT': s.cs(); n = Attr(n, s.cs('ID').value)
            if s.pk().type == 'LPAREN':
                s.cs(); a = []
                while s.pk().type != 'RPAREN':
                    a.append(s.expr())
                    if s.pk().type == 'COMMA': s.cs()
                s.cs('RPAREN'); return Call(n, a)
            return n
        raise SyntaxError(f"Unexpected {x}")

def parse(src): return Parser(tokenize(src)).parse()

_DECL_RE = re.compile(
    r'\b((?:extern\s+"C"\s+)?(?:static\s+)?(?:inline\s+)?'
    r'(?:unsigned\s+|signed\s+|const\s+|long\s+|short\s+)*'
    r'(?:int|long|short|char|float|double|void|size_t|ssize_t|bool|'
    r'uint\w*|int\w*|intptr_t|uintptr_t)'
    r'(?:\s*\*+)?)'
    r'\s+([A-Za-z_]\w*)\s*\(([^)]*)\)\s*[{;]', re.S)

def _decls(src):
    out, seen = [], set()
    for m in _DECL_RE.finditer(src):
        ret, name, args = m.group(1).strip(), m.group(2), m.group(3).strip()
        if name in seen: continue
        seen.add(name); out.append(f"{ret} {name}({args});")
    return '\n'.join(out)

def _names(src):
    return list(dict.fromkeys(m.group(2) for m in _DECL_RE.finditer(src)))

def compile_raw(blocks):
    from cffi import FFI
    c_srcs, cpp_srcs = [], []
    for lang, src in blocks:
        (cpp_srcs if lang == 'cpp' else c_srcs).append(src)
    funcs = {}
    for srcs, lang in ((c_srcs, 'c'), (cpp_srcs, 'cpp')):
        if not srcs: continue
        src = '\n'.join(srcs); ffi = FFI()
        ffi.cdef(_decls(src))
        kw = {'source_extension': '.cpp', 'extra_compile_args': ['-std=c++17']} if lang == 'cpp' else {}
        lib = ffi.verify(src, **kw)
        for name in _names(src): funcs[name] = getattr(lib, name)
    return funcs

class CFFIBridge:
    def __init__(s): s._mods = []
    def load_header(s, path):
        from cffi import FFI
        path = os.path.abspath(path)
        if not os.path.exists(path): raise FileNotFoundError(path)
        work = tempfile.mkdtemp(prefix='lt_h_')
        modname = f"_lt_h_{abs(hash(path))}"
        cdef = _decls(open(path, encoding='utf-8', errors='ignore').read())
        src = f'#include "{path}"'
        is_cpp = path.endswith('.hpp')
        kw = ", source_extension='.cpp', extra_compile_args=['-std=c++17']" if is_cpp else ""
        script = (f"from cffi import FFI\nf=FFI()\nf.cdef({cdef!r})\n"
                  f"f.set_source({modname!r},{src!r}{kw})\nf.compile(verbose=False)\n")
        bp = os.path.join(work, 'b.py'); open(bp, 'w').write(script)
        subprocess.run([sys.executable, bp], cwd=work, check=True)
        sys.path.insert(0, work)
        try: mod = __import__(modname)
        finally: sys.path.pop(0)
        s._mods.append(mod); return mod
    def get_functions(s, mod):
        return {n: getattr(mod.lib, n) for n in dir(mod.lib)
                if not n.startswith('_') and callable(getattr(mod.lib, n))}

class _Env:
    __slots__ = ('v','p')
    def __init__(s, p=None): s.v, s.p = {}, p
    def get(s, n):
        if n in s.v: return s.v[n]
        if s.p: return s.p.get(n)
        raise NameError(f"undefined: {n}")
    def set(s, n, x): s.v[n] = x

class _RetSig(Exception):
    def __init__(s, v): s.v = v

class Interpreter:
    def __init__(s):
        s.global_env = _Env(); s.cffi = None; s.raw_done = False; s.raw_blocks = []

    def run(s, prog):
        s.raw_blocks = s._collect_raw(prog)
        try: s._block(prog.stmts, s.global_env)
        except _RetSig: pass

    def _collect_raw(s, node):
        out = []
        def visit(n):
            if isinstance(n, RawBlock): out.append(n)
            for a in ('stmts','body','then','otherwise'):
                v = getattr(n, a, None)
                if isinstance(v, list):
                    for x in v: visit(x)
        visit(node); return out

    def _block(s, stmts, env):
        for x in stmts: s._exec(x, env)

    def _exec(s, node, env):
        if isinstance(node, VarDecl): env.set(node.name, s._ev(node.expr, env))
        elif isinstance(node, FuncDecl): env.set(node.name, ('fn', node, env))
        elif isinstance(node, Return): raise _RetSig(s._ev(node.expr, env))
        elif isinstance(node, If):
            if s._ev(node.cond, env): s._block(node.then, env)
            elif node.otherwise: s._block(node.otherwise, env)
        elif isinstance(node, While):
            while s._ev(node.cond, env):
                try: s._block(node.body, env)
                except Break: break
                except Continue: continue
        elif isinstance(node, For):
            for v in s._ev(node.iter, env):
                env.set(node.var, v)
                try: s._block(node.body, env)
                except Break: break
                except Continue: continue
        elif isinstance(node, Loop):
            while True:
                try: s._block(node.body, env)
                except Break: break
                except Continue: continue
        elif isinstance(node, Repeat):
            for _ in range(int(s._ev(node.count, env))):
                try: s._block(node.body, env)
                except Break: break
                except Continue: continue
        elif isinstance(node, Until):
            while True:
                try: s._block(node.body, env)
                except Break: break
                except Continue: pass
                if s._ev(node.cond, env): break
        elif isinstance(node, Break): raise Break()
        elif isinstance(node, Continue): raise Continue()
        elif isinstance(node, Out):
            end = '\n' if node.newline else ''
            print(*[s._ev(p, env) for p in node.parts], sep='', end=end)
        elif isinstance(node, Import):
            if node.is_native:
                if s.cffi is None: s.cffi = CFFIBridge()
                mod = s.cffi.load_header(node.module)
                s.global_env.v.update(s.cffi.get_functions(mod))
            else:
                s.global_env.set(node.module, importlib.import_module(node.module))
        elif isinstance(node, RawBlock):
            if not s.raw_done:
                s.raw_done = True
                if s.raw_blocks:
                    s.global_env.v.update(compile_raw([(b.lang, b.source) for b in s.raw_blocks]))
        else: s._ev(node, env)

    def _ev(s, node, env):
        if isinstance(node, Num): return node.v
        if isinstance(node, Str): return node.v
        if isinstance(node, Lit): return node.v
        if isinstance(node, Var): return env.get(node.n)
        if isinstance(node, Attr): return getattr(s._ev(node.obj, env), node.name)
        if isinstance(node, BinOp):
            l, r = s._ev(node.l, env), s._ev(node.r, env)
            return {
                '+': lambda a,b: a+b, '-': lambda a,b: a-b, '*': lambda a,b: a*b,
                '/': lambda a,b: a/b, '%': lambda a,b: a%b,
                '==': lambda a,b: a==b, '!=': lambda a,b: a!=b,
                '<': lambda a,b: a<b, '>': lambda a,b: a>b,
                '<=': lambda a,b: a<=b, '>=': lambda a,b: a>=b,
                '&&': lambda a,b: a and b, '||': lambda a,b: a or b,
                'in': lambda a,b: a in b, 'not in': lambda a,b: a not in b,
            }[node.op](l, r)
        if isinstance(node, UnaryOp):
            v = s._ev(node.e, env)
            return -v if node.op == '-' else not v
        if isinstance(node, Call):
            fn = s._ev(node.fn, env)
            args = [s._ev(a, env) for a in node.args]
            if isinstance(fn, tuple) and fn[0] == 'fn':
                _, d, clo = fn
                new = _Env(clo)
                for p, a in zip(d.params, args): new.set(p, a)
                try: s._block(d.body, new)
                except _RetSig as r: return r.v
                return None
            return fn(*args)
        if isinstance(node, ListLit): return [s._ev(x, env) for x in node.items]
        if isinstance(node, DictLit):
            return {s._ev(k, env): s._ev(v, env) for k, v in node.pairs}
        if isinstance(node, Range):
            st = int(s._ev(node.start, env)); en = int(s._ev(node.end, env))
            return list(range(st, en + (1 if node.inclusive else 0)))
        raise TypeError(f"unknown: {type(node).__name__}")

_RUNTIME = '''\
import os as _o, subprocess as _s, sys as _sy, tempfile as _t, re as _re
_lt_raw_cache = {}
_DECL_RE = _re.compile(
    r'\\b((?:extern\\s+"C"\\s+)?(?:static\\s+)?(?:inline\\s+)?'
    r'(?:unsigned\\s+|signed\\s+|const\\s+|long\\s+|short\\s+)*'
    r'(?:int|long|short|char|float|double|void|size_t|ssize_t|bool|'
    r'uint\\w*|int\\w*|intptr_t|uintptr_t)(?:\\s*\\*+)?)'
    r'\\s+([A-Za-z_]\\w*)\\s*\\(([^)]*)\\)\\s*[{;]', _re.S)

def __lt_decls__(src):
    out, seen = [], set()
    for m in _DECL_RE.finditer(src):
        n = m.group(2)
        if n in seen: continue
        seen.add(n); out.append(m.group(1).strip() + " " + n + "(" + m.group(3).strip() + ");")
    return "\\n".join(out)

def __lt_names__(src):
    return list(dict.fromkeys(m.group(2) for m in _DECL_RE.finditer(src)))

def __lt_load_raw__(lang, src):
    if lang in _lt_raw_cache: return _lt_raw_cache[lang]
    from cffi import FFI
    ffi = FFI(); ffi.cdef(__lt_decls__(src))
    kw = {"source_extension": ".cpp", "extra_compile_args": ["-std=c++17"]} if lang == "cpp" else {}
    lib = ffi.verify(src, **kw)
    for n in __lt_names__(src): globals()[n] = getattr(lib, n)
    _lt_raw_cache[lang] = lib; return lib

def __lt_load_header__(path):
    from cffi import FFI
    path = _o.path.abspath(path)
    if not _o.path.exists(path): raise FileNotFoundError(path)
    work = _t.mkdtemp(prefix="lt_h_"); modname = "_lt_h_" + str(abs(hash(path)))
    cdef = __lt_decls__(open(path, encoding="utf-8", errors="ignore").read())
    src = '#include "' + path + '"'; cpp = path.endswith(".hpp")
    kw = ", source_extension='.cpp', extra_compile_args=['-std=c++17']" if cpp else ""
    script = ("from cffi import FFI\\nf=FFI()\\nf.cdef(" + repr(cdef) + ")\\n"
              "f.set_source(" + repr(modname) + "," + repr(src) + kw + ")\\nf.compile(verbose=False)\\n")
    bp = _o.path.join(work, "b.py"); open(bp, "w").write(script)
    _s.run([_sy.executable, bp], cwd=work, check=True)
    _sy.path.insert(0, work)
    try: mod = __import__(modname)
    finally: _sy.path.pop(0)
    for n in dir(mod.lib):
        if not n.startswith("_"):
            a = getattr(mod.lib, n)
            if callable(a): globals()[n] = a
    return mod
'''

class PyCompiler:
    def compile(s, prog, embed=True):
        body = [s._st(x) for x in prog.stmts] or [P.Pass()]
        code = P.unparse(P.Module(body=body, type_ignores=[]))
        if embed and s._needs_rt(prog): return _RUNTIME + '\n' + code
        return code

    def _needs_rt(s, node):
        if isinstance(node, RawBlock): return True
        if isinstance(node, Import) and node.is_native: return True
        for a in ('stmts','body','then','otherwise'):
            v = getattr(node, a, None)
            if isinstance(v, list) and any(s._needs_rt(x) for x in v): return True
        return False

    def _st(s, node):
        if isinstance(node, VarDecl):
            return P.Assign(targets=[P.Name(id=node.name, ctx=P.Store())], value=s._ex(node.expr))
        if isinstance(node, FuncDecl):
            body = [s._st(x) for x in node.body] or [P.Pass()]
            return P.FunctionDef(
                name=node.name,
                args=P.arguments(posonlyargs=[], args=[P.arg(arg=p) for p in node.params],
                                 vararg=None, kwonlyargs=[], kw_defaults=[],
                                 kwarg=None, defaults=[]),
                body=body, decorator_list=[])
        if isinstance(node, Return): return P.Return(value=s._ex(node.expr))
        if isinstance(node, If):
            return P.If(test=s._ex(node.cond),
                        body=[s._st(x) for x in node.then] or [P.Pass()],
                        orelse=[s._st(x) for x in (node.otherwise or [])])
        if isinstance(node, While):
            return P.While(test=s._ex(node.cond),
                           body=[s._st(x) for x in node.body] or [P.Pass()], orelse=[])
        if isinstance(node, For):
            return P.For(target=P.Name(id=node.var, ctx=P.Store()),
                         iter=s._ex(node.iter),
                         body=[s._st(x) for x in node.body] or [P.Pass()], orelse=[])
        if isinstance(node, Loop):
            return P.While(test=P.Constant(value=True),
                           body=[s._st(x) for x in node.body] or [P.Pass()], orelse=[])
        if isinstance(node, Repeat):
            return P.For(target=P.Name(id='__lt_r', ctx=P.Store()),
                         iter=P.Call(func=P.Name(id='range', ctx=P.Load()),
                                     args=[P.Call(func=P.Name(id='int', ctx=P.Load()),
                                                  args=[s._ex(node.count)], keywords=[])], keywords=[]),
                         body=[s._st(x) for x in node.body] or [P.Pass()], orelse=[])
        if isinstance(node, Until):
            return P.While(test=P.UnaryOp(op=P.Not(), operand=s._ex(node.cond)),
                           body=[s._st(x) for x in node.body] or [P.Pass()], orelse=[])
        if isinstance(node, Break): return P.Break()
        if isinstance(node, Continue): return P.Continue()
        if isinstance(node, Out):
            end = '\n' if node.newline else ''
            return P.Expr(value=P.Call(
                func=P.Name(id='print', ctx=P.Load()),
                args=[s._ex(p) for p in node.parts],
                keywords=[P.keyword(arg='sep', value=P.Constant(value='')),
                          P.keyword(arg='end', value=P.Constant(value=end))]))
        if isinstance(node, Import):
            if node.is_native: return P.parse(f'__lt_load_header__({node.module!r})').body[0]
            return P.Import(names=[P.alias(name=node.module, asname=None)])
        if isinstance(node, RawBlock):
            return P.parse(f'__lt_load_raw__({node.lang!r},{node.source!r})').body[0]
        return P.Expr(value=s._ex(node))

    def _ex(s, node):
        if isinstance(node, Num): return P.Constant(value=node.v)
        if isinstance(node, Str): return P.Constant(value=node.v)
        if isinstance(node, Lit): return P.Constant(value=node.v)
        if isinstance(node, Var): return P.Name(id=node.n, ctx=P.Load())
        if isinstance(node, Attr): return P.Attribute(value=s._ex(node.obj), attr=node.name, ctx=P.Load())
        if isinstance(node, BinOp):
            op = {'+':P.Add(),'-':P.Sub(),'*':P.Mult(),'/':P.Div(),'%':P.Mod(),
                  '==':P.Eq(),'!=':P.NotEq(),'<':P.Lt(),'>':P.Gt(),
                  '<=':P.LtE(),'>=':P.GtE(),'&&':P.And(),'||':P.Or(),
                  'in':P.In(),'not in':P.NotIn()}[node.op]
            return P.BinOp(left=s._ex(node.l), op=op, right=s._ex(node.r))
        if isinstance(node, UnaryOp):
            return P.UnaryOp(op=P.USub() if node.op == '-' else P.Not(), operand=s._ex(node.e))
        if isinstance(node, Call):
            return P.Call(func=s._ex(node.fn), args=[s._ex(a) for a in node.args], keywords=[])
        if isinstance(node, ListLit):
            return P.List(elts=[s._ex(x) for x in node.items], ctx=P.Load())
        if isinstance(node, DictLit):
            return P.Dict(keys=[s._ex(k) for k, _ in node.pairs],
                          values=[s._ex(v) for _, v in node.pairs])
        if isinstance(node, Range):
            st, en = s._ex(node.start), s._ex(node.end)
            if node.inclusive:
                return P.Call(func=P.Name(id='range', ctx=P.Load()),
                              args=[st, P.BinOp(left=en, op=P.Add(), right=P.Constant(value=1))],
                              keywords=[])
            return P.Call(func=P.Name(id='range', ctx=P.Load()), args=[st, en], keywords=[])
        raise TypeError(f"unknown expr: {type(node).__name__}")

class BinCompiler:
    def compile(s, src, output='lite_out'):
        py = PyCompiler().compile(parse(src), embed=True)
        work = tempfile.mkdtemp(prefix='lt_bin_')
        main = os.path.join(work, 'lt_main.py')
        open(main, 'w', encoding='utf-8').write(py)
        cmd = [sys.executable, '-m', 'nuitka', '--standalone', '--onefile',
               '--output-filename=' + output, main]
        subprocess.run(cmd, cwd=work, check=True)
        built = os.path.join(work, output + ('.exe' if os.name == 'nt' else ''))
        if os.path.exists(built):
            dst = os.path.abspath(output + ('.exe' if os.name == 'nt' else ''))
            shutil.copy2(built, dst)
            print(f"[Liteython] binary -> {dst}"); return dst
        return built

def main(argv=None):
    p = argparse.ArgumentParser(prog='liteython')
    sub = p.add_subparsers(dest='cmd', required=True)
    sp = sub.add_parser('run'); sp.add_argument('file')
    sp = sub.add_parser('compile'); sp.add_argument('file'); sp.add_argument('-o', '--output')
    sp = sub.add_parser('build'); sp.add_argument('file'); sp.add_argument('-o', '--output', default='lite_out')
    a = p.parse_args(argv)
    try:
        src = open(a.file, encoding='utf-8').read()
        if a.cmd == 'run': Interpreter().run(parse(src))
        elif a.cmd == 'compile':
            code = PyCompiler().compile(parse(src), embed=True)
            if a.output: open(a.output, 'w', encoding='utf-8').write(code); print(f"[Liteython] -> {a.output}")
            else: print(code)
        elif a.cmd == 'build': BinCompiler().compile(src, a.output)
    except SyntaxError as e:
        print(f"[Liteython] syntax error: {e}", file=sys.stderr); sys.exit(1)
    except Exception as e:
        print(f"[Liteython] {type(e).__name__}: {e}", file=sys.stderr); sys.exit(1)

if __name__ == '__main__':
    main()