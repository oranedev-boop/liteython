from liteython import parse, Interpreter


def test_parse_var():
    prog = parse('x : 1\n')
    assert len(prog.stmts) == 1


def test_run_out(capsys):
    Interpreter().run(parse('out :"hello"\n'))
    assert capsys.readouterr().out == "hello\n"


def test_arithmetic(capsys):
    Interpreter().run(parse('x : 3\ny : 4\nout :x + y\n'))
    assert capsys.readouterr().out == "7\n"
