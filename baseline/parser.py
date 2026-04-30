

import re
from baseline import (
    Formula, Predicate, Not, And, Or, Implies, ForAll, Exists
)

# ─────────────────────────────────────────────────────────────────────────────
# Tokeniser
# ─────────────────────────────────────────────────────────────────────────────

TOKEN_RE = re.compile(r"""
    \s*(?:
        (forall|exists|Forall|Exists|FORALL|EXISTS)  # quantifier keywords
      | ([A-Za-z_][A-Za-z0-9_]*)                     # identifier
      | (\d+)                                         # number (treated as const)
      | (->|<->|\|-)                                  # multi-char operators
      | ([&|~\-.()\[\],])                             # single-char tokens
    )\s*
""", re.VERBOSE)

def tokenise(text):
    tokens = []
    pos = 0
    while pos < len(text):
        m = TOKEN_RE.match(text, pos)
        if not m:
            raise SyntaxError(f"Unexpected character at position {pos}: {text[pos]!r}")
        tok = m.group(1) or m.group(2) or m.group(3) or m.group(4) or m.group(5)
        if tok:
            tokens.append(tok.lower() if tok in ('forall','exists','Forall','Exists','FORALL','EXISTS') else tok)
        pos = m.end()
    return tokens


# ─────────────────────────────────────────────────────────────────────────────
# Recursive-descent parser
# ─────────────────────────────────────────────────────────────────────────────

class Parser:
    def __init__(self, tokens):
        self.tokens = tokens
        self.pos    = 0

    def peek(self):
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def consume(self, expected=None):
        tok = self.peek()
        if expected and tok != expected:
            raise SyntaxError(f"Expected {expected!r} but got {tok!r}")
        self.pos += 1
        return tok

    # ── Top-level: implication (right-associative) ────────────────────────────
    def parse_implies(self):
        left = self.parse_or()
        if self.peek() == '->':
            self.consume('->')
            right = self.parse_implies()          # right-assoc
            return Implies(left, right)
        return left

    # ── Disjunction ───────────────────────────────────────────────────────────
    def parse_or(self):
        left = self.parse_and()
        while self.peek() == '|':
            self.consume('|')
            right = self.parse_and()
            left  = Or(left, right)
        return left

    # ── Conjunction ───────────────────────────────────────────────────────────
    def parse_and(self):
        left = self.parse_unary()
        while self.peek() == '&':
            self.consume('&')
            right = self.parse_unary()
            left  = And(left, right)
        return left

    # ── Negation / quantifiers / atom ─────────────────────────────────────────
    def parse_unary(self):
        tok = self.peek()

        # Negation: ~ or -
        if tok in ('~', '-'):
            self.consume()
            return Not(self.parse_unary())

        # Universal: forall x. φ
        if tok == 'forall':
            self.consume('forall')
            var = self.consume()
            self.consume('.')
            body = self.parse_implies()
            return ForAll(var, body)

        # Existential: exists x. φ
        if tok == 'exists':
            self.consume('exists')
            var = self.consume()
            self.consume('.')
            body = self.parse_implies()
            return Exists(var, body)

        # Parenthesised sub-formula
        if tok == '(':
            self.consume('(')
            f = self.parse_implies()
            self.consume(')')
            return f

        # Atom / Predicate
        return self.parse_atom()

    # ── Atom: Name  or  Name(arg, arg, ...) ──────────────────────────────────
    def parse_atom(self):
        name = self.consume()
        if name is None:
            raise SyntaxError("Unexpected end of formula")
        if not re.match(r'^[A-Za-z_][A-Za-z0-9_]*$', name) and not name.isdigit():
            raise SyntaxError(f"Expected identifier, got {name!r}")

        if self.peek() == '(':
            self.consume('(')
            args = []
            if self.peek() != ')':
                args.append(self.consume())          # first arg
                while self.peek() == ',':
                    self.consume(',')
                    args.append(self.consume())      # subsequent args
            self.consume(')')
            return Predicate(name, args)

        # Zero-argument predicate (propositional atom)
        return Predicate(name, [])


# ─────────────────────────────────────────────────────────────────────────────
# Public API
# ─────────────────────────────────────────────────────────────────────────────

def parse_formula(text):
    """Parse a single formula string → Formula AST."""
    tokens = tokenise(text.strip())
    if not tokens:
        raise SyntaxError("Empty formula")
    p = Parser(tokens)
    f = p.parse_implies()
    if p.peek() is not None:
        raise SyntaxError(f"Unexpected token after formula: {p.peek()!r}")
    return f


def parse_sequent(line):
    """
    Parse a sequent line of the form:
        gamma1, gamma2 |- delta1, delta2
    Returns (gamma_list, delta_list).
    The |- separator is required.
    """
    if '|-' not in line:
        raise SyntaxError(f"Sequent must contain '|-': {line!r}")

    left_str, right_str = line.split('|-', 1)

    def parse_formula_list(s):
        s = s.strip()
        if not s:
            return []
        # Split on top-level commas only (not inside parentheses)
        parts = []
        depth = 0
        current = []
        for ch in s:
            if ch == '(':
                depth += 1; current.append(ch)
            elif ch == ')':
                depth -= 1; current.append(ch)
            elif ch == ',' and depth == 0:
                parts.append(''.join(current).strip())
                current = []
            else:
                current.append(ch)
        if current:
            parts.append(''.join(current).strip())
        return [parse_formula(p) for p in parts if p]

    gamma = parse_formula_list(left_str)
    delta = parse_formula_list(right_str)
    return gamma, delta


def parse_file(filepath):
    """
    Read a dataset file.  Returns a list of:
        { 'line': int, 'raw': str, 'gamma': [...], 'delta': [...] }
    Skips blank lines and lines starting with #.
    Raises SyntaxError with line number on parse failures.
    """
    sequents = []
    with open(filepath, 'r', encoding='utf-8') as fh:
        for lineno, raw in enumerate(fh, 1):
            line = raw.strip()
            if not line or line.startswith('#'):
                continue
            try:
                gamma, delta = parse_sequent(line)
                sequents.append({'line': lineno, 'raw': line,
                                 'gamma': gamma, 'delta': delta})
            except SyntaxError as e:
                raise SyntaxError(f"Line {lineno}: {e}") from e
    return sequents


# ─────────────────────────────────────────────────────────────────────────────
# Quick self-test
# ─────────────────────────────────────────────────────────────────────────────

if __name__ == '__main__':
    tests = [
        "A(x) |- A(x)",
        "A & B |- A",
        "A |- A | B",
        "|- A -> A",
        "A -> B, A |- B",
        "forall x. (Human(x) -> Mortal(x)), Human(Socrates) |- Mortal(Socrates)",
        "Human(Socrates) |- exists x. Human(x)",
        "exists x. Human(x), forall x. (Human(x) -> Mortal(x)) |- exists x. Mortal(x)",
        "# this is a comment — should not appear",
    ]
    for t in tests:
        if t.startswith('#'):
            print(f"  (skipping comment line)")
            continue
        g, d = parse_sequent(t)
        print(f"  OK  Γ={g}  Δ={d}")