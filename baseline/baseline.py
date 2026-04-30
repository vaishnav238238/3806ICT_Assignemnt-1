class Formula: pass


class Predicate(Formula):
    def __init__(self, name, args):
        self.name = name
        self.args = list(args)

    def __eq__(self, o):
        return isinstance(o, Predicate) and self.name == o.name and self.args == o.args

    def __hash__(self):
        return hash((self.name, tuple(self.args)))

    def __repr__(self):
        return f"{self.name}({', '.join(self.args)})" if self.args else self.name


class Not(Formula):
    def __init__(self, f): self.formula = f
    def __repr__(self): return f"¬{self.formula}"


class And(Formula):
    def __init__(self, l, r): self.left, self.right = l, r
    def __repr__(self): return f"({self.left} ∧ {self.right})"


class Or(Formula):
    def __init__(self, l, r): self.left, self.right = l, r
    def __repr__(self): return f"({self.left} ∨ {self.right})"


class Implies(Formula):
    def __init__(self, l, r): self.left, self.right = l, r
    def __repr__(self): return f"({self.left} → {self.right})"


class ForAll(Formula):
    def __init__(self, v, f): self.var, self.formula = v, f
    def __repr__(self): return f"∀{self.var}.{self.formula}"


class Exists(Formula):
    def __init__(self, v, f): self.var, self.formula = v, f
    def __repr__(self): return f"∃{self.var}.{self.formula}"


# ---------------- SUBSTITUTION ----------------

def substitute(formula, var, term):
    if isinstance(formula, Predicate):
        return Predicate(formula.name, [term if a == var else a for a in formula.args])

    if isinstance(formula, Not):
        return Not(substitute(formula.formula, var, term))

    if isinstance(formula, And):
        return And(substitute(formula.left, var, term),
                   substitute(formula.right, var, term))

    if isinstance(formula, Or):
        return Or(substitute(formula.left, var, term),
                  substitute(formula.right, var, term))

    if isinstance(formula, Implies):
        return Implies(substitute(formula.left, var, term),
                       substitute(formula.right, var, term))

    if isinstance(formula, ForAll):
        if formula.var == var:
            return formula
        return ForAll(formula.var, substitute(formula.formula, var, term))

    if isinstance(formula, Exists):
        if formula.var == var:
            return formula
        return Exists(formula.var, substitute(formula.formula, var, term))

    return formula


# ---------------- TERM MANAGEMENT ----------------

_counter = 0

def fresh_term():
    global _counter
    _counter += 1
    return f"c{_counter}"


def collect_terms(gamma, delta):
    terms = set()
    for f in gamma + delta:
        if isinstance(f, Predicate):
            terms.update(f.args)
    return terms if terms else {"c0"}  # default term


# ---------------- PROVER ----------------

def prove(gamma, delta, used_terms, depth=0, max_depth=30):
    if depth > max_depth:
        return False

    # --------------------------------------------------
    # 1. CLOSING RULES: ID (T, ⊥R simplified as ID here)
    # --------------------------------------------------
    for g in gamma:
        if g in delta:
            return True

    # --------------------------------------------------
    # 2. NON-BRANCHING RULES
    # (∧L, ∨R, ¬L, ¬R)
    # --------------------------------------------------

    # ∧L
    for f in gamma:
        if isinstance(f, And):
            new_gamma = [x for x in gamma if x != f] + [f.left, f.right]
            if prove(new_gamma, delta, used_terms, depth+1):
                return True

    # ∨R
    for f in delta:
        if isinstance(f, Or):
            new_delta = [x for x in delta if x != f] + [f.left, f.right]
            if prove(gamma, new_delta, used_terms, depth+1):
                return True

    # ¬L
    for f in gamma:
        if isinstance(f, Not):
            new_gamma = [x for x in gamma if x != f]
            if prove(new_gamma, delta + [f.formula], used_terms, depth+1):
                return True

    # ¬R
    for f in delta:
        if isinstance(f, Not):
            new_delta = [x for x in delta if x != f]
            if prove(gamma + [f.formula], new_delta, used_terms, depth+1):
                return True

    # →R
    for f in delta:
        if isinstance(f, Implies):
            new_delta = [x for x in delta if x != f] + [f.right]
            if prove(gamma + [f.left], new_delta, used_terms, depth+1):
                return True

    # --------------------------------------------------
    # 3. BRANCHING RULES
    # (∧R, ∨L, →L)
    # --------------------------------------------------

    # ∧R
    for f in delta:
        if isinstance(f, And):
            rest = [x for x in delta if x != f]
            if (
                prove(gamma, rest + [f.left], used_terms, depth+1) and
                prove(gamma, rest + [f.right], used_terms, depth+1)
            ):
                return True

    # ∨L
    for f in gamma:
        if isinstance(f, Or):
            rest = [x for x in gamma if x != f]
            if (
                prove(rest + [f.left], delta, used_terms, depth+1) and
                prove(rest + [f.right], delta, used_terms, depth+1)
            ):
                return True

    # →L
    for f in gamma:
        if isinstance(f, Implies):
            rest = [x for x in gamma if x != f]
            if (
                prove(rest, delta + [f.left], used_terms, depth+1) and
                prove(rest + [f.right], delta, used_terms, depth+1)
            ):
                return True

    # --------------------------------------------------
    # 4. QUANTIFIER RULES (controlled reuse)
    # (∀L, ∃R)
    # --------------------------------------------------

    # ∀L (use existing terms)
    for f in gamma:
        if isinstance(f, ForAll):
            for t in used_terms:
                new_formula = substitute(f.formula, f.var, t)
                if new_formula not in gamma:
                    if prove(gamma + [new_formula], delta, used_terms, depth+1):
                        return True

    # ∃R (use existing terms)
    for f in delta:
        if isinstance(f, Exists):
            for t in used_terms:
                new_formula = substitute(f.formula, f.var, t)
                if new_formula not in delta:
                    if prove(gamma, delta + [new_formula], used_terms, depth+1):
                        return True

    # --------------------------------------------------
    # 5. FRESH TERM RULES
    # (∀R, ∃L)
    # --------------------------------------------------

    # ∀R
    for f in delta:
        if isinstance(f, ForAll):
            t = fresh_term()
            new_terms = used_terms | {t}
            new_delta = [x for x in delta if x != f] + [
                substitute(f.formula, f.var, t)
            ]
            if prove(gamma, new_delta, new_terms, depth+1):
                return True

    # ∃L
    for f in gamma:
        if isinstance(f, Exists):
            t = fresh_term()
            new_terms = used_terms | {t}
            new_gamma = [x for x in gamma if x != f] + [
                substitute(f.formula, f.var, t)
            ]
            if prove(new_gamma, delta, new_terms, depth+1):
                return True

    # --------------------------------------------------
    # 6. STOP (no rule applicable)
    # --------------------------------------------------
    return False
# ---------------- ENTRY ----------------

def check(gamma, delta, max_depth=30):
    global _counter
    _counter = 0
    terms = collect_terms(gamma, delta)
    return prove(gamma, delta, terms, depth=0, max_depth=max_depth)

# ---------------- TEST ----------------

if __name__ == "__main__":
    A = Predicate("A", ["x"])

    print("Test: A ⊢ A")
    print(check([A], [A]))  # True
