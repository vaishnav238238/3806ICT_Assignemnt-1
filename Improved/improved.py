class Formula: pass

class Predicate(Formula):
    def __init__(self, name, args): self.name=name; self.args=list(args)
    def __eq__(self,o): return isinstance(o,Predicate) and self.name==o.name and self.args==o.args
    def __hash__(self): return hash((self.name,tuple(self.args)))
    def __repr__(self): return f"{self.name}({', '.join(self.args)})" if self.args else self.name

class Not(Formula):
    def __init__(self,f): self.formula=f
    def __eq__(self,o): return isinstance(o,Not) and self.formula==o.formula
    def __hash__(self): return hash(('Not',self.formula))
    def __repr__(self): return f"¬{self.formula}"

class And(Formula):
    def __init__(self,l,r): self.left,self.right=l,r
    def __eq__(self,o): return isinstance(o,And) and self.left==o.left and self.right==o.right
    def __hash__(self): return hash(('And',self.left,self.right))
    def __repr__(self): return f"({self.left} ∧ {self.right})"

class Or(Formula):
    def __init__(self,l,r): self.left,self.right=l,r
    def __eq__(self,o): return isinstance(o,Or) and self.left==o.left and self.right==o.right
    def __hash__(self): return hash(('Or',self.left,self.right))
    def __repr__(self): return f"({self.left} ∨ {self.right})"

class Implies(Formula):
    def __init__(self,l,r): self.left,self.right=l,r
    def __eq__(self,o): return isinstance(o,Implies) and self.left==o.left and self.right==o.right
    def __hash__(self): return hash(('Implies',self.left,self.right))
    def __repr__(self): return f"({self.left} → {self.right})"

class ForAll(Formula):
    def __init__(self,v,f): self.var,self.formula=v,f
    def __eq__(self,o): return isinstance(o,ForAll) and self.var==o.var and self.formula==o.formula
    def __hash__(self): return hash(('ForAll',self.var,self.formula))
    def __repr__(self): return f"∀{self.var}.{self.formula}"

class Exists(Formula):
    def __init__(self,v,f): self.var,self.formula=v,f
    def __eq__(self,o): return isinstance(o,Exists) and self.var==o.var and self.formula==o.formula
    def __hash__(self): return hash(('Exists',self.var,self.formula))
    def __repr__(self): return f"∃{self.var}.{self.formula}"


# ── Substitution ──
def substitute(f,var,t):
    if isinstance(f,Predicate):
        return Predicate(f.name,[t if a==var else a for a in f.args])
    if isinstance(f,Not): return Not(substitute(f.formula,var,t))
    if isinstance(f,And): return And(substitute(f.left,var,t), substitute(f.right,var,t))
    if isinstance(f,Or): return Or(substitute(f.left,var,t), substitute(f.right,var,t))
    if isinstance(f,Implies): return Implies(substitute(f.left,var,t), substitute(f.right,var,t))
    if isinstance(f,ForAll):
        if f.var==var: return f
        return ForAll(f.var, substitute(f.formula,var,t))
    if isinstance(f,Exists):
        if f.var==var: return f
        return Exists(f.var, substitute(f.formula,var,t))
    return f


# ── Term collection ──
def collect_terms(forms):
    terms=set()
    def walk(f):
        if isinstance(f,Predicate):
            terms.update(f.args)
        elif isinstance(f,Not): walk(f.formula)
        elif isinstance(f,(And,Or,Implies)):
            walk(f.left); walk(f.right)
    for f in forms: walk(f)
    return terms or {"c0"}


_fresh=0
def fresh_term():
    global _fresh
    _fresh+=1
    return f"sk{_fresh}"

def prove(gamma, delta, depth=0, max_depth=30, visited=None):
    if depth > max_depth:
        return False

    if visited is None:
        visited = set()

    if not hasattr(prove, "memo"):
        prove.memo = {}

    key = (frozenset(gamma), frozenset(delta))

    # Memoization
    if key in prove.memo:
        return prove.memo[key]

    # Loop prevention
    if key in visited:
        return False
    visited.add(key)

    # Identity
    for g in gamma:
        if g in delta:
            prove.memo[key] = True
            return True

    # ───────────── FAST RULE ORDER ─────────────

    # →R
    for f in delta:
        if isinstance(f, Implies):
            result = prove(
                gamma + [f.left],
                [x for x in delta if x != f] + [f.right],
                depth + 1, max_depth, visited
            )
            prove.memo[key] = result
            return result

    # ¬ rules
    for f in gamma:
        if isinstance(f, Not):
            if prove([x for x in gamma if x != f],
                     delta + [f.formula],
                     depth + 1, max_depth, visited):
                prove.memo[key] = True
                return True

    for f in delta:
        if isinstance(f, Not):
            if prove(gamma + [f.formula],
                     [x for x in delta if x != f],
                     depth + 1, max_depth, visited):
                prove.memo[key] = True
                return True

    # ∧L
    for f in gamma:
        if isinstance(f, And):
            if prove([x for x in gamma if x != f] + [f.left, f.right],
                     delta, depth + 1, max_depth, visited):
                prove.memo[key] = True
                return True

    # ∨R
    for f in delta:
        if isinstance(f, Or):
            if prove(gamma,
                     [x for x in delta if x != f] + [f.left, f.right],
                     depth + 1, max_depth, visited):
                prove.memo[key] = True
                return True

    # ───────────── BRANCHING ─────────────

    for f in delta:
        if isinstance(f, And):
            rest = [x for x in delta if x != f]
            result = (
                prove(gamma, rest + [f.left], depth + 1, max_depth, visited)
                and
                prove(gamma, rest + [f.right], depth + 1, max_depth, visited)
            )
            prove.memo[key] = result
            return result

    for f in gamma:
        if isinstance(f, Or):
            rest = [x for x in gamma if x != f]
            result = (
                prove(rest + [f.left], delta, depth + 1, max_depth, visited)
                and
                prove(rest + [f.right], delta, depth + 1, max_depth, visited)
            )
            prove.memo[key] = result
            return result

    for f in gamma:
        if isinstance(f, Implies):
            rest = [x for x in gamma if x != f]
            result = (
                prove(rest, delta + [f.left], depth + 1, max_depth, visited)
                and
                prove(rest + [f.right], delta, depth + 1, max_depth, visited)
            )
            prove.memo[key] = result
            return result

    # ───────────── QUANTIFIERS (BALANCED) ─────────────

    terms = list(collect_terms(gamma + delta))

    
    limited_terms = terms[:2]

    for f in gamma:
        if isinstance(f, ForAll):
            for t in limited_terms:
                inst = substitute(f.formula, f.var, t)
                if inst not in gamma:
                    if prove(gamma + [inst], delta,
                             depth + 1, max_depth, visited):
                        prove.memo[key] = True
                        return True

    for f in delta:
        if isinstance(f, Exists):
            for t in limited_terms:
                inst = substitute(f.formula, f.var, t)
                if inst not in delta:
                    if prove(gamma, delta + [inst],
                             depth + 1, max_depth, visited):
                        prove.memo[key] = True
                        return True

    # Fresh terms
    for f in delta:
        if isinstance(f, ForAll):
            t = fresh_term()
            result = prove(
                gamma,
                [x for x in delta if x != f] + [substitute(f.formula, f.var, t)],
                depth + 1, max_depth, visited
            )
            prove.memo[key] = result
            return result

    for f in gamma:
        if isinstance(f, Exists):
            t = fresh_term()
            result = prove(
                [x for x in gamma if x != f] + [substitute(f.formula, f.var, t)],
                delta, depth + 1, max_depth, visited
            )
            prove.memo[key] = result
            return result

    prove.memo[key] = False
    return False


def check(gamma, delta, max_depth=30):
    global _fresh
    _fresh=0
    prove.memo = {}   # reset cache
    return prove(list(gamma), list(delta), max_depth=max_depth)


if __name__ == "__main__":
    print("Fully Optimized Improved Prover Ready")