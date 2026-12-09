import Mathlib.Data.ZMod.Basic

/-- Expressions in one variable, built using addition and multiplication. -/
inductive KPTExpr
  | x : KPTExpr
  | add : KPTExpr → KPTExpr → KPTExpr
  | mul : KPTExpr → KPTExpr → KPTExpr

/-- The number of occurrences of the variable. -/
def KPTExpr.leaves : KPTExpr → ℕ
  | .x => 1
  | .add e f => e.leaves + f.leaves
  | .mul e f => e.leaves + f.leaves

/-- Evaluation at a chosen residue. -/
def KPTExpr.eval {m : ℕ} (s : ZMod m) : KPTExpr → ZMod m
  | .x => s
  | .add e f => e.eval s + f.eval s
  | .mul e f => e.eval s * f.eval s

noncomputable def kptComplexity {m : ℕ} (s r : ZMod m) : ℕ :=
  sInf {n | ∃ e : KPTExpr, e.leaves = n ∧ e.eval s = r}

noncomputable def kptInefficiency (m : ℕ) [NeZero m] (s : ZMod m) : ℕ :=
  Finset.univ.sup fun r : ZMod m => kptComplexity s r

/-- Conjecture 4.4 under the individual-unit-base ranking convention. -/
def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) [NeZero m], 3 ≤ m → Odd m →
    ((Finset.univ.filter fun s : (ZMod m)ˣ =>
      kptInefficiency m (2 : ZMod m) < kptInefficiency m (s : ZMod m)).card ≤ 2)
