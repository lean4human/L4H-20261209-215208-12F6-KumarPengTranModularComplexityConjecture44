-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Arith.Congruence.KumarPengTranModularComplexity

open D5.S3.Arith.Congruence.KumarPengTranModularComplexity

private def toUpstream : KPTExpr → Expr
  | .x => .x
  | .add e f => .add (toUpstream e) (toUpstream f)
  | .mul e f => .mul (toUpstream e) (toUpstream f)

private def fromUpstream : Expr → KPTExpr
  | .x => .x
  | .add e f => .add (fromUpstream e) (fromUpstream f)
  | .mul e f => .mul (fromUpstream e) (fromUpstream f)

private theorem toUpstream_leaves (e : KPTExpr) :
    (toUpstream e).leaves = e.leaves := by
  induction e <;> simp [toUpstream, Expr.leaves, KPTExpr.leaves, *]

private theorem fromUpstream_leaves (e : Expr) :
    (fromUpstream e).leaves = e.leaves := by
  induction e <;> simp [fromUpstream, Expr.leaves, KPTExpr.leaves, *]

private theorem toUpstream_eval {m : ℕ} (s : ZMod m) (e : KPTExpr) :
    (toUpstream e).eval s = e.eval s := by
  induction e <;> simp [toUpstream, Expr.eval, KPTExpr.eval, *]

private theorem fromUpstream_eval {m : ℕ} (s : ZMod m) (e : Expr) :
    (fromUpstream e).eval s = e.eval s := by
  induction e <;> simp [fromUpstream, Expr.eval, KPTExpr.eval, *]

private theorem complexity_eq {m : ℕ} (s r : ZMod m) :
    kptComplexity s r = complexity s r := by
  unfold kptComplexity complexity
  apply congrArg (sInf : Set ℕ → ℕ)
  apply Set.ext
  intro n
  change (∃ e : KPTExpr, e.leaves = n ∧ e.eval s = r) ↔
    (∃ e : Expr, e.leaves = n ∧ e.eval s = r)
  constructor
  · rintro ⟨e, hn, hr⟩
    exact ⟨toUpstream e, (toUpstream_leaves e).trans hn,
      (toUpstream_eval s e).trans hr⟩
  · rintro ⟨e, hn, hr⟩
    exact ⟨fromUpstream e, (fromUpstream_leaves e).trans hn,
      (fromUpstream_eval s e).trans hr⟩

private theorem inefficiency_eq (m : ℕ) [NeZero m] (s : ZMod m) :
    kptInefficiency m s = inefficiency m s := by
  simp only [kptInefficiency, inefficiency, complexity_eq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, claim, inefficiency_eq] using result
