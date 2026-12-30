/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Approximation.Rational.Basic
import Mathlib.Topology.Instances.Sign
import TauCeti.Algebra.Polynomial.EvenComp
import TauCeti.Algebra.Polynomial.Expand
import TauCeti.Analysis.Approximation.Rational.AbsLowerBound
import TauCeti.Analysis.Approximation.Rational.Newman

/-!
# Rational approximation of `g(x²)` and of `√x`

Let `a ≥ 0` and let `g` be continuous on `[0, a²]`. The error of best uniform approximation of
`g(x²)` on `[-a, a]` by rational functions of type `(m, n)` equals the error of best uniform
approximation of `g` on `[0, a²]` by rational functions of type `(⌊m / 2⌋, ⌊n / 2⌋)`.

One inequality is the substitution `s ↦ s(x²)`. For the other one, a rational function `r = P / Q`
without poles on `[-a, a]` is replaced by the quotient `(P(x) + P(-x)) / (Q(x) + Q(-x))`, which is
a rational function of `x²` and lies between `r(x)` and `r(-x)`. This needs neither the existence
nor the uniqueness of best approximations.

For `g = √·` this identifies the approximation of `|x|` on `[-1, 1]` with that of `√x` on `[0, 1]`,
so Newman's theorem and the lower bound for `|x|` give root-exponential bounds for `√x`.

## Main statements

* `TauCeti.exists_mem_rationalSet_apply_eq_apply_sq`: if `s` is of type `(m, n)` on `[0, a²]`, then
  `s(x²)` is of type `(2 * m, 2 * n)` on `[-a, a]`.
* `TauCeti.exists_mem_rationalSet_apply_sq_mem_uIcc`: for `r` of type `(m, n)` on `[-a, a]` there
  is `s` of type `(⌊m / 2⌋, ⌊n / 2⌋)` on `[0, a²]` with `s(x²)` between `r(x)` and `r(-x)`.
* `TauCeti.infDist_rationalSet_eq_of_apply_eq_apply_sq`,
  `TauCeti.infDist_rationalSet_comp_sq`: the errors for `g(x²)` and for `g` agree.
* `TauCeti.infDist_abs_rationalSet_eq_infDist_sqrt`: the errors for `|x|` on `[-a, a]` and for `√x`
  on `[0, a²]` agree.
* `TauCeti.infDist_abs_rationalSet_two_mul_add_one`: for `|x|`, raising the type from
  `(2 * m, 2 * n)` to `(2 * m + 1, 2 * n + 1)` does not reduce the error.
* `TauCeti.exp_neg_pi_sqrt_max_le_infDist_sqrt`, `TauCeti.infDist_sqrt_rationalSet_self_le`: the
  error for `√x` on `[0, 1]` is at least `exp (-π √(max (2 m) (2 n + 1)))` for type `(m, n)`, and
  at most `3 * exp (-√(2 n))` for type `(n, n)`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer, 1986, Chapter V, §5E, p. 152.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 25.
-/

public section

open Polynomial Real Set

namespace TauCeti

variable {a b : ℝ} {m n : ℕ}

/-- If `s` is a rational function of type `(m, n)` on `[0, b]` and `a² ≤ b`, then `x ↦ s(x²)`
is a rational function of type `(2 * m, 2 * n)` on `[-a, a]`. -/
theorem exists_mem_rationalSet_apply_eq_apply_sq {s : C(Icc 0 b, ℝ)}
    (hs : s ∈ rationalSet 0 b m n) (hb : a ^ 2 ≤ b) :
    ∃ r ∈ rationalSet (-a) a (2 * m) (2 * n),
      ∀ (x : Icc (-a) a) (y : Icc 0 b), (y : ℝ) = x ^ 2 → r x = s y := by
  obtain ⟨p, q, hp, hq, hq₀, hs⟩ := mem_rationalSet_iff_exists_polynomial.1 hs
  have hmem (x : Icc (-a) a) : (x : ℝ) ^ 2 ∈ Icc 0 b :=
    ⟨sq_nonneg _, (sq_le_sq' x.property.1 x.property.2).trans hb⟩
  refine ⟨s.comp ⟨fun x ↦ ⟨(x : ℝ) ^ 2, hmem x⟩, by fun_prop⟩,
    mem_rationalSet_iff_exists_polynomial.2 ⟨expand ℝ 2 p, expand ℝ 2 q, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [natDegree_expand]
    lia
  · rw [natDegree_expand]
    lia
  · intro x hx
    rw [expand_eval]
    exact hq₀ _ (hmem ⟨x, hx⟩)
  · intro x
    rw [expand_eval, expand_eval]
    exact hs _
  · intro x y hy
    exact congrArg s (Subtype.ext hy.symm)

/-- If `p` has degree at most `m`, the polynomial `p₀` with `p₀(x²) = p(x) + p(-x)` has degree at
most `⌊m / 2⌋`. -/
private theorem natDegree_two_mul_contract_two_le {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    (2 * contract 2 p).natDegree ≤ m / 2 :=
  (natDegree_C_mul_le 2 _).trans
    ((natDegree_contract_le two_ne_zero p).trans (Nat.div_le_div_right hp))

/-- If `r` is a rational function of type `(m, n)` on `[-a, a]` and `b ≤ a²`, then there is a
rational function `s` of type `(⌊m / 2⌋, ⌊n / 2⌋)` on `[0, b]` such that `s(x²)` lies between `r(x)`
and `r(-x)` for every `x` in `[-a, a]` with `x² ≤ b`. -/
theorem exists_mem_rationalSet_apply_sq_mem_uIcc {r : C(Icc (-a) a, ℝ)}
    (hr : r ∈ rationalSet (-a) a m n) (hb : b ≤ a ^ 2) :
    ∃ s ∈ rationalSet 0 b (m / 2) (n / 2), ∀ (x x' : Icc (-a) a) (y : Icc 0 b),
      (x' : ℝ) = -x → (y : ℝ) = x ^ 2 → s y ∈ uIcc (r x) (r x') := by
  rcases lt_or_ge a 0 with ha | ha
  · exact ⟨0, zero_mem_rationalSet, fun x ↦ by linarith [x.property.1, x.property.2]⟩
  obtain ⟨p, q, hp, hq, hq₀, hr⟩ := mem_rationalSet_iff_exists_polynomial.1 hr
  -- `q(x)` and `q(-x)` have the same sign, since `q` has no zero between them.
  have hpos (x : ℝ) (hx : x ∈ Icc (-a) a) : 0 < q.eval x * q.eval (-x) := by
    have h0 : (0 : ℝ) ∈ Icc (-a) a := ⟨neg_nonpos.2 ha, ha⟩
    have hsign := isPreconnected_Icc.sign_eq_of_continuousOn
      (f := fun x ↦ q.eval x * q.eval (-x)) (by fun_prop)
      (fun z hz ↦ mul_ne_zero (hq₀ z hz) (hq₀ _ ⟨neg_le_neg hz.2, neg_le.1 hz.1⟩)) hx h0
    rw [neg_zero, sign_pos (mul_self_pos.2 (hq₀ 0 h0))] at hsign
    exact sign_eq_one_iff.1 hsign
  have hsum {u v : ℝ} (h : 0 < u * v) : u + v ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_left h0] at h
    linarith [mul_self_nonneg v]
  -- The even polynomials `p(x) + p(-x)` and `q(x) + q(-x)` are `p₀(x²)` and `q₀(x²)`.
  have heven (f : ℝ[X]) (x : ℝ) :
      (2 * contract 2 f).eval (x ^ 2) = f.eval x + f.eval (-x) := by
    simpa using (congrArg (eval x) (add_comp_neg_X_eq f)).symm
  set p₀ := 2 * contract 2 p
  set q₀ := 2 * contract 2 q
  have hne : ∀ y ∈ Icc 0 b, q₀.eval y ≠ 0 := by
    rintro y ⟨hy0, hyb⟩
    have hy : √y ≤ a := (sqrt_le_left ha).2 (hyb.trans hb)
    rw [← sq_sqrt hy0, heven]
    exact hsum (hpos _ ⟨(neg_nonpos.2 ha).trans (sqrt_nonneg y), hy⟩)
  refine ⟨⟨fun y ↦ p₀.eval (y : ℝ) / q₀.eval (y : ℝ),
    Continuous.div (by fun_prop) (by fun_prop) fun y ↦ hne y y.property⟩,
    mem_rationalSet_iff_exists_polynomial.2 ⟨p₀, q₀,
      natDegree_two_mul_contract_two_le hp, natDegree_two_mul_contract_two_le hq, hne, by simp⟩, ?_⟩
  intro x x' y hx' hy
  -- The new quotient is a convex combination of `r(x)` and `r(-x)`, with weights proportional to
  -- `q(x)` and `q(-x)`.
  have hx := hpos x x.property
  have hD := hsum hx
  have hu := left_ne_zero_of_mul hx.ne'
  have hv := right_ne_zero_of_mul hx.ne'
  simp only [ContinuousMap.coe_mk, hr, hx', hy, p₀, q₀, heven]
  set u := q.eval (x : ℝ)
  set v := q.eval (-x : ℝ)
  have hweight {w z : ℝ} (h : 0 < w * z) : 0 ≤ w / (w + z) := by
    rw [← mul_div_mul_right _ _ (hsum h)]
    exact div_nonneg (by nlinarith [mul_self_nonneg w]) (mul_self_nonneg _)
  have hconv : Convex ℝ (uIcc (p.eval (x : ℝ) / u) (p.eval (-x : ℝ) / v)) := convex_uIcc _ _
  have h := hconv left_mem_uIcc right_mem_uIcc (hweight hx)
    (add_comm v u ▸ hweight (mul_comm u v ▸ hx)) (by rw [← add_div, div_self hD])
  rwa [smul_eq_mul, smul_eq_mul, div_mul_div_cancel₀' hu, div_mul_div_cancel₀' hv,
    ← add_div] at h

/-- **The substitution `x ↦ x²` in rational approximation**: if `a ≥ 0` and `f(x) = g(x²)` on
`[-a, a]`, then the error of best approximation of `f` on `[-a, a]` by rational functions of type
`(m, n)` equals the error of best approximation of `g` on `[0, a²]` by rational functions of type
`(⌊m / 2⌋, ⌊n / 2⌋)`. -/
theorem infDist_rationalSet_eq_of_apply_eq_apply_sq (ha : 0 ≤ a) (hb : b = a ^ 2)
    {f : C(Icc (-a) a, ℝ)} {g : C(Icc 0 b, ℝ)}
    (hfg : ∀ (x : Icc (-a) a) (y : Icc 0 b), (y : ℝ) = x ^ 2 → f x = g y) (m n : ℕ) :
    Metric.infDist f (rationalSet (-a) a m n) =
      Metric.infDist g (rationalSet 0 b (m / 2) (n / 2)) := by
  apply le_antisymm
  · refine (Metric.le_infDist rationalSet_nonempty).2 fun s hs ↦ ?_
    obtain ⟨r, hr, hrs⟩ := exists_mem_rationalSet_apply_eq_apply_sq hs hb.ge
    refine (Metric.infDist_le_dist_of_mem
      (rationalSet_mono (Nat.mul_div_le m 2) (Nat.mul_div_le n 2) hr)).trans
        ((ContinuousMap.dist_le dist_nonneg).2 fun x ↦ ?_)
    have hx : (x : ℝ) ^ 2 ∈ Icc 0 b := ⟨sq_nonneg _, hb ▸ sq_le_sq' x.property.1 x.property.2⟩
    rw [hfg x ⟨_, hx⟩ rfl, hrs x ⟨_, hx⟩ rfl]
    exact ContinuousMap.dist_apply_le_dist _
  · refine (Metric.le_infDist rationalSet_nonempty).2 fun r hr ↦ ?_
    obtain ⟨s, hs, hsr⟩ := exists_mem_rationalSet_apply_sq_mem_uIcc hr hb.le
    refine (Metric.infDist_le_dist_of_mem hs).trans
      ((ContinuousMap.dist_le dist_nonneg).2 fun y ↦ ?_)
    have hy : √(y : ℝ) ≤ a := (sqrt_le_left ha).2 (y.property.2.trans_eq hb)
    have hy' : -a ≤ √(y : ℝ) := (neg_nonpos.2 ha).trans (sqrt_nonneg _)
    let x : Icc (-a) a := ⟨√y, hy', hy⟩
    let x' : Icc (-a) a := ⟨-√y, neg_le_neg hy, neg_le.1 hy'⟩
    have hx : (y : ℝ) = (x : ℝ) ^ 2 := (sq_sqrt y.property.1).symm
    have hx' : (y : ℝ) = (x' : ℝ) ^ 2 := hx.trans (neg_sq _).symm
    have hball (z : Icc (-a) a) (hz : (y : ℝ) = z ^ 2) :
        r z ∈ Metric.closedBall (g y) (dist f r) := by
      rw [Metric.mem_closedBall', ← hfg z y hz]
      exact ContinuousMap.dist_apply_le_dist z
    exact Metric.mem_closedBall'.1
      ((convex_closedBall _ _).ordConnected.uIcc_subset (hball x hx) (hball x' hx')
        (hsr x x' y rfl hx))

/-- **The substitution `x ↦ x²` in rational approximation**: for `a ≥ 0` and `g` continuous on the
real line, the error of best approximation of `g(x²)` on `[-a, a]` by rational functions of type
`(m, n)` equals the error of best approximation of `g` on `[0, a²]` by rational functions of type
`(⌊m / 2⌋, ⌊n / 2⌋)`. -/
theorem infDist_rationalSet_comp_sq (ha : 0 ≤ a) (m n : ℕ) (g : C(ℝ, ℝ)) :
    Metric.infDist ((g.comp (ContinuousMap.mk (fun x : ℝ ↦ x ^ 2) (continuous_pow 2))).restrict
        (Icc (-a) a)) (rationalSet (-a) a m n) =
      Metric.infDist (g.restrict (Icc 0 (a ^ 2))) (rationalSet 0 (a ^ 2) (m / 2) (n / 2)) :=
  infDist_rationalSet_eq_of_apply_eq_apply_sq ha rfl (fun _ _ h ↦ by simp [h]) m n

/-! ### `|x|` and `√x` -/

/-- For `a ≥ 0`, the error of best approximation of `|x|` on `[-a, a]` by rational functions of type
`(m, n)` equals the error of best approximation of `√x` on `[0, a²]` by rational functions of type
`(⌊m / 2⌋, ⌊n / 2⌋)`. -/
theorem infDist_abs_rationalSet_eq_infDist_sqrt (ha : 0 ≤ a) (hb : b = a ^ 2) (m n : ℕ) :
    Metric.infDist ((ContinuousMap.mk (fun y : ℝ ↦ |y|) continuous_abs).restrict (Icc (-a) a))
        (rationalSet (-a) a m n) =
      Metric.infDist ((ContinuousMap.mk (fun y : ℝ ↦ √y) continuous_sqrt).restrict (Icc 0 b))
        (rationalSet 0 b (m / 2) (n / 2)) :=
  infDist_rationalSet_eq_of_apply_eq_apply_sq ha hb (fun x y h ↦ by simp [h, sqrt_sq_eq_abs]) m n

/-- For `|x|` on `[-a, a]`, the rational functions of type `(2 * m + 1, 2 * n + 1)` do not
approximate better than those of type `(2 * m, 2 * n)`. -/
theorem infDist_abs_rationalSet_two_mul_add_one (a : ℝ) (m n : ℕ) :
    Metric.infDist ((ContinuousMap.mk (fun y : ℝ ↦ |y|) continuous_abs).restrict (Icc (-a) a))
        (rationalSet (-a) a (2 * m + 1) (2 * n + 1)) =
      Metric.infDist ((ContinuousMap.mk (fun y : ℝ ↦ |y|) continuous_abs).restrict (Icc (-a) a))
        (rationalSet (-a) a (2 * m) (2 * n)) := by
  rcases lt_or_ge a 0 with ha | ha
  · -- On the empty interval all errors vanish.
    have : IsEmpty (Icc (-a) a) := by
      rw [isEmpty_coe_sort, Icc_eq_empty (by linarith)]
    rw [Subsingleton.elim (ContinuousMap.restrict _ _) 0,
      Metric.infDist_zero_of_mem zero_mem_rationalSet,
      Metric.infDist_zero_of_mem zero_mem_rationalSet]
  · rw [infDist_abs_rationalSet_eq_infDist_sqrt ha rfl,
      infDist_abs_rationalSet_eq_infDist_sqrt ha rfl]
    congr 2 <;> lia

/-- The error of best approximation of `√x` on `[0, 1]` by rational functions of type `(m, n)` is at
least `exp (-π √(max (2 m) (2 n + 1)))`. -/
theorem exp_neg_pi_sqrt_max_le_infDist_sqrt (m n : ℕ) :
    exp (-(π * √(max (2 * m) (2 * n + 1) : ℕ))) ≤
      Metric.infDist ((ContinuousMap.mk (fun y : ℝ ↦ √y) continuous_sqrt).restrict (Icc 0 1))
        (rationalSet 0 1 m n) := by
  simpa [infDist_abs_rationalSet_eq_infDist_sqrt zero_le_one (one_pow 2).symm] using
    exp_neg_pi_sqrt_max_le_infDist_abs (2 * m) (2 * n)

/-- The error of best approximation of `√x` on `[0, 1]` by rational functions of type `(n, n)` is at
most `3 * exp (-√(2 n))`. -/
theorem infDist_sqrt_rationalSet_self_le (n : ℕ) :
    Metric.infDist ((ContinuousMap.mk (fun y : ℝ ↦ √y) continuous_sqrt).restrict (Icc 0 1))
      (rationalSet 0 1 n n) ≤ 3 * exp (-√(2 * n)) := by
  have h := infDist_abs_rationalSet_succ_le (2 * n)
  rw [infDist_abs_rationalSet_eq_infDist_sqrt zero_le_one (one_pow 2).symm,
    Nat.mul_add_div two_pos, Nat.mul_div_cancel_left n two_pos] at h
  simpa using h

end TauCeti
