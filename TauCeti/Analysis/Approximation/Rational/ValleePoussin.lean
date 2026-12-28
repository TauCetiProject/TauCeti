/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.Rational.Basic
public import TauCeti.FieldTheory.RatFunc.Defect
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Topology.ContinuousMap.Compact
import TauCeti.Topology.Order.IntermediateValue

/-!
# de la Vallée Poussin's lower bound for rational approximation

Let `r` be a rational function of type `(m, n)` without poles on `[a, b]`, with defect `d` in
`R_{mn}` (`RatFunc.rationalDefect`), and let `g` be the continuous function it induces on `[a, b]`.
If `f - g` alternates strictly in sign at `m + n + 2 - d` increasing points of `[a, b]`, then no
rational function of type `(m, n)` approximates `f` better than the smallest of the values
`|f - g|` at these points: every common lower bound of these values is at most the error
`E_{mn}(f) = Metric.infDist f (rationalSet a b m n)` of best rational approximation. In the
statement the points need only be nondecreasing and the consecutive values of `f - g` need only have
nonpositive products: for a positive lower bound the values do not vanish, so the alternation is
strict and the points increase.

The number of points falls with the defect: for `r = 0` (defect `n`) it is `m + 2`, as for the
polynomials of degree at most `m`. It cannot be lowered: for `f = x` on `[-1, 1]`, `(m, n) = (1, 1)`
and `r = 0`, the values of `f - r` alternate at the two points `±1`, but `f` is itself of type
`(1, 1)`.

The bound gives the lower half of the rational alternation theorem, and lower bounds for the
errors of approximation of `|x|` and of the exponential.

## Main statements

* `TauCeti.le_infDist_rationalSet_of_alternating`: de la Vallée Poussin's lower bound.

## Implementation notes

If `h = p / q` were a rational function of type `(m, n)` with `‖f - h‖ < c`, then `h - g` would
have the sign of `f - g` at the alternation points, so it would vanish at `m + n + 1 - d`
increasing points of `[a, b]` (`Continuous.exists_strictMono_eq_zero_of_mul_neg`). At these points
the polynomial `p q̂ - p̂ q`, with `r = p̂ / q̂` in lowest terms, vanishes; its degree is at most
`m + n - d` (`RatFunc.natDegree_mul_denom_sub_num_mul_le`), so it is zero, and `h = g`, which
contradicts the alternation. This is the argument of `TauCeti.inf'_abs_le_infDist_of_isHaarSpace`
for a Haar space, with the cross difference `p q̂ - p̂ q` in place of the difference of two elements
of the space.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer, 1986, Chapter III, Theorem 3.8, p. 69,
  and Chapter V, Lemma 2.1, p. 113.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 24.
-/

public section

open Metric Polynomial RatFunc Set

namespace TauCeti

variable {a b : ℝ} {m n : ℕ}

/-- **de la Vallée Poussin's lower bound for rational approximation.** Let `r` be a rational
function of type `(m, n)` without poles on `[a, b]`, with defect `d` in `R_{mn}`, and let `g` be
the function it induces on `[a, b]`. Let `x₀ ≤ x₁ ≤ ⋯ ≤ x_k` be points of `[a, b]`, where
`k ≥ m + n + 1 - d`, at which the values of `f - g` alternate in sign: each product of two
consecutive values is nonpositive. Then every common lower bound `c` of the values of `|f - g|` at
these points is at most the error of best approximation of `f` by rational functions of type
`(m, n)`. -/
theorem le_infDist_rationalSet_of_alternating (f : C(Icc a b, ℝ)) {r : RatFunc ℝ}
    (hr : IsRationalOn a b m n r) {g : C(Icc a b, ℝ)}
    (hg : ∀ x : Icc a b, g x = r.num.eval (x : ℝ) / r.denom.eval (x : ℝ)) {k : ℕ}
    (hk : m + n + 1 - rationalDefect m n r ≤ k) (x : Fin (k + 1) → Icc a b) (hx : Monotone x)
    (hsign : ∀ i : Fin k, (f - g) (x i.castSucc) * (f - g) (x i.succ) ≤ 0) {c : ℝ}
    (hc : ∀ i, c ≤ |(f - g) (x i)|) :
    c ≤ infDist f (rationalSet a b m n) := by
  obtain ⟨hnum, hden, hden₀⟩ := isRationalOn_iff.1 hr
  by_contra! hlt
  obtain ⟨h, hh, hfh⟩ := (infDist_lt_iff rationalSet_nonempty).1 hlt
  rw [dist_eq_norm] at hfh
  obtain ⟨p, q, hp, hq, hq₀, hpq⟩ := mem_rationalSet_iff_exists_polynomial.1 hh
  -- At a point of `[a, b]`, `h = g` exactly when `p q̂ - p̂ q` vanishes.
  have heq (y : Icc a b) :
      (h - g) y = 0 ↔ (p * r.denom - r.num * q).eval (y : ℝ) = 0 := by
    rw [sub_apply, sub_eq_zero, hpq, hg,
      div_eq_div_iff (hq₀ _ y.property) (hden₀ _ y.property),
      eval_sub, eval_mul, eval_mul, sub_eq_zero]
  -- `h - g = (f - g) - (f - h)` has the sign of `f - g` at every `xᵢ`, as `‖f - h‖ < c`.
  have hpos (i : Fin (k + 1)) : 0 < (f - g) (x i) * (h - g) (x i) := by
    have h1 : |(f - h) (x i)| < |(f - g) (x i)| :=
      ((f - h).abs_apply_le_norm (x i)).trans_lt (hfh.trans_le (hc i))
    have h2 : (h - g) (x i) = (f - g) (x i) - (f - h) (x i) := by simp
    rw [h2]
    exact mul_sub_pos_of_abs_lt h1
  -- Hence `h - g` changes sign, and vanishes, strictly between consecutive points `xᵢ`.
  obtain ⟨z, hzmono, -, hz⟩ := (h - g).continuous.exists_strictMono_eq_zero_of_mul_neg hx
    fun i ↦ by nlinarith [hsign i, mul_pos (hpos i.castSucc) (hpos i.succ)]
  -- The polynomial `p q̂ - p̂ q` has degree at most `m + n - d < k` and vanishes at the `k` points
  -- `zᵢ`, so it is zero.
  have hpoly : p * r.denom - r.num * q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i ↦ (z i : ℝ))
      (Subtype.val_injective.comp hzmono.injective) (fun i ↦ (heq (z i)).1 (hz i)) ?_
    have := natDegree_mul_denom_sub_num_mul_le hnum hden hp hq
    have := rationalDefect_le m n r
    rw [Fintype.card_fin]
    omega
  simpa [(heq (x 0)).2 (by simp [hpoly])] using hpos 0

end TauCeti
