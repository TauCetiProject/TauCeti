/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Approximation.Rational.Basic
import TauCeti.Analysis.Polynomial.ReflectionQuotient

/-!
# The error of rational approximation of `|x|` from below

Newman's rational functions of type `(n + 1, n)` approximate `|x|` on `[-1, 1]` within
`3 * exp (-√n)`. This file shows that the error of rational approximation cannot decay faster than
such a root-exponential: a rational function of type `(m, n)` without poles on `[-1, 1]` has
distance at least `exp (-π √(max m (n + 1)))` from `|x|` in the supremum norm.

## Main statements

* `TauCeti.exp_neg_pi_sqrt_max_le_infDist_abs`: the lower bound for every type `(m, n)`.
* `TauCeti.exp_neg_pi_sqrt_succ_le_infDist_abs`: the lower bound `exp (-π √(n + 1))` for type
  `(n, n)`.

## Implementation notes

Let `v = P / Q` be a rational function of type `(m, n)` within `ε` of `|x|` on `[-1, 1]`, and let
`S(x) = (P(x) + x Q(x)) (P(-x) + x Q(-x))`. In the quotient `S(-x) / S(x)` the values of `Q` cancel,
and for `x > 0` it equals
`(v(x) - x) (v(-x) - x) / ((v(x) + x) (v(-x) + x))`. So `x ^ 2 * S(-x) / S(x)` is at most `ε ^ 2`
for `ε ≤ x ≤ 1`, and `TauCeti.exists_exp_neg_pi_sqrt_div_pow_lt_abs` bounds `ε` from below. The
polynomial `P(x) + x Q(x)` alone suffices when `v` is even, as the best approximation is by its
uniqueness; the second factor makes the argument work for every `v`.

## References

* A. P. Bulanov, *Asymptotics for least deviations of `|x|` from rational functions*, Mat. Sb. 76
  (1968), 288–303.
* D. Braess, *Nonlinear Approximation Theory*, Springer, 1986, Chapter V, §5E, (5.51), p. 153.
-/

public section

open Polynomial Real

namespace TauCeti

/-- The factors `P + X * Q` of the auxiliary polynomial have degree at most `max m (n + 1)`. -/
private theorem natDegree_add_X_mul_le {m n : ℕ} {P Q : ℝ[X]} (hP : P.natDegree ≤ m)
    (hQ : Q.natDegree ≤ n) : (P + X * Q).natDegree ≤ max m (n + 1) :=
  natDegree_add_le_of_degree_le (hP.trans (le_max_left _ _))
    ((natDegree_mul_le.trans (add_le_add natDegree_X_le hQ)).trans
      ((add_comm 1 n).le.trans (le_max_right _ _)))

/-- If `v` is a rational function of type `(m, n)` at distance less than `δ` from `|x|` on
`[-1, 1]`, then there is a polynomial `S` of degree at most `2 * max m (n + 1)` such that, for
`δ ≤ x ≤ 1`, the values `S(x)` and `S(-x)` have the ratio of `(u + x) (w + x)` and
`(u - x) (w - x)`, where `u = v(x)` and `w = v(-x)` are within `δ` of `x`. -/
private theorem exists_polynomial_of_dist_abs_lt {m n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {g : C(Set.Icc (-1 : ℝ) 1, ℝ)} (hg : g ∈ rationalSet (-1) 1 m n)
    (hdist : dist ((ContinuousMap.mk (fun y : ℝ ↦ |y|) continuous_abs).restrict
      (Set.Icc (-1) 1)) g < δ) :
    ∃ S : ℝ[X], S.natDegree ≤ 2 * max m (n + 1) ∧ ∀ x ∈ Set.Icc δ 1, ∃ u w c : ℝ, c ≠ 0 ∧
      |u - x| < δ ∧ |w - x| < δ ∧ S.eval x = c * ((u + x) * (w + x)) ∧
        S.eval (-x) = c * ((u - x) * (w - x)) := by
  obtain ⟨P, Q, hP, hQ, hQ0, hgPQ⟩ := mem_rationalSet_iff_exists_polynomial.1 hg
  have hclose (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : |P.eval y / Q.eval y - (|y|)| < δ := by
    have h := (ContinuousMap.dist_apply_le_dist (⟨y, hy⟩ : Set.Icc (-1 : ℝ) 1)).trans_lt hdist
    rw [hgPQ, dist_comm] at h
    simpa [Real.dist_eq] using h
  refine ⟨(P + X * Q) * (P.comp (-X) + X * Q.comp (-X)), ?_, fun x hx ↦ ?_⟩
  · rw [two_mul]
    exact natDegree_mul_le.trans (add_le_add (natDegree_add_X_mul_le hP hQ)
      (natDegree_add_X_mul_le (natDegree_comp_neg_X.trans_le hP)
        (natDegree_comp_neg_X.trans_le hQ)))
  · have hx0 : 0 < x := hδ.trans_le hx.1
    have hmem : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hx.2⟩
    have hmem' : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith⟩
    have h1 := hQ0 x hmem
    have h2 := hQ0 (-x) hmem'
    refine ⟨P.eval x / Q.eval x, P.eval (-x) / Q.eval (-x), Q.eval x * Q.eval (-x),
      mul_ne_zero h1 h2, by simpa [abs_of_pos hx0] using hclose x hmem,
      by simpa [abs_of_pos hx0] using hclose (-x) hmem', ?_, ?_⟩
    · simp only [eval_mul, eval_add, eval_comp, eval_X, eval_neg]
      field_simp
    · simp only [eval_mul, eval_add, eval_comp, eval_X, eval_neg, neg_neg]
      field_simp
      ring

/-- **A lower bound for the rational approximation of `|x|`**: the error of best approximation of
`|x|` on `[-1, 1]` by rational functions of type `(m, n)` is at least
`exp (-π √(max m (n + 1)))`. For the type `(n + 1, n)` of Newman's functions this is
`exp (-π √(n + 1))`. -/
theorem exp_neg_pi_sqrt_max_le_infDist_abs (m n : ℕ) :
    exp (-(π * √(max m (n + 1) : ℕ))) ≤
      Metric.infDist ((ContinuousMap.mk (fun y : ℝ ↦ |y|) continuous_abs).restrict (Set.Icc (-1) 1))
        (rationalSet (-1) 1 m n) := by
  set N := max m (n + 1)
  set δ := exp (-(π * √N)) with hδ
  have hδ0 : 0 < δ := exp_pos _
  have hδ1 : δ ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  by_contra! hlt
  obtain ⟨g, hg, hdist⟩ := (Metric.infDist_lt_iff rationalSet_nonempty).1 hlt
  obtain ⟨S, hSdeg, hS⟩ := exists_polynomial_of_dist_abs_lt hδ0 hg hdist
  have hS0 : S ≠ 0 := by
    rintro rfl
    obtain ⟨u, w, c, hc, hu, hw, h, -⟩ := hS 1 ⟨hδ1, le_rfl⟩
    rw [abs_lt] at hu hw
    exact mul_ne_zero hc (mul_pos (by linarith) (by linarith)).ne' (h.symm.trans eval_zero)
  obtain ⟨x, hx, -, hxlt⟩ := exists_exp_neg_pi_sqrt_div_pow_lt_abs (n := 2 * N) (k := 2)
    (by positivity) two_ne_zero hS0 hSdeg
  have hcast : ((2 * N : ℕ) : ℝ) / (2 : ℕ) = N := by
    push_cast
    ring
  rw [hcast, ← hδ] at hx hxlt
  obtain ⟨u, w, c, hc, hu, hw, h, h'⟩ := hS x hx
  have hx0 : 0 < x := hδ0.trans_le hx.1
  have hu' : x ≤ u + x := by linarith [(abs_lt.1 hu).1, hx.1]
  have hw' : x ≤ w + x := by linarith [(abs_lt.1 hw).1, hx.1]
  have hpos : 0 < (u + x) * (w + x) := mul_pos (hx0.trans_le hu') (hx0.trans_le hw')
  have hquot : x ^ 2 * S.eval (-x) / S.eval x =
      x ^ 2 * ((u - x) * (w - x)) / ((u + x) * (w + x)) := by
    rw [h, h', mul_left_comm, mul_div_mul_left _ _ hc]
  have hbound : x ^ 2 * (|u - x| * |w - x|) ≤ δ ^ 2 * ((u + x) * (w + x)) :=
    calc x ^ 2 * (|u - x| * |w - x|) ≤ x ^ 2 * (δ * δ) := by gcongr
      _ = δ ^ 2 * (x * x) := by ring
      _ ≤ δ ^ 2 * ((u + x) * (w + x)) := by
        gcongr
        exact hx0.le.trans hu'
  refine hxlt.not_ge ?_
  rw [hquot, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul, abs_mul,
    abs_of_pos (pow_pos hx0 2)]
  exact hbound

/-- **A lower bound for the rational approximation of `|x|`**: the error of best approximation of
`|x|` on `[-1, 1]` by rational functions of type `(n, n)` is at least `exp (-π √(n + 1))`. -/
theorem exp_neg_pi_sqrt_succ_le_infDist_abs (n : ℕ) :
    exp (-(π * √((n : ℝ) + 1))) ≤
      Metric.infDist ((ContinuousMap.mk (fun y : ℝ ↦ |y|) continuous_abs).restrict (Set.Icc (-1) 1))
        (rationalSet (-1) 1 n n) := by
  simpa using exp_neg_pi_sqrt_max_le_infDist_abs n n

end TauCeti
