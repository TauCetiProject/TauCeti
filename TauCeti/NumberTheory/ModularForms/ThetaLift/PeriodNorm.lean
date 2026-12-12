/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Matrix.DualBounds.Exponential

/-!
# Squared lengths from conjugated theta-lift periods

Bounds on bilinear tests of a vector give an exponential bound on its quadratic value after
applying a field automorphism of `ℂ` to its coordinates. The rational pairing matrix is fixed
by the automorphism, which need not preserve complex conjugation or norms. A rational scalar
`q` in the period factorization is bounded in absolute value jointly with the period cost.
In a theta-lift application the tested vector represents the value of the lift.

This abstracts the archimedean step of `New.Data.exists_lowerChain_integral_and_weylNormSq_le`
and `New.Data.exists_span_short_lifts_eq_top`, taking the pairing factorization and the scalar
and period bounds as hypotheses. The dual-pairing argument is from
`New.Data.weylNormSq_le_of_dualPairing`. All three results are in
[grh-lean's `New/Determinant/AuxiliaryForms/SpanningForms.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean
-/

public section

open Matrix Real

namespace TauCeti.ThetaLift

/-- Let the rational pairing matrix `P` be represented over `ℂ` by `H * A`, with test metric
`H` and induced metric `G = Aᴴ * H * A`. Suppose each bilinear test of `z` factors as
`(q * ε) * period v`. If `‖σ ε‖ ≤ 1` and the joint scalar budget `hq` and period bound
`hperiod` hold, then for `x ≥ 3` the real quadratic value of `σ ∘ z` in `G` is at most
`exp (x^202 * b^2)`. -/
theorem re_star_dotProduct_mulVec_comp_le_exp_pow_mul_sq_of_period {m n : Type*}
    [Fintype m] [Fintype n]
    {P : Matrix m n ℚ} {G : Matrix n n ℂ} {H : Matrix m m ℂ} {A : Matrix m n ℂ}
    (hP : P.map (algebraMap ℚ ℂ) = H * A) (hG : G = Aᴴ * H * A)
    (σ : ℂ ≃+* ℂ) (z : n → ℂ) (period : (m → ℂ) → ℂ) {q : ℚ} {ε : ℂ} {x b : ℝ}
    (hx : 3 ≤ x) (hε : ‖σ ε‖ ≤ 1)
    (hq : ‖(q : ℂ)‖ * exp (x ^ 200 * b ^ 2) ≤ exp (x ^ 201 * b ^ 2))
    (hvalue : ∀ v, v ⬝ᵥ (P.map (algebraMap ℚ ℂ) *ᵥ z) = ((q : ℂ) * ε) * period v)
    (hperiod : ∀ v, ‖σ (period v)‖ ≤ exp (x ^ 200 * b ^ 2) * sqrt (exp (x ^ 99 * b ^ 2)) *
      sqrt (((σ ∘ v) ⬝ᵥ (H *ᵥ star (σ ∘ v))).re)) :
    (star (σ ∘ z) ⬝ᵥ (G *ᵥ (σ ∘ z))).re ≤ exp (x ^ 202 * b ^ 2) := by
  have hc : ‖σ ((q : ℂ) * ε)‖ ≤ exp (x ^ 201 * b ^ 2 - x ^ 200 * b ^ 2) := by
    rw [exp_sub]
    apply (le_div_iff₀ (exp_pos _)).2
    simp only [map_mul, map_ratCast, norm_mul]
    calc
      _ ≤ (‖(q : ℂ)‖ * 1) * exp (x ^ 200 * b ^ 2) := by gcongr
      _ ≤ _ := by simpa only [mul_one] using hq
  refine (P.re_star_dotProduct_mulVec_comp_le_exp_of_period hP hG σ z period hc hvalue
    hperiod).trans ?_
  apply exp_le_exp.mpr
  have hpow : x ^ 99 ≤ x ^ 201 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h : 2 * x ^ 201 + x ^ 99 ≤ x ^ 202 := calc
    _ ≤ 3 * x ^ 201 := by linarith
    _ ≤ _ := by
      rw [pow_succ' x 201]
      exact mul_le_mul_of_nonneg_right hx (by positivity)
  calc
    _ = (2 * x ^ 201 + x ^ 99) * b ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

end TauCeti.ThetaLift
