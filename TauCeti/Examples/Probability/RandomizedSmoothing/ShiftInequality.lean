/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomizedSmoothing.ShiftInequality

/-!
# Checks for the Gaussian shift inequality

The half-space indicator in the direction of a nonzero shift meets the lower form with equality
in both its hypothesis and its conclusion, as does the opposite half-space for the upper form,
the zero shift returns the hypothesis, and the
constant `1 / 2` at `t = 0` meets the hypothesis with equality while its conclusion
`Φ (-‖δ‖) ≤ 1 / 2` is strict for a nonzero shift.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
open TauCeti.Probability TauCeti.Probability.RandomizedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/- The half-space indicator in the direction of `δ` has mean `Φ t`, and its translate by `δ` has
mean `Φ (t - ‖δ‖)`: the lower form is attained. -/
example {δ : E} (hδ : δ ≠ 0) (t : ℝ) :
    ∫ z, {x : E | ⟪x, ‖δ‖⁻¹ • δ⟫ ≤ t}.indicator 1 z ∂stdGaussian E =
        cdf (gaussianReal 0 1) t ∧
      ∫ z, {x : E | ⟪x, ‖δ‖⁻¹ • δ⟫ ≤ t}.indicator 1 (z + δ) ∂stdGaussian E =
        cdf (gaussianReal 0 1) (t - ‖δ‖) := by
  refine ⟨?_, integral_indicator_setOf_inner_le_add_self hδ t⟩
  rw [integral_indicator_one (measurableSet_le (by fun_prop) measurable_const),
    measureReal_stdGaussian_setOf_inner_le (by simpa using norm_smul_inv_norm (𝕜 := ℝ) hδ)]

/- The opposite half-space has mean `Φ t`, and its translate by `δ` has mean `Φ (t + ‖δ‖)`: the
upper form is attained. -/
example {δ : E} (hδ : δ ≠ 0) (t : ℝ) :
    ∫ z, {x : E | -t ≤ ⟪x, ‖δ‖⁻¹ • δ⟫}.indicator 1 z ∂stdGaussian E =
        cdf (gaussianReal 0 1) t ∧
      ∫ z, {x : E | -t ≤ ⟪x, ‖δ‖⁻¹ • δ⟫}.indicator 1 (z + δ) ∂stdGaussian E =
        cdf (gaussianReal 0 1) (t + ‖δ‖) := by
  refine ⟨?_, integral_indicator_setOf_le_inner_add_self hδ t⟩
  have h : {x : E | -t ≤ ⟪x, ‖δ‖⁻¹ • δ⟫} = {x : E | ⟪x, -(‖δ‖⁻¹ • δ)⟫ ≤ t} := by
    ext x
    simp [inner_neg_right, neg_le]
  rw [h, integral_indicator_one (measurableSet_le (by fun_prop) measurable_const),
    measureReal_stdGaussian_setOf_inner_le (by simpa using norm_smul_inv_norm (𝕜 := ℝ) hδ)]

/- The zero shift gives the hypothesis back. -/
example {g : E → ℝ} (h0 : ∀ z, 0 ≤ g z) (h1 : ∀ z, g z ≤ 1) {t : ℝ}
    (ht : cdf (gaussianReal 0 1) t ≤ ∫ z, g z ∂stdGaussian E) :
    cdf (gaussianReal 0 1) t ≤ ∫ z, g z ∂stdGaussian E := by
  simpa using cdf_gaussianReal_sub_norm_le_integral_add h0 h1 ht 0

/- The constant `1 / 2` meets the hypothesis at `t = 0` with equality, and the conclusion
`Φ (-‖δ‖) ≤ 1 / 2` is strict for `δ ≠ 0`. -/
example {δ : E} (hδ : δ ≠ 0) :
    cdf (gaussianReal 0 1) 0 = ∫ _z, (1 / 2 : ℝ) ∂stdGaussian E ∧
      cdf (gaussianReal 0 1) (0 - ‖δ‖) ≤ ∫ _z, (fun _ : E => (1 / 2 : ℝ)) (_z + δ) ∂stdGaussian E ∧
      cdf (gaussianReal 0 1) (0 - ‖δ‖) < 1 / 2 := by
  have hΦ : cdf (gaussianReal 0 1) 0 = 1 / 2 := cdf_gaussianReal_self 0 one_ne_zero
  have heq : cdf (gaussianReal 0 1) 0 = ∫ _z, (1 / 2 : ℝ) ∂stdGaussian E := by simp [hΦ]
  refine ⟨heq, cdf_gaussianReal_sub_norm_le_integral_add (fun _ => by norm_num)
    (fun _ => by norm_num) heq.le δ, ?_⟩
  rw [← hΦ]
  exact strictMono_cdf_gaussianReal 0 one_ne_zero (by simpa using norm_pos_iff.2 hδ)
