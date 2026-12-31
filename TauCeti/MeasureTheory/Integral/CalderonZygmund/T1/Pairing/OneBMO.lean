/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# The condition `T1 ∈ BMO` on bounded functions

`TauCeti.HasPairingOneBMO` bounds the pairing `⟨T1, g⟩`, for `g` of integral zero with topological
support in a ball of radius `R`, by the `L²` norm of `g`. If `‖g‖ ≤ M`, the pairing is at most a
constant times `R ^ n * M`, where `n` is the dimension of the space
(`TauCeti.HasPairingOneBMO.norm_pairingOne_le`).
-/

public section

open MeasureTheory Metric Module
open scoped ENNReal SchwartzMap

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ}
  {μ : Measure V} [μ.IsAddHaarMeasure] {A R M : ℝ} {x₀ : V} {η g : 𝓢(V, ℂ)}

/-- **The condition `T1 ∈ BMO` on bounded functions.** Let `T1 ∈ BMO` with constant `A`, let `g`
have integral zero and topological support in `ball x₀ R`, and let `‖g‖ ≤ M`. Then
`‖⟨T1, g⟩‖ ≤ |A| * √(μ (ball 0 1)) * (R ^ n * M)`, where `n = dim V`. The pairing is
`TauCeti.pairingOne` with a cutoff `η` of compact support that is `1` on `ball x₀ (2 * R)`. -/
theorem HasPairingOneBMO.norm_pairingOne_le (hT : HasPairingOneBMO B K μ A) (hR : 0 ≤ R)
    (hηc : HasCompactSupport η) (hη : ∀ y ∈ ball x₀ (2 * R), η y = 1)
    (hg : tsupport g ⊆ ball x₀ R) (hg0 : ∫ x, g x ∂μ = 0) (hM : ∀ x, ‖g x‖ ≤ M) :
    ‖pairingOne B K μ x₀ η g‖ ≤
      |A| * √(μ.real (ball (0 : V) 1)) * (R ^ finrank ℝ V * M) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀)
  obtain rfl | hV :=
    SchwartzMap.eq_zero_or_finiteDimensional_of_tsupport_subset_ball hηc hη hg
  · rw [pairingOne_zero_right, norm_zero]
    positivity
  have hpow : √R ^ finrank ℝ V * √R ^ finrank ℝ V = R ^ finrank ℝ V := by
    rw [← mul_pow, Real.mul_self_sqrt hR]
  have hsqrt : √(R ^ finrank ℝ V) = √R ^ finrank ℝ V := by
    rw [← hpow, Real.sqrt_mul_self (by positivity)]
  have h2 : (eLpNorm g 2 μ).toReal ≤ √(μ.real (ball (0 : V) 1)) * (√R ^ finrank ℝ V * M) := by
    calc
      _ ≤ (μ (closedBall x₀ R) ^ (2 : ℝ≥0∞).toReal⁻¹).toReal * M :=
        lpNorm_le_of_ae_bound_of_ae_compl_eq_zero measure_closedBall_lt_top.ne
          (.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦
            hx (ball_subset_closedBall (hg h))) hM0 (.of_forall hM)
      _ = √(μ.real (closedBall x₀ R)) * M := by
        rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, one_div, ENNReal.toReal_ofNat,
          measureReal_def]
      _ = _ := by
        rw [μ.addHaar_real_closedBall x₀ hR, Real.sqrt_mul (pow_nonneg hR _), hsqrt]
        ring
  calc
    _ ≤ A * √R ^ finrank ℝ V * (eLpNorm g 2 μ).toReal :=
      hasPairingOneBMO_iff.1 hT hηc hη hg hg0
    _ ≤ |A| * √R ^ finrank ℝ V * (√(μ.real (ball (0 : V) 1)) * (√R ^ finrank ℝ V * M)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)) h2
        ENNReal.toReal_nonneg (by positivity)
    _ = _ := by
      rw [← hpow]
      ring

end TauCeti
