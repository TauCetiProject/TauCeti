/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bochner.Holder

/-!
# The second moment in terms of the extended variance

Under a probability measure, the second moment of a random variable is its variance plus the square
of its mean; this also holds, trivially, for the zero measure. With the extended variance
`eVar[X; μ] ∈ [0, ∞]` this holds whether or not the second moment is finite:

* `TauCeti.lintegral_eNorm_sq_eq_evariance_add`: for a real function, whose mean is the Bochner
  integral, equal to `0` when the function is not integrable.
* `AEMeasurable.lintegral_coe_sq_eq_evariance_add`: for an almost everywhere measurable function
  with values in `ℝ≥0`, whose mean is the lower integral, which may be infinite.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ]

/-- **The second moment is the variance plus the square of the mean**, in `[0, ∞]`, for every real
function `X`. When `X` is almost everywhere measurable but not square-integrable, both sides are
infinite, whatever the value of the Bochner integral `μ[X]`. -/
theorem TauCeti.lintegral_eNorm_sq_eq_evariance_add (X : Ω → ℝ) :
    ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ = eVar[X; μ] + ‖μ[X]‖ₑ ^ 2 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp [evariance]
  by_cases hX : AEStronglyMeasurable X μ
  swap
  · simp [evariance, integral_non_aestronglyMeasurable hX]
  have hle : ‖μ[X]‖ₑ ^ 2 ≤ ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ := by
    simpa using TauCeti.enorm_integral_rpow_le_measure_univ_rpow_mul (μ := μ) X one_le_two
  rw [evariance_def' hX, ← Real.eNorm_of_nonneg (sq_nonneg _), eNorm_pow,
    tsub_add_cancel_of_le hle]

/-- **The second moment is the variance plus the square of the mean**, for a variable with values
in `ℝ≥0`. All three terms take values in `[0, ∞]`, and neither the mean nor the second moment is
assumed finite. -/
theorem AEMeasurable.lintegral_coe_sq_eq_evariance_add {X : Ω → ℝ≥0} (hX : AEMeasurable X μ) :
    ∫⁻ ω, (X ω : ℝ≥0∞) ^ 2 ∂μ = eVar[fun ω ↦ (X ω : ℝ); μ] + (∫⁻ ω, X ω ∂μ) ^ 2 := by
  have hXm : AEStronglyMeasurable (fun ω ↦ (X ω : ℝ)) μ :=
    hX.coe_nnreal_real.aestronglyMeasurable
  have h := TauCeti.lintegral_eNorm_sq_eq_evariance_add (μ := μ) fun ω ↦ (X ω : ℝ)
  simp only [NNReal.eNorm_eq] at h
  rw [h]
  by_cases hint : Integrable (fun ω ↦ (X ω : ℝ)) μ
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ NNReal.coe_nonneg _) hXm]
    simp only [ENNReal.ofReal_coe_nnreal]
    have hfin : ∫⁻ ω, (X ω : ℝ≥0∞) ∂μ ≠ ∞ := by
      simpa [hasFiniteIntegral_iff_eNorm] using hint.2.ne
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  · have hL : ¬MemLp (fun ω ↦ (X ω : ℝ)) 2 μ := fun hL ↦ hint (hL.integrable one_le_two)
    rw [evariance_eq_top hXm hL, top_add, top_add]
