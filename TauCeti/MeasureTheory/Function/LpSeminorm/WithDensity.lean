/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Scalar multiplication as a change of measure in Lᵖ

For a finite exponent, multiplying a function by a measurable scalar coefficient
is equivalent in Lᵖ seminorm to weighting the measure by the coefficient's extended norm
to that exponent. This permits approximation in weighted spaces without dividing
by a coefficient, including on its zero set. For a weight with values in `ℝ≥0∞`, the
`p`-th power of the weighted seminorm is the integral of `‖f‖ₑ ^ p * w`.

For `p = 1`, the seminorm for the image by a map `g` of a measure with density `w` is the integral
`∫⁻ x, w x * ‖f (g x)‖ₑ ∂μ` (`MeasureTheory.eLpNorm_one_map_withDensity`).

For a vector-valued `W` in a finite Euclidean space, the weighted integrals of `‖φ‖²` with the
densities `1_A ‖W j‖²` of the coordinates add up to the one with density `1_A ‖W‖²`
(`MeasureTheory.sum_lintegral_eNorm_indicator_mul_star_sq`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α 𝕜 ε : Type*} [MeasurableSpace α]
  [TopologicalSpace 𝕜] [ContinuousENorm 𝕜] [TopologicalSpace ε] [ContinuousENorm ε]
  [SMul 𝕜 ε] [ContinuousSMul 𝕜 ε] [ENormSMulClass 𝕜 ε]
  {μ : Measure α} {p : ℝ≥0∞}

/-- Scalar multiplication by a coefficient `w` is a change of measure with density `‖w‖ₑ^p`.
The coefficient may vanish; neither function needs finite Lᵖ norm. For multiplication in a
normed division ring, take `ε = 𝕜` and rewrite `w • f` with `smul_eq_mul`. -/
theorem eLpNorm_smul_eq_eLpNorm_withDensity {w : α → 𝕜} {f : α → ε}
    (hw : AEStronglyMeasurable w μ) (hf : AEStronglyMeasurable f μ) (hp : p ≠ ∞) :
    eLpNorm (w • f) p μ =
      eLpNorm f p (μ.withDensity fun x ↦ ‖w x‖ₑ ^ p.toReal) := by
  have hfw := hf.mono_ac (withDensity_absolutelyContinuous μ fun x ↦ ‖w x‖ₑ ^ p.toReal)
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [eLpNorm_exponent_zero (hw.smul hf), eLpNorm_exponent_zero hfw]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (hw.smul hf),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hfw,
    lintegral_withDensity_eq_lintegral_mul₀ (hw.eNorm.pow_const _) (hf.eNorm.pow_const _)]
  congr 1
  apply lintegral_congr
  intro x
  simp [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]

/-- The `L¹` seminorm of `f` for the image by `g` of the measure with density `w` is the integral of
`w * ‖f ∘ g‖ₑ`. -/
theorem eLpNorm_one_map_withDensity {β : Type*} [MeasurableSpace β] {w : α → ℝ≥0∞} {g : α → β}
    {f : β → ε} (hw : AEMeasurable w μ) (hg : AEMeasurable g (μ.withDensity w))
    (hf : AEStronglyMeasurable f ((μ.withDensity w).map g)) :
    eLpNorm f 1 ((μ.withDensity w).map g) = ∫⁻ x, w x * ‖f (g x)‖ₑ ∂μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf, lintegral_map' hf.eNorm hg]
  exact lintegral_withDensity_eq_lintegral_mul₀' hw (hf.comp_aemeasurable hg).eNorm

/-- For `0 < r < ∞` and an a.e.-measurable weight `w`, the integral of `‖f‖ₑ ^ r * w` is the `r`-th
power of the `Lʳ` seminorm of the a.e. strongly measurable function `f` for `μ.withDensity w`. -/
theorem lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow {w : α → ℝ≥0∞} {f : α → ε} {r : ℝ}
    (hw : AEMeasurable w μ) (hf : AEStronglyMeasurable f (μ.withDensity w)) (hr : 0 < r) :
    ∫⁻ x, ‖f x‖ₑ ^ r * w x ∂μ = eLpNorm f (.ofReal r) (μ.withDensity w) ^ r := by
  have h := lintegral_rpow_enorm_eq_eLpNorm_rpow (ENNReal.ofReal_pos.2 hr).ne'
    ENNReal.ofReal_ne_top hf
  rw [ENNReal.toReal_ofReal hr.le] at h
  rw [← h, lintegral_withDensity_eq_lintegral_mul₀' hw (hf.eNorm.pow_const r)]
  exact lintegral_congr fun x ↦ mul_comm _ _

/-- For null measurable `A`, a.e. measurable `φ` and a.e. strongly measurable `W`, the sum over `j`
of `∫ ‖1_A φ conj W_j‖²` is `∫ ‖φ‖²` for the measure of density `1_A ‖W‖²`. -/
theorem sum_lintegral_eNorm_indicator_mul_star_sq {𝕜 I : Type*} [RCLike 𝕜] [Fintype I]
    {A : Set α} (hA : NullMeasurableSet A μ) {φ : α → 𝕜} (hφ : AEMeasurable φ μ)
    {W : α → EuclideanSpace 𝕜 I} (hW : AEStronglyMeasurable W μ) :
    ∑ j : I, ∫⁻ y, ‖A.indicator φ y * star (W y j)‖ₑ ^ 2 ∂μ =
      ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μ.withDensity fun y ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2 := by
  have h_dens : AEMeasurable (fun y ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2) μ :=
    (aemeasurable_one.indicator₀ hA).mul (hW.eNorm.pow_const 2)
  have h_term (j : I) : AEMeasurable (fun y ↦ ‖A.indicator φ y * star (W y j)‖ₑ ^ 2) μ :=
    ((hφ.indicator₀ hA).mul (continuous_star.comp_aestronglyMeasurable
      ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable hW)).aemeasurable).eNorm.pow_const 2
  rw [← lintegral_finsetSum' _ fun j _ ↦ h_term j,
    lintegral_withDensity_eq_lintegral_mul₀ h_dens (hφ.eNorm.pow_const 2)]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.mul_apply, eNorm_mul, mul_pow, RCLike.star_def, RCLike.eNorm_conj,
    ← Finset.mul_sum, ← PiLp.eNorm_sq_eq_of_L2]
  by_cases hy : y ∈ A
  · simp [Set.indicator_of_mem hy, mul_comm]
  · simp [Set.indicator_of_notMem hy]

end MeasureTheory
