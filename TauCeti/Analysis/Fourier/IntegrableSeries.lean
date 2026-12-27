/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum

/-! Termwise Fourier transformation of series converging absolutely in L¹. -/

public section
open MeasureTheory Real
open scoped FourierTransform RealInnerProductSpace ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Countable ι]
    {F : ι → E → ℂ}

/-- Taking a Fourier integral commutes with an absolutely integrable series. -/
theorem hasSum_fourier_of_summable_integral_norm (hi : ∀ n, Integrable (F n))
    (hs : Summable fun n ↦ ∫ x, ‖F n x‖) (ξ : E) :
    HasSum (fun n ↦ 𝓕 (F n) ξ) (𝓕 (fun x ↦ ∑' n, F n x) ξ) := by
  let G : ι → E → ℂ := fun n x ↦ 𝐞 (-⟪x, ξ⟫) • F n x
  have hi' (n : ι) : Integrable (G n) := by
    have hc : Continuous (fun x ↦ 𝐞 (-⟪x, ξ⟫)) :=
      continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
    refine (hi n).mono (hc.aestronglyMeasurable.smul (hi n).aestronglyMeasurable) ?_
    exact .of_forall fun x ↦ (Circle.norm_smul _ _).le
  have hs' : Summable fun n ↦ ∫ x, ‖G n x‖ := by simpa only [G, Circle.norm_smul] using hs
  simpa only [fourier_eq, G, Circle.smul_def, smul_eq_mul, tsum_mul_left] using
    hasSum_integral_of_summable_integral_norm hi' hs'

/-- Absolute convergence in L¹ gives an integrable pointwise sum almost everywhere. -/
theorem integrable_tsum_of_summable_integral_norm {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [CompleteSpace V] {μ : Measure X} {f : ι → X → V}
    (hi : ∀ i, Integrable (f i) μ) (hs : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ) :
    Integrable (fun x ↦ ∑' i, f i x) μ :=
  integrable_of_hasSum_of_summable_integral_norm hi hs
    ((ae_summable_norm_of_summable_integral_norm hi hs).mono fun _ h ↦ h.of_norm.hasSum)

/-- The spatial moment of a sum is integrable whenever the absolute moments are summable. -/
theorem integrable_norm_rpow_mul_norm_tsum {X V : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {μ : Measure X} {f : ι → X → V} {β : ℝ}
    (hi : ∀ n, AEStronglyMeasurable (f n) μ)
    (hw : ∀ n, Integrable (fun x ↦ ‖x‖ ^ β * ‖f n x‖) μ)
    (hs : Summable fun n ↦ ∫ x, ‖x‖ ^ β * ‖f n x‖ ∂μ) :
    Integrable (fun x ↦ ‖x‖ ^ β * ‖∑' n, f n x‖) μ := by
  let G : ι → X → V := fun n x ↦ (‖x‖ ^ β : ℝ) • f n x
  have hG (n : ι) (x : X) : ‖G n x‖ = ‖x‖ ^ β * ‖f n x‖ := by
    unfold G
    rw [norm_smul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  have hi' (n : ι) : Integrable (G n) μ := by
    refine (hw n).mono' ?_ (.of_forall fun x ↦ (hG n x).le)
    exact (measurable_norm.pow_const β).aestronglyMeasurable.smul (hi n)
  have hs' : Summable fun n ↦ ∫ x, ‖G n x‖ ∂μ := by simpa only [hG] using hs
  simpa only [G, tsum_const_smul'', norm_smul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
    using (integrable_tsum_of_summable_integral_norm hi' hs').norm

end TauCeti
