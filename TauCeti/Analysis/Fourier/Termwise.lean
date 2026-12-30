/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Termwise Fourier transformation

Summability of the L¹ norms permits termwise Fourier transformation at every frequency.
We first use a continuous additive character and continuous bilinear pairing with an arbitrary
measure, then specialize to the real inner product and volume.
The companion estimates in `TauCeti.MeasureTheory.Function.Lp.InfiniteSum` give integrability
of the pointwise sum and control its spatial moments by summing absolute moments.
-/

public section
open MeasureTheory Real
open scoped FourierTransform

namespace VectorFourier

variable {ι V : Type*} [Countable ι] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The Fourier integral of an absolutely integrable series is the sum of the Fourier integrals
at each frequency, for any continuous additive character and continuous bilinear pairing. -/
theorem hasSum_fourierIntegral_of_summable_integral_norm
    {𝕜 : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    {X : Type*} [AddCommGroup X] [Module 𝕜 X] [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {e : AddChar 𝕜 Circle} {μ : Measure X} {L : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜} {F : ι → X → V}
    (he : Continuous e) (hL : Continuous fun p : X × Y ↦ L p.1 p.2)
    (hi : ∀ n, Integrable (F n) μ) (hs : Summable fun n ↦ ∫ x, ‖F n x‖ ∂μ) (ξ : Y) :
    HasSum (fun n ↦ fourierIntegral e μ L (F n) ξ)
      (fourierIntegral e μ L (fun x ↦ ∑' n, F n x) ξ) := by
  let G : ι → X → V := fun n x ↦ e (-L x ξ) • F n x
  have hi' (n : ι) : Integrable (G n) μ := (fourierIntegral_convergent_iff he hL ξ).2 (hi n)
  have hs' : Summable fun n ↦ ∫ x, ‖G n x‖ ∂μ := by simpa only [G, Circle.norm_smul] using hs
  simpa only [fourierIntegral, G, Circle.smul_def, tsum_const_smul''] using
    hasSum_integral_of_summable_integral_norm hi' hs'

end VectorFourier

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Countable ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ι → E → V}

/-- Taking the Fourier transform commutes with an absolutely integrable series. -/
theorem hasSum_fourier_of_summable_integral_norm (hi : ∀ n, Integrable (F n))
    (hs : Summable fun n ↦ ∫ x, ‖F n x‖) (ξ : E) :
    HasSum (fun n ↦ 𝓕 (F n) ξ) (𝓕 (fun x ↦ ∑' n, F n x) ξ) :=
  VectorFourier.hasSum_fourierIntegral_of_summable_integral_norm (L := innerₗ E)
    continuous_fourierChar (innerSL ℝ).continuous₂ hi hs ξ

end TauCeti
