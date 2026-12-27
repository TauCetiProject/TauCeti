/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Termwise Fourier transformation

Summability of the L¹ norms permits termwise Fourier transformation at every frequency.
The companion estimates in `TauCeti.MeasureTheory.Function.Lp.InfiniteSum` give integrability
of the pointwise sum and control its spatial moments by summing absolute moments.
-/

public section
open MeasureTheory Real
open scoped FourierTransform RealInnerProductSpace ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Countable ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ι → E → V}

/-- Taking a Fourier integral commutes with an absolutely integrable series. -/
theorem hasSum_fourier_of_summable_integral_norm (hi : ∀ n, Integrable (F n))
    (hs : Summable fun n ↦ ∫ x, ‖F n x‖) (ξ : E) :
    HasSum (fun n ↦ 𝓕 (F n) ξ) (𝓕 (fun x ↦ ∑' n, F n x) ξ) := by
  let G : ι → E → V := fun n x ↦ 𝐞 (-⟪x, ξ⟫) • F n x
  have hi' (n : ι) : Integrable (G n) :=
    (Real.fourierIntegral_convergent_iff ξ).2 (hi n)
  have hs' : Summable fun n ↦ ∫ x, ‖G n x‖ := by simpa only [G, Circle.norm_smul] using hs
  simpa only [fourier_eq, G, Circle.smul_def, tsum_const_smul''] using
    hasSum_integral_of_summable_integral_norm hi' hs'

end TauCeti
