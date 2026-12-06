/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous

/-!
# Fourier inversion almost everywhere on `L¹`

On a finite-dimensional real inner product space `V`, the inverse Fourier transform of an
integrable function `v : V → E` is a bounded continuous function, and this map is injective on
`L¹` (`Real.Lp.fourierTransformInvCLM_injective`), so that every function in its range has a unique
integrable *datum* `v`. This file identifies the datum with the Fourier integral wherever the
latter is defined: if `𝓕⁻ v` is itself integrable, then `𝓕 (𝓕⁻ v) = v` almost everywhere. This is
Fourier inversion without any continuity hypothesis on `v`, in contrast to Mathlib's pointwise
`MeasureTheory.Integrable.fourier_fourierInv_eq`.

## Main results

* `MeasureTheory.Integrable.fourier_fourierInv_ae_eq`,
  `MeasureTheory.Integrable.fourierInv_fourier_ae_eq`: almost-everywhere Fourier inversion for an
  integrable function with integrable transform.

## References

The proof tests against Schwartz functions, which Mathlib's Fourier transform maps onto
themselves, and moves both transforms across the pairing by the self-duality
`MeasureTheory.Integrable.integral_bilin_fourier_eq`, as in
`MeasureTheory.Integrable.ae_eq_zero_of_fourier_eq_zero`.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ContDiff FourierTransform

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : V → E}

namespace MeasureTheory.Integrable

/-- **Fourier inversion almost everywhere.** If `v` is integrable and so is its inverse Fourier
transform, then the Fourier transform of `𝓕⁻ v` is `v` almost everywhere. No continuity of `v` is
assumed; compare `MeasureTheory.Integrable.fourier_fourierInv_eq`. -/
theorem fourier_fourierInv_ae_eq (hf : Integrable f) (hf' : Integrable (𝓕⁻ f)) :
    𝓕 (𝓕⁻ f) =ᵐ[volume] f := by
  refine ae_eq_of_integral_contDiff_smul_eq hf'.continuous_fourier.locallyIntegrable
    hf.locallyIntegrable fun φ hφ hφc ↦ ?_
  -- Test against the complex Schwartz function `φ` and move both transforms across the pairing.
  have hφC : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let φS : SchwartzMap V ℂ := (hφc.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap hφC
  have hφS : ∀ x, φS x = (φ x : ℂ) := fun x ↦ by simp [φS]
  have h₁ := ((𝓕 φS).integrable (μ := volume)).integral_bilin_fourierInv_eq hf (lsmul ℂ ℂ)
  have h₂ := (φS.integrable (μ := volume)).integral_bilin_fourier_eq hf' (lsmul ℂ ℂ)
  rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq] at h₁
  simp only [lsmul_apply, ← SchwartzMap.fourier_coe] at h₁ h₂
  simp only [hφS, Complex.coe_smul] at h₁ h₂
  rw [← h₂, h₁]

/-- **Fourier inversion almost everywhere.** If `f` is integrable and so is its Fourier transform,
then the inverse Fourier transform of `𝓕 f` is `f` almost everywhere. No continuity of `f` is
assumed; compare `MeasureTheory.Integrable.fourierInv_fourier_eq`. -/
theorem fourierInv_fourier_ae_eq (hf : Integrable f) (hf' : Integrable (𝓕 f)) :
    𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  have hinv : Integrable (𝓕⁻ f) := by
    rw [funext (Real.fourierInv_eq_fourier_neg f)]
    exact hf'.comp_neg
  rw [← Real.fourierInv_comm]
  exact hf.fourier_fourierInv_ae_eq hinv

end MeasureTheory.Integrable
