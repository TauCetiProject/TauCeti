/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous
-- Proof-only: Gaussian regularizations at Lebesgue values,
-- `MeasureTheory.Integrable.tendsto_integral_gaussian_smul_of_tendsto_average_norm_sub`.
import TauCeti.Analysis.SpecialFunctions.Gaussian.ApproximateIdentity

/-!
# Fourier inversion on `L¹` without continuity

On a finite-dimensional real inner product space `V`, the inverse Fourier transform of an
integrable function `v : V → E` is a bounded continuous function, and this map is injective on
`L¹` (`Real.Lp.fourierTransformInvCLM_injective`), so that every function in its range has a unique
integrable *datum* `v`. This file identifies the datum with the Fourier integral wherever the
latter is defined: if `𝓕⁻ v` is itself integrable, then `𝓕 (𝓕⁻ v) = v` almost everywhere. This is
Fourier inversion without any continuity hypothesis on `v`, in contrast to Mathlib's pointwise
`MeasureTheory.Integrable.fourier_fourierInv_eq`.

The inversion formula also holds pointwise at every *Lebesgue value*: if `f` and `𝓕 f` are
integrable and the mean oscillation `⨍_{B(x, r)} ‖f - v‖` tends to zero as `r → 0⁺`, then
`𝓕⁻ (𝓕 f) x = v`. The value `v` is prescribed rather than read off a representative of `f`. At a
point of continuity `f x` is such a value, and by the Lebesgue differentiation theorem so is `f x`
at almost every `x`.

## Main results

* `MeasureTheory.Integrable.fourier_fourierInv_ae_eq`,
  `MeasureTheory.Integrable.fourierInv_fourier_ae_eq`: almost-everywhere Fourier inversion for an
  integrable function with integrable transform.
* `MeasureTheory.Integrable.fourierInv_fourier_eq_of_tendsto_average_norm_sub`,
  `MeasureTheory.Integrable.fourier_fourierInv_eq_of_tendsto_average_norm_sub`: Fourier inversion
  at a Lebesgue value.

## References

The almost-everywhere proof tests against Schwartz functions, which Mathlib's Fourier transform
maps onto themselves, and moves both transforms across the pairing by the self-duality
`MeasureTheory.Integrable.integral_bilin_fourier_eq`, as in
`MeasureTheory.Integrable.ae_eq_zero_of_fourier_eq_zero`.

The pointwise inversion compares two limits of the Gaussian regularizations. Mathlib's
`Real.tendsto_integral_gaussian_smul` identifies their limit with `𝓕⁻ (𝓕 f) x`, and
`MeasureTheory.Integrable.tendsto_integral_gaussian_smul_of_tendsto_average_norm_sub` identifies
it with the Lebesgue value. See also T. Hytönen, J. van Neerven, M. Veraar and L. Weis,
*Analysis in Banach Spaces, Volume I*, Section 2.4.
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

section LebesgueValue

open Complex Filter Metric Module Topology
open scoped ENNReal Real

namespace MeasureTheory.Integrable

/-- **Fourier inversion at Lebesgue values.** If `f` and its Fourier transform are integrable and
`v` is a Lebesgue value of `f` at `x`, that is, the mean oscillation `⨍_{B(x, r)} ‖f - v‖` tends to
zero as `r → 0⁺`, then `𝓕⁻ (𝓕 f) x = v`. No continuity of `f` is assumed; compare Mathlib's
`MeasureTheory.Integrable.fourierInv_fourier_eq` at points of continuity. -/
theorem fourierInv_fourier_eq_of_tendsto_average_norm_sub (hf : Integrable f)
    (hf' : Integrable (𝓕 f)) {x : V} {v : E}
    (hv : Tendsto (fun r => ⨍ y in ball x r, ‖f y - v‖) (𝓝[>] 0) (𝓝 0)) :
    𝓕⁻ (𝓕 f) x = v := by
  refine tendsto_nhds_unique (Real.tendsto_integral_gaussian_smul hf hf' x)
    ((hf.tendsto_integral_gaussian_smul_of_tendsto_average_norm_sub hv).congr' ?_)
  -- For `c > 0` the real Gaussian multiplier is Mathlib's complex one.
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [← coe_smul, ofReal_mul, ofReal_cpow (by positivity : 0 ≤ π * c), ofReal_exp,
    ofReal_div, ofReal_natCast, ofReal_ofNat, ofReal_neg, ofReal_pow]

/-- **Fourier inversion at Lebesgue values.** If `f` and its Fourier transform are integrable and
`v` is a Lebesgue value of `f` at `x`, that is, the mean oscillation `⨍_{B(x, r)} ‖f - v‖` tends to
zero as `r → 0⁺`, then `𝓕 (𝓕⁻ f) x = v`. Compare Mathlib's
`MeasureTheory.Integrable.fourier_fourierInv_eq` at points of continuity. -/
theorem fourier_fourierInv_eq_of_tendsto_average_norm_sub (hf : Integrable f)
    (hf' : Integrable (𝓕 f)) {x : V} {v : E}
    (hv : Tendsto (fun r => ⨍ y in ball x r, ‖f y - v‖) (𝓝[>] 0) (𝓝 0)) :
    𝓕 (𝓕⁻ f) x = v := by
  rw [Real.fourierInv_comm]
  exact hf.fourierInv_fourier_eq_of_tendsto_average_norm_sub hf' hv

end MeasureTheory.Integrable

end LebesgueValue
