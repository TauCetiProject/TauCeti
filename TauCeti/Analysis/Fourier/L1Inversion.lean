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
-- Proof-only: Gaussian regularizations of `𝓕⁻ (𝓕 f)`, `Real.tendsto_integral_gaussian_smul`.
import Mathlib.Analysis.Fourier.Inversion
-- Proof-only: approximate identities at Lebesgue values,
-- `TauCeti.tendsto_convolution_dilation_of_memLp`.
import TauCeti.MeasureTheory.Integral.MaximalFunction.ApproximateIdentity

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
* `Real.tendsto_integral_gaussian_smul_of_tendsto_average_norm_sub`: the Gaussian regularizations
  of an integrable function converge to its Lebesgue value at a point.
* `MeasureTheory.Integrable.fourierInv_fourier_eq_of_tendsto_average_norm_sub`,
  `MeasureTheory.Integrable.fourier_fourierInv_eq_of_tendsto_average_norm_sub`: Fourier inversion
  at a Lebesgue value.

## References

The almost-everywhere proof tests against Schwartz functions, which Mathlib's Fourier transform
maps onto themselves, and moves both transforms across the pairing by the self-duality
`MeasureTheory.Integrable.integral_bilin_fourier_eq`, as in
`MeasureTheory.Integrable.ae_eq_zero_of_fourier_eq_zero`.

The pointwise inversion compares two limits of the Gaussian regularizations. Mathlib's
`Real.tendsto_integral_gaussian_smul` identifies their limit with `𝓕⁻ (𝓕 f) x`, and the Gaussian
is a radially decreasing approximate identity, so `TauCeti.tendsto_convolution_dilation_of_memLp`
identifies it with the Lebesgue value. The normalisation of the Gaussian kernel follows Mathlib's
proof of `Real.tendsto_integral_gaussian_smul'`, which treats points of continuity. See also
T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
Section 2.4.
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

namespace Real

/-- **Gaussian regularizations converge at Lebesgue values.** Let `f` be integrable and let `v`
be a Lebesgue value of `f` at `x`, that is, the mean oscillation `⨍_{B(x, r)} ‖f - v‖` tends to
zero as `r → 0⁺`. Then the Gaussian regularizations of `f` at `x` tend to `v`. This extends
Mathlib's `Real.tendsto_integral_gaussian_smul'` from points of continuity to Lebesgue values. -/
theorem tendsto_integral_gaussian_smul_of_tendsto_average_norm_sub (hf : Integrable f)
    {x : V} {v : E} (hv : Tendsto (fun r => ⨍ y in ball x r, ‖f y - v‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun c : ℝ ↦
      ∫ w : V, ((π * c : ℂ) ^ (finrank ℝ V / 2 : ℂ) * cexp (-π ^ 2 * c * ‖x - w‖ ^ 2)) • f w)
      atTop (𝓝 v) := by
  -- The Gaussian kernel of unit mass is its own radially decreasing majorant.
  set φ : V → ℝ := fun w ↦ π ^ (finrank ℝ V / 2 : ℝ) * Real.exp (-π ^ 2 * ‖w‖ ^ 2) with hφ
  set ρ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (π ^ (finrank ℝ V / 2 : ℝ) * Real.exp (-π ^ 2 * t ^ 2))
  have hρ : AntitoneOn ρ (Set.Ici 0) := fun s hs t _ hst ↦
    ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 <| by nlinarith [pi_pos, mul_le_mul hst hst hs (hs.trans hst)])
      (by positivity)
  have hφ1 : ∫ w, φ w = 1 := by
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
    nth_rewrite 2 [← pow_one π]
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_sub pi_pos, ← rpow_mul pi_nonneg,
      ← rpow_add pi_pos]
    ring_nf
    exact rpow_zero _
  have hφint : Integrable φ := integrable_of_integral_eq_one hφ1
  have hρφ (y : V) : ρ ‖y‖ = ‖φ y‖ₑ := by
    rw [Real.eNorm_of_nonneg (by positivity)]
  have hmass : ∫⁻ y : V, ρ ‖y‖ ≠ (⊤ : ℝ≥0∞) := by
    simp only [hρφ]
    exact hφint.hasFiniteIntegral.ne
  have A := TauCeti.tendsto_convolution_dilation_of_memLp (𝕜 := ℝ) hρ hmass
    hφint.aestronglyMeasurable (.of_forall fun y ↦ (hρφ y).ge) le_rfl
    (memLp_one_iff_integrable.2 hf) hv
  rw [hφ1, one_smul] at A
  -- Dilate by `ε = c ^ (-1 / 2)` and reflect the convolution variable. The scalar computation
  -- is the one in Mathlib's proof of `Real.tendsto_integral_gaussian_smul'`.
  have B : Tendsto (fun c : ℝ ↦ (c ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_rpow_atTop (by norm_num))
  refine (A.comp B).congr' ?_
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  simp only [Function.comp_apply, inv_inv, inv_pow, convolution_def,
    ContinuousLinearMap.lsmul_apply]
  rw [← integral_sub_left_eq_self _ volume x]
  congr with w
  simp only [sub_sub_cancel]
  rw [← coe_smul]
  congr
  rw [smul_eq_mul, hφ, ofReal_mul, ofReal_mul, ofReal_exp, ← mul_assoc]
  congr
  · rw [ofReal_mul_cpow pi_nonneg, ← rpow_natCast, ← rpow_mul hc.le, mul_comm,
      ofReal_cpow pi_nonneg, ofReal_cpow hc.le]
    simp [div_eq_inv_mul]
  · norm_cast
    simp only [one_div, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_mul, neg_inj,
      ← rpow_natCast, ← rpow_mul hc.le, mul_assoc]
    simp

end Real

namespace MeasureTheory.Integrable

/-- **Fourier inversion at Lebesgue values.** If `f` and its Fourier transform are integrable and
`v` is a Lebesgue value of `f` at `x`, that is, the mean oscillation `⨍_{B(x, r)} ‖f - v‖` tends to
zero as `r → 0⁺`, then `𝓕⁻ (𝓕 f) x = v`. No continuity of `f` is assumed; compare Mathlib's
`MeasureTheory.Integrable.fourierInv_fourier_eq` at points of continuity. -/
theorem fourierInv_fourier_eq_of_tendsto_average_norm_sub (hf : Integrable f)
    (hf' : Integrable (𝓕 f)) {x : V} {v : E}
    (hv : Tendsto (fun r => ⨍ y in ball x r, ‖f y - v‖) (𝓝[>] 0) (𝓝 0)) :
    𝓕⁻ (𝓕 f) x = v :=
  tendsto_nhds_unique (Real.tendsto_integral_gaussian_smul hf hf' x)
    (Real.tendsto_integral_gaussian_smul_of_tendsto_average_norm_sub hf hv)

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
