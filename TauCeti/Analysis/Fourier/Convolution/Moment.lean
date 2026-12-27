/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.MeanInequalities.Pow

/-! Nonnegative spatial moments of convolution products. -/

public section
open MeasureTheory Real ContinuousLinearMap
open scoped FourierTransform SchwartzMap Convolution

namespace TauCeti

/-- Moments of any nonnegative order pass to the convolution of two integrable functions. -/
theorem integrable_norm_rpow_mul_norm_convolution {E 𝕜 : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [SFinite μ] [μ.IsAddRightInvariant] [SFinite ν]
    {β : ℝ} (hβ : 0 ≤ β)
    {K f : E → 𝕜} (hi : Integrable K ν)
    (hw : Integrable (fun x ↦ ‖x‖ ^ β * ‖K x‖) ν)
    (hf : Integrable f μ) (hf' : Integrable (fun x ↦ ‖x‖ ^ β * ‖f x‖) μ) :
    Integrable (fun x ↦ ‖x‖ ^ β * ‖(K ⋆[mul 𝕜 𝕜, ν] f) x‖) μ := by
  have hwf : Integrable (fun p : E × E ↦ ‖p.1‖ ^ β • (K p.2 * f (p.1 - p.2)))
      (μ.prod ν) := by
    have h1 := hw.convolution_integrand (mul ℝ ℝ) hf.norm
    have h2 := hi.norm.convolution_integrand (mul ℝ ℝ) hf'
    have h3 := hi.convolution_integrand (mul 𝕜 𝕜) hf
    refine ((h1.add h2).const_mul (2 ^ (max β 1 - 1))).mono' ?_ (.of_forall fun ⟨x, y⟩ ↦ ?_)
    · exact (measurable_fst.norm.pow_const β).aestronglyMeasurable.smul
        h3.aestronglyMeasurable
    simp only [Pi.add_apply, mul_apply', norm_smul, norm_mul, Real.norm_of_nonneg
      (rpow_nonneg (norm_nonneg _) _)]
    have hx : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa using norm_add_le y (x - y)
    calc
      _ ≤ 2 ^ (max β 1 - 1) * (‖y‖ ^ β + ‖x - y‖ ^ β) * (‖K y‖ * ‖f (x - y)‖) := by
        exact mul_le_mul_of_nonneg_right ((rpow_le_rpow (norm_nonneg x) hx hβ).trans
          (rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow
            (norm_nonneg _) (norm_nonneg _) hβ)) (by positivity)
      _ = _ := by ring
  simpa only [convolution_def, mul_apply', integral_smul, norm_smul,
    Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)] using hwf.integral_prod_left.norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Multiplication by the Fourier transform of a kernel with finite moment sends a
Schwartz test to a function with the same finite moment under inverse transform. -/
theorem integrable_norm_rpow_mul_norm_fourierInv_mul {β : ℝ} (hβ : 0 ≤ β)
    {K : E → ℂ} (hi : Integrable K) (hw : Integrable fun x ↦ ‖x‖ ^ β * ‖K x‖)
    (φ : 𝓢(E, ℂ)) :
    Integrable (fun x ↦ ‖x‖ ^ β * ‖𝓕⁻ (fun ξ ↦ 𝓕 K ξ * 𝓕 φ ξ) x‖) := by
  have h (x : E) := convolution_fourierInv_eq (mul ℂ ℂ) hi (𝓕 φ : 𝓢(E, ℂ)).integrable x
  simp only [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq,
    mul_apply'] at h
  simp_rw [← h]
  exact integrable_norm_rpow_mul_norm_convolution hβ hi hw φ.integrable
    (φ.integrable_norm_rpow_mul_norm hβ)

end TauCeti
