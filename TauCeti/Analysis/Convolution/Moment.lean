/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.MeanInequalities.Pow

/-!
# Moments of bilinear convolutions

A finite nonnegative spatial moment is preserved under convolution. Splitting the weight
between the two factors bounds the result by ordinary and weighted L¹ norms.
-/

public section
open MeasureTheory Real ContinuousLinearMap
open scoped Convolution

namespace TauCeti

/-- Moments of any nonnegative order pass to the convolution of two integrable functions. -/
theorem integrable_norm_rpow_mul_norm_convolution {E 𝕜 U V W : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedSpace ℝ W]
    [SeminormedAddGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E]
    {μ ν : Measure E} [SFinite μ] [μ.IsAddRightInvariant] [SFinite ν]
    (B : U →L[𝕜] V →L[𝕜] W) {β : ℝ} (hβ : 0 ≤ β)
    {K : E → U} {f : E → V} (hi : Integrable K ν)
    (hw : Integrable (fun x ↦ ‖x‖ ^ β * ‖K x‖) ν)
    (hf : Integrable f μ) (hf' : Integrable (fun x ↦ ‖x‖ ^ β * ‖f x‖) μ) :
    Integrable (fun x ↦ ‖x‖ ^ β * ‖(K ⋆[B, ν] f) x‖) μ := by
  have hwf : Integrable (fun p : E × E ↦ ‖p.1‖ ^ β • B (K p.2) (f (p.1 - p.2)))
      (μ.prod ν) := by
    have h1 := hw.convolution_integrand (mul ℝ ℝ) hf.norm
    have h2 := hi.norm.convolution_integrand (mul ℝ ℝ) hf'
    have h3 := hi.convolution_integrand B hf
    refine ((h1.add h2).const_mul (2 ^ (max β 1 - 1) * ‖B‖)).mono' ?_
      (.of_forall fun ⟨x, y⟩ ↦ ?_)
    · have h : Measurable (fun p : E × E ↦ ‖p.1‖ ^ β) :=
        (continuous_norm.measurable.comp measurable_fst).pow_const β
      exact h.aestronglyMeasurable.smul h3.aestronglyMeasurable
    simp only [Pi.add_apply, mul_apply', norm_smul, Real.norm_of_nonneg
      (rpow_nonneg (norm_nonneg _) _)]
    calc
      _ ≤ 2 ^ (max β 1 - 1) * (‖y‖ ^ β + ‖x - y‖ ^ β) *
          (‖B‖ * ‖K y‖ * ‖f (x - y)‖) := by
        refine mul_le_mul ?_ (B.le_opNorm₂ _ _) (norm_nonneg _) (by positivity)
        exact (rpow_le_rpow (norm_nonneg x) (norm_le_norm_add_norm_sub' x y) hβ).trans
          (rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow
            (norm_nonneg _) (norm_nonneg _) hβ)
      _ = _ := by ring
  simpa only [convolution_def, integral_smul, norm_smul,
    Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)] using hwf.integral_prod_left.norm

end TauCeti
