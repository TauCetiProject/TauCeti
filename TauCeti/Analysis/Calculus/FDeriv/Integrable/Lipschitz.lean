/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Calculus.LineDeriv.DifferenceQuotient

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Integrals of derivatives of Lipschitz functions applied to vector fields

A uniform Lipschitz bound controls a scalar derivative applied to an integrable vector
field and gives convergence of the integrals when the derivatives converge almost everywhere.
For a compactly supported Lipschitz function, a locally integrable field suffices for
integrability of the pairing on a measurable set containing the support.

Products of difference quotients of two Lipschitz functions, one of them compactly
supported, converge under the integral against an additive Haar measure to the integral of the
product of the directional derivatives
(`LipschitzWith.tendsto_integral_differenceQuotient_mul_differenceQuotient`), and the product of the
directional derivatives is integrable
(`LipschitzWith.integrable_fderiv_apply_mul_fderiv_apply_of_hasCompactSupport`).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace LipschitzWith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} {s : Set E}

private theorem fderiv_apply_measurable_bound {F : E → E} (hF : AEStronglyMeasurable F μ)
    {ψ : E → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ) :
    AEStronglyMeasurable (fun x ↦ fderiv ℝ ψ x (F x)) μ ∧
      ∀ x, ‖fderiv ℝ ψ x (F x)‖ ≤ (K : ℝ) * ‖F x‖ :=
  ⟨(continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((measurable_fderiv ℝ ψ).aestronglyMeasurable.prodMk hF),
    fun x ↦ (fderiv ℝ ψ x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hψ) (F x)⟩

/-- The restricted integrals of the derivatives of uniformly Lipschitz functions applied to
an integrable field converge to the pairing with the almost everywhere limit field. -/
theorem _root_.TauCeti.tendsto_setIntegral_fderiv_apply_of_lipschitzWith
    {ψ : ℕ → E → ℝ} {K : ℝ≥0}
    (hψ : ∀ n, LipschitzWith K (ψ n)) {F : E → E} (hF : IntegrableOn F s μ)
    {D : E → E →L[ℝ] ℝ}
    (hlim : ∀ᵐ x ∂μ.restrict s,
      Tendsto (fun n ↦ fderiv ℝ (ψ n) x) atTop (𝓝 (D x))) :
    Tendsto (fun n ↦ ∫ x in s, fderiv ℝ (ψ n) x (F x) ∂μ) atTop
      (𝓝 (∫ x in s, D x (F x) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun x ↦ (K : ℝ) * ‖F x‖)
    (fun n ↦ (fderiv_apply_measurable_bound hF.aestronglyMeasurable (hψ n)).1)
    (hF.norm.const_mul K)
    (fun n ↦ .of_forall (fderiv_apply_measurable_bound hF.aestronglyMeasurable (hψ n)).2)
    (hlim.mono fun x hx ↦ ((ContinuousLinearMap.apply ℝ ℝ (F x)).continuous.tendsto _).comp hx)

/-- Applying the derivative of a compactly supported Lipschitz function to a locally
integrable field is integrable on a measurable set containing the topological support. -/
theorem integrableOn_fderiv_apply_of_hasCompactSupport {ψ : E → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hs : MeasurableSet s)
    (hψs : tsupport ψ ⊆ s) {F : E → E} (hF : LocallyIntegrableOn F s μ) :
    IntegrableOn (fun x ↦ fderiv ℝ ψ x (F x)) s μ := by
  have hFi := hF.integrableOn_compact_subset hψs hψc.isCompact
  obtain ⟨hmeas, hbound⟩ := fderiv_apply_measurable_bound hFi.aestronglyMeasurable hψ
  have hI : IntegrableOn (fun x ↦ fderiv ℝ ψ x (F x)) (tsupport ψ) μ :=
    (hFi.norm.const_mul K).mono' hmeas (.of_forall hbound)
  exact hI.of_forall_sdiff_eq_zero hs fun x hx ↦ by
    rw [fderiv_of_notMem_tsupport ℝ hx.2, zero_apply]

end LipschitzWith

namespace LipschitzWith

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u η : E → ℝ} {C D : ℝ≥0}

/-- The product of directional derivatives of two Lipschitz functions, in possibly different
directions, is integrable if the first function is compactly supported. The measure must be
finite on compact sets, and open sets must be measurable. -/
theorem integrable_fderiv_apply_mul_fderiv_apply_of_hasCompactSupport [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (hηL : LipschitzWith D η) (hηc : HasCompactSupport η) (huL : LipschitzWith C u) (v w : E) :
    Integrable (fun x ↦ fderiv ℝ η x v * fderiv ℝ u x w) μ := by
  have hbound {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) (x d : E) :
      ‖fderiv ℝ f x d‖ ≤ L * ‖d‖ :=
    (fderiv ℝ f x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hf) _
  apply memLp_one_iff_integrable.mp
  refine (hηc.fderiv_apply (𝕜 := ℝ) v).mul_right.memLp_of_bound
    ((measurable_fderiv_apply_const (𝕜 := ℝ) (f := η) v).mul
      (measurable_fderiv_apply_const (𝕜 := ℝ) (f := u) w)).aestronglyMeasurable
    ((D * ‖v‖) * (C * ‖w‖)) ?_
  refine Eventually.of_forall fun x ↦ ?_
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hbound hηL x v) (hbound huL x w) (norm_nonneg _) (by positivity)

/-- Products of difference quotients of two Lipschitz functions, the first compactly supported,
converge under the integral as the step tends to zero through nonzero values in finite
dimensions with an additive Haar measure on the Borel sets. The limit is the integral of the
product of the directional derivatives. The directions can differ. -/
theorem tendsto_integral_differenceQuotient_mul_differenceQuotient [FiniteDimensional ℝ E]
    [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] (hηL : LipschitzWith D η)
    (hηc : HasCompactSupport η) (huL : LipschitzWith C u) (v w : E) :
    Tendsto (fun t : ℝ ↦ ∫ x, TauCeti.differenceQuotient η v t x *
        TauCeti.differenceQuotient u w t x ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ x, fderiv ℝ η x v * fderiv ℝ u x w ∂μ)) := by
  let K := cthickening ‖v‖ (tsupport η)
  have hK : IsCompact K := IsCompact.cthickening hηc
  apply tendsto_integral_filter_of_dominated_convergence
    (K.indicator fun _ ↦ (D * ‖v‖) * (C * ‖w‖))
  · refine Eventually.of_forall fun t ↦ ?_
    have hη := hηL.continuous
    have hu := huL.continuous
    simp_rw [TauCeti.differenceQuotient_apply, smul_eq_mul]
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ closedBall 0 1 :=
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds 0 zero_lt_one)
    filter_upwards [hsmall] with t ht
    have ht' : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_mul]
      exact mul_le_mul (hηL.norm_differenceQuotient_le t x v)
        (huL.norm_differenceQuotient_le t x w) (norm_nonneg _) (by positivity)
    · have hdist : dist x (x + t • v) ≤ ‖v‖ := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg v) ht'
      rw [TauCeti.differenceQuotient_apply,
        sub_eq_zero.mpr (TauCeti.apply_eq_apply_of_notMem_cthickening hdist hx),
        smul_zero, zero_mul, norm_zero, indicator_of_notMem hx]
  · rw [integrable_indicator_iff hK.measurableSet]
    exact ContinuousOn.integrableOn_compact hK continuousOn_const
  · filter_upwards [hηL.ae_differentiableAt (μ := μ), huL.ae_differentiableAt (μ := μ)] with
      x hxη hxu
    simp_rw [TauCeti.differenceQuotient_apply, smul_eq_mul]
    exact ((hxη.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero).mul
      ((hxu.hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero)

end LipschitzWith
