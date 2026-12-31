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
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals of derivatives of Lipschitz functions applied to vector fields

A uniform Lipschitz bound controls a scalar derivative applied to an integrable vector
field and gives convergence of the integrals when the derivatives converge almost everywhere.
For a compactly supported Lipschitz function, a locally integrable field suffices for
integrability of the pairing on a measurable set containing the support.

Products of forward difference quotients of two Lipschitz functions, one of them compactly
supported, converge under the integral against an additive Haar measure to the integral of the
product of the directional derivatives
(`LipschitzWith.tendsto_integral_inv_mul_sub_mul_inv_mul_sub`), and the product of the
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

/-- Difference quotients along a line of a Lipschitz function are uniformly bounded. -/
theorem norm_inv_mul_sub_add_smul_le (hu : LipschitzWith C u) (t : ℝ) (x v : E) :
    ‖t⁻¹ * (u (x + t • v) - u x)‖ ≤ C * ‖v‖ := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [inv_zero, zero_mul, norm_zero]
    positivity
  have ht' : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  have h := hu.dist_le_mul (x + t • v) x
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul] at h
  rw [norm_mul, norm_inv]
  calc ‖t‖⁻¹ * ‖u (x + t • v) - u x‖ ≤ ‖t‖⁻¹ * (C * (‖t‖ * ‖v‖)) := by gcongr
    _ = C * ‖v‖ := by field_simp

/-- A difference of a function under a translation by `t • v` with `t ∈ (0, 1]` vanishes outside
the closed `‖v‖`-thickening of its support. -/
theorem _root_.TauCeti.sub_add_smul_eq_zero_of_notMem_cthickening {M : Type*} [AddGroup M]
    {f : E → M} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {x v : E}
    (hx : x ∉ cthickening ‖v‖ (tsupport f)) : f (x + t • v) - f x = 0 := by
  have h1 : f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (self_subset_cthickening _ h)
  have h2 : f (x + t • v) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hx
    refine mem_cthickening_of_dist_le x (x + t • v) ‖v‖ _ h ?_
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg v) ht.2
  rw [h1, h2, sub_self]

/-- The forward difference quotients along `v` of a function differentiable at `x` converge to
its derivative at `x` in the direction `v`. -/
theorem _root_.DifferentiableAt.tendsto_inv_mul_sub_add_smul {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • v) - f x)) (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
  have h : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hf.hasFDerivAt.hasLineDerivAt v
  simpa using h.tendsto_slope_zero_right

/-- The product of the directional derivatives of two Lipschitz functions, one of them compactly
supported, is integrable. -/
theorem integrable_fderiv_apply_mul_fderiv_apply_of_hasCompactSupport [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (hηL : LipschitzWith D η) (hηc : HasCompactSupport η) (huL : LipschitzWith C u) (v : E) :
    Integrable (fun x ↦ fderiv ℝ η x v * fderiv ℝ u x v) μ := by
  let K := tsupport η
  have hK : IsCompact K := hηc
  have hcont (f : E → ℝ) : Measurable (fun x ↦ fderiv ℝ f x v) :=
    measurable_fderiv_apply_const ℝ f v
  refine Integrable.mono' (g := K.indicator fun _ ↦ (D * ‖v‖) * (C * ‖v‖)) ?_ ?_ ?_
  · rw [integrable_indicator_iff hK.measurableSet]
    exact ContinuousOn.integrableOn_compact hK continuousOn_const
  · exact ((hcont η).mul (hcont u)).aestronglyMeasurable
  · refine .of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_mul]
      have h1 : ‖fderiv ℝ η x‖ ≤ D := norm_fderiv_le_of_lipschitz ℝ hηL
      have h2 : ‖fderiv ℝ u x‖ ≤ C := norm_fderiv_le_of_lipschitz ℝ huL
      gcongr
      · exact ((fderiv ℝ η x).le_opNorm v).trans (by gcongr)
      · exact ((fderiv ℝ u x).le_opNorm v).trans (by gcongr)
    · rw [indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ hx]
      simp

/-- Products of forward difference quotients of two Lipschitz functions, one of them compactly
supported, converge under the integral to the integral of the product of the directional
derivatives. -/
theorem tendsto_integral_inv_mul_sub_mul_inv_mul_sub [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] (hηL : LipschitzWith D η)
    (hηc : HasCompactSupport η) (huL : LipschitzWith C u) (v : E) :
    Tendsto (fun t : ℝ ↦ ∫ x, (t⁻¹ * (η (x + t • v) - η x)) *
        (t⁻¹ * (u (x + t • v) - u x)) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, fderiv ℝ η x v * fderiv ℝ u x v ∂μ)) := by
  let K := cthickening ‖v‖ (tsupport η)
  have hK : IsCompact K := IsCompact.cthickening hηc
  apply tendsto_integral_filter_of_dominated_convergence
    (K.indicator fun _ ↦ (D * ‖v‖) * (C * ‖v‖))
  · refine Eventually.of_forall fun t ↦ ?_
    have hη := hηL.continuous
    have hu := huL.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_mul]
      exact mul_le_mul (hηL.norm_inv_mul_sub_add_smul_le t x v)
        (huL.norm_inv_mul_sub_add_smul_le t x v) (norm_nonneg _) (by positivity)
    · rw [TauCeti.sub_add_smul_eq_zero_of_notMem_cthickening ht hx, mul_zero, zero_mul,
        norm_zero, indicator_of_notMem hx]
  · rw [integrable_indicator_iff hK.measurableSet]
    exact ContinuousOn.integrableOn_compact hK continuousOn_const
  · filter_upwards [hηL.ae_differentiableAt (μ := μ), huL.ae_differentiableAt (μ := μ)] with
      x hxη hxu
    exact (hxη.tendsto_inv_mul_sub_add_smul v).mul (hxu.tendsto_inv_mul_sub_add_smul v)

end LipschitzWith
