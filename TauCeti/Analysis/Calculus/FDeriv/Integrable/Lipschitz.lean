/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals of derivatives of Lipschitz functions applied to vector fields

A uniform Lipschitz bound controls a scalar derivative applied to an integrable vector
field and gives convergence of the integrals when the derivatives converge almost everywhere.
For a compactly supported Lipschitz function, a locally integrable field suffices for
integrability of the pairing on a measurable set containing the support.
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
