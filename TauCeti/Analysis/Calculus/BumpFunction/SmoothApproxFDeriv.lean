/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher

import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
/-!
# Smooth approximation with almost-everywhere derivative convergence

A Lipschitz map between finite-dimensional real normed spaces admits smooth approximations
with the same Lipschitz constant, converging uniformly and with derivatives converging almost
everywhere on each prescribed compact set. This uses Rademacher differentiation under the
convolution integral, and the localized approximate identity in \(L^1\).
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution ContDiff NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : ℝ≥0} {f : E → F}

private theorem fderiv_normed_convolution (hf : LipschitzWith K f)
    (ρ : ContDiffBump (0 : E)) (x : E) :
    fderiv ℝ (ρ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] f) x =
      (ρ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] fderiv ℝ f) x := by
  let μ : Measure E := Measure.addHaar
  let κ : E → ℝ := ρ.normed μ
  have hκ : Continuous κ := ρ.continuous_normed
  have hκc : HasCompactSupport κ := ρ.hasCompactSupport_normed
  have hmeas (y : E) : AEStronglyMeasurable (fun z ↦ κ z • f (y - z)) μ :=
    (hκ.smul (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hcont : Continuous (fun z ↦ κ z • f (x - z)) :=
    hκ.smul (hf.continuous.comp (continuous_const.sub continuous_id))
  have hint : Integrable (fun z ↦ κ z • f (x - z)) μ :=
    hcont.integrable_of_hasCompactSupport (hκc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_smul_subset_left κ (fun z ↦ f (x - z))))
  have hmeas' : AEStronglyMeasurable (fun z ↦ κ z • fderiv ℝ f (x - z)) μ := by
    borelize (E →L[ℝ] F)
    exact (hκ.measurable.smul ((measurable_fderiv ℝ f).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hlip : ∀ᵐ z ∂μ, ∀ y ∈ (univ : Set E),
      ‖κ z • f (y - z) - κ z • f (x - z)‖ ≤ (‖κ z‖ * (K : ℝ)) * ‖y - x‖ := by
    apply Eventually.of_forall
    intro z y _
    rw [← smul_sub, norm_smul, mul_assoc]
    gcongr
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hf.dist_le_mul (y - z) (x - z)
  have hbound : Integrable (fun z ↦ ‖κ z‖ * (K : ℝ)) μ :=
    (hκ.integrable_of_hasCompactSupport hκc).norm.mul_const _
  have hdiff : ∀ᵐ z ∂μ, HasFDerivAt (fun y ↦ κ z • f (y - z)) (κ z • fderiv ℝ f (x - z)) x := by
    have hAE := (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (hf.ae_differentiableAt (μ := μ))
    filter_upwards [hAE] with z hz
    have ha : HasFDerivAt (fun y : E ↦ y - z) (.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const z
    have hb := (hz.hasFDerivAt.comp x ha).const_smul (κ z)
    rw [ContinuousLinearMap.comp_id] at hb
    exact hb
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip' (s := univ) univ_mem
    (fun y _ ↦ hmeas y) hint hmeas' hlip hbound hdiff).2.fderiv

/-- Smooth approximations of a Lipschitz map preserve its Lipschitz constant and converge
uniformly, with derivatives converging almost everywhere on a prescribed compact set. -/
theorem LipschitzWith.exists_seq_contDiff_lipschitzWith_tendstoUniformly_ae_fderiv
    (hf : LipschitzWith K f) {s : Set E} (hs : IsCompact s) :
    ∃ g : ℕ → E → F, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, LipschitzWith K (g n)) ∧
      TendstoUniformly g f atTop ∧
      ∀ᵐ x ∂Measure.addHaar.restrict s,
        Tendsto (fun n ↦ fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  let μ : Measure E := Measure.addHaar
  choose ρ hρ hsmooth hlip hclose using fun n : ℕ ↦
    hf.exists_contDiffBump_normed_convolution
      (δ := 1 / ((n : ℝ) + 1)) (ε := 1 / ((n : ℝ) + 1)) (by positivity) (by positivity)
  let g (n : ℕ) := (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hscale : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ (ρ n).rOut_pos.le) hρ
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hfMem : MemLp (fderiv ℝ f) 1 (μ.restrict (thickening 1 s)) := by
    borelize (E →L[ℝ] F)
    have : IsFiniteMeasure (μ.restrict (thickening 1 s)) :=
      isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
        hs.cthickening.measure_ne_top (measure_mono (thickening_subset_cthickening (1 : ℝ) s)))
    exact (memLp_const (K : ℝ)).mono' (measurable_fderiv ℝ f).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ norm_fderiv_le_of_lipschitz ℝ hf)
  have hmed : TendstoInMeasure (μ.restrict s) (fun n x ↦ fderiv ℝ (g n) x) atTop
      (fderiv ℝ f) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have heq (n : ℕ) : (fun x ↦ fderiv ℝ (g n) x) =
        (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f := funext (fderiv_normed_convolution hf (ρ n))
    simpa only [heq] using
      TauCeti.tendsto_eLpNorm_normed_convolution_sub_restrict ENNReal.one_ne_top hscale
        (δ := 1) zero_lt_one hfMem
  obtain ⟨a, ha, hconv⟩ := hmed.exists_seq_tendsto_ae
  refine ⟨g ∘ a, fun n ↦ hsmooth (a n), fun n ↦ hlip (a n), ?_, hconv⟩
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [((tendsto_one_div_add_atTop_nhds_zero_nat.comp ha.tendsto_atTop).eventually
    (gt_mem_nhds hε))] with n hn x
  rw [dist_comm]
  exact (hclose (a n) x).trans hn
