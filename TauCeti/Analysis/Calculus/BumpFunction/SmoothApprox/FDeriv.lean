/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic

import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
/-!
# Smooth approximation with almost-everywhere derivative convergence

A Lipschitz map between finite-dimensional real normed spaces admits smooth approximations
with the same Lipschitz constant, converging uniformly and with derivatives converging almost
everywhere on each prescribed compact set. This uses the weak-derivative convolution identity
and the localized approximate identity in \(L^1\).

For compactly supported maps, the approximations have support in a fixed compact subset
of any given open neighborhood of the original support. They preserve a closed convex
range constraint, and their derivatives converge almost everywhere on the whole space.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution ContDiff NNReal Pointwise Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : ℝ≥0} {f : E → F}

/-- Derivatives of convolutions with normalized bumps whose radii tend to zero converge in
measure to the derivative of the Lipschitz function on a prescribed compact set. -/
theorem LipschitzWith.tendstoInMeasure_fderiv_normed_convolution
    (hf : LipschitzWith K f) {s : Set E} (hs : IsCompact s)
    {ρ : ℕ → ContDiffBump (0 : E)} (hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0))
    {μ : Measure E} [μ.IsAddHaarMeasure] :
    TendstoInMeasure (μ.restrict s)
      (fun n ↦ fderiv ℝ ((ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] f)) atTop (fderiv ℝ f) := by
  have hfMem : MemLp (fderiv ℝ f) 1 (μ.restrict (thickening 1 s)) := by
    borelize (E →L[ℝ] F)
    have : IsFiniteMeasure (μ.restrict (thickening 1 s)) :=
      isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
        hs.cthickening.measure_ne_top (measure_mono (thickening_subset_cthickening (1 : ℝ) s)))
    exact (memLp_const (K : ℝ)).mono' (measurable_fderiv ℝ f).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ norm_fderiv_le_of_lipschitz ℝ hf)
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have heq (n : ℕ) : (fun x ↦ fderiv ℝ ((ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] f) x) =
      (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f := funext (hf.fderiv_normed_convolution (ρ n))
  simpa only [heq] using
    TauCeti.tendsto_eLpNorm_normed_convolution_sub_restrict ENNReal.one_ne_top hρ
      (δ := 1) zero_lt_one hfMem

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
  have hmed := hf.tendstoInMeasure_fderiv_normed_convolution (μ := μ) hs hscale
  obtain ⟨a, ha, hconv⟩ := hmed.exists_seq_tendsto_ae
  refine ⟨g ∘ a, fun n ↦ hsmooth (a n), fun n ↦ hlip (a n), ?_, hconv⟩
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [((tendsto_one_div_add_atTop_nhds_zero_nat.comp ha.tendsto_atTop).eventually
    (gt_mem_nhds hε))] with n hn x
  rw [dist_comm]
  exact (hclose (a n) x).trans hn

/-- A compactly supported Lipschitz map with values in a closed convex set has smooth
approximations with the same Lipschitz bound and convex range constraint. Their supports
lie in one compact subset of any prescribed open neighborhood of the original support.
The maps converge uniformly and their derivatives converge almost everywhere. -/
theorem LipschitzWith.exists_seq_contDiff_hasCompactSupport_tendstoUniformly_ae_fderiv
    (hf : LipschitzWith K f) (hfc : HasCompactSupport f)
    {U : Set E} (hU : IsOpen U) (hfU : tsupport f ⊆ U)
    {C : Set F} (hC : Convex ℝ C) (hCc : IsClosed C) (hfC : ∀ x, f x ∈ C)
    {μ : Measure E} [μ.IsAddHaarMeasure] :
    ∃ (g : ℕ → E → F) (s : Set E), IsCompact s ∧ s ⊆ U ∧ tsupport f ⊆ s ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ LipschitzWith K (g n) ∧ tsupport (g n) ⊆ s ∧
        ∀ x, g n x ∈ C) ∧ TendstoUniformly g f atTop ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  obtain ⟨δ, hδ, s, hs, hsU, hfs, hgs⟩ :=
    hfc.exists_shrinking_normed_convolution_tsupport_subset (μ := μ) (hU.mem_nhdsSet.2 hfU)
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hδ
  let g (n : ℕ) := (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hρ := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) hδ
  have hmed := hf.tendstoInMeasure_fderiv_normed_convolution (μ := μ) hs hρ
  obtain ⟨a, ha, hconv⟩ := hmed.exists_seq_tendsto_ae
  refine ⟨g ∘ a, s, hs, hsU, hfs, fun n ↦ ⟨(ρ (a n)).contDiff_normed_convolution
    hf.continuous.locallyIntegrable, hf.normed_convolution _, hgs (a n),
    (ρ (a n)).normed_convolution_mem_of_convex hC hCc hf.continuous.locallyIntegrable
      (.of_forall hfC)⟩, ?_, ?_⟩
  · have hu := ContDiffBump.tendstoUniformly_normed_convolution (μ := μ) hρ hf.uniformContinuous
    rw [Metric.tendstoUniformly_iff] at hu ⊢
    exact fun ε hε ↦ (ha.tendsto_atTop.eventually (hu ε hε))
  · have hconv' := (ae_restrict_iff' hs.measurableSet).mp hconv
    filter_upwards [hconv'] with x hx
    by_cases hxs : x ∈ s
    · exact hx hxs
    have hzero (n : ℕ) : fderiv ℝ (g (a n)) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h ↦ hxs (hgs (a n) h))
    have hfzero : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ (fun h ↦ hxs (hfs h))
    simpa only [Function.comp_apply, hzero, hfzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : E →L[ℝ] F)) atTop (𝓝 0))
