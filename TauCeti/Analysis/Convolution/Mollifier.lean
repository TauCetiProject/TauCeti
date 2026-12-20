/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.Thickening

import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Mollifying on an open set by general kernels

A mollifier is often taken to be a normalized bump function, but some arguments need kernels of a
particular shape: averaging over spheres, as in the comparison of a mollification of a subharmonic
function with the function itself, needs a radial kernel, and the bump functions `ContDiffBump`
of Mathlib are not radial in general. This file proves the facts used to mollify a function or a
measure on an open set `Ω` for an arbitrary family of kernels `ρ i : G → ℝ` that are nonnegative, of
integral `1` and supported in sets shrinking to `0`, the hypotheses of Mathlib's
`MeasureTheory.convolution_tendsto_right`.

* A smooth compactly supported kernel smooths a function that is only locally integrable on an
  open set `U`, at every point `x` with `x - tsupport ρ ⊆ U`
  (`HasCompactSupport.contDiffAt_convolution_lsmul_of_locallyIntegrableOn`).
* If `ρ` is supported in `ball 0 δ`, the points `x - t` with `x ∈ s` and `t` in the support of
  `ρ` lie in the closed `δ`-neighbourhood of `s` (`TauCeti.sub_mem_cthickening_of_mem_tsupport`),
  so mollifying at points of `s` only reads a function there.
* A measure `ν` on `Ω`, finite on compact sets, is mollified to the functions
  `x ↦ ∫ ρ i (x - t) dν(t)`, and these converge to `ν` against every continuous `g` with compact
  support in `Ω` (`TauCeti.tendsto_integral_integral_sub_smul`): the mollified measures converge
  vaguely. By Fubini, pairing the mollification with `g` is pairing `ν` with the mollification
  of `g` by the reflected kernel `y ↦ ρ i (-y)`
  (`TauCeti.integral_integral_sub_smul_eq_integral_convolution`), which tends to `g` uniformly.

The last fact is the convergence `μ_{ρ ⋆ u} → μ_u` of the Riesz measures of the mollifications
of a subharmonic function `u`.
-/

public section

open ContinuousLinearMap Filter Metric MeasureTheory Set
open scoped Convolution Topology ContDiff

section ContDiffAt

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [ProperSpace G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : G → F}

/-- **Mollifying a function locally integrable on an open set.** Let `ρ` be `C^n` with compact
support and `g` locally integrable on the open set `U`. Then the mollification `ρ ⋆ g` is `C^n`
at every point `x` such that `x - t ∈ U` for every `t` in the support of `ρ`: near `x` it only
reads `g` on a compact subset of `U`. -/
theorem HasCompactSupport.contDiffAt_convolution_lsmul_of_locallyIntegrableOn
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {ρ : G → ℝ} (hρc : HasCompactSupport ρ) {n : ℕ∞}
    (hρ : ContDiff ℝ n ρ) {U : Set G} (hU : IsOpen U) (hg : LocallyIntegrableOn g U μ) {x : G}
    (hx : ∀ t ∈ tsupport ρ, x - t ∈ U) :
    ContDiffAt ℝ n (ρ ⋆[lsmul ℝ ℝ, μ] g) x := by
  -- The reflected translate `x - tsupport ρ` has a compact neighbourhood `K` in `U`.
  have hK₀ : IsCompact ((x - ·) '' tsupport ρ) :=
    hρc.isCompact.image (continuous_const.sub continuous_id)
  obtain ⟨δ, hδ, hδU⟩ := hK₀.exists_cthickening_subset_open hU (image_subset_iff.2 hx)
  set K := cthickening δ ((x - ·) '' tsupport ρ)
  have hw : LocallyIntegrable (K.indicator g) μ :=
    ((integrable_indicator_iff hK₀.cthickening.measurableSet).2
      (hg.integrableOn_compact_subset hδU hK₀.cthickening)).locallyIntegrable
  -- Cutting `g` off outside `K` changes `ρ ⋆ g` nowhere near `x`.
  refine (hρc.contDiff_convolution_left (lsmul ℝ ℝ) hρ hw).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x hδ] with z hz
  exact (convolution_indicator_eq_of_forall_sub_mem _ fun t ht ↦
    mem_cthickening_of_dist_le (z - t) (x - t) δ ((x - ·) '' tsupport ρ)
      ⟨t, subset_tsupport _ ht, rfl⟩ (by rw [dist_sub_right]; exact (mem_ball.1 hz).le)).symm

end ContDiffAt

namespace TauCeti

/-- If `ρ` is supported in `ball 0 δ`, then `x - t` lies in the closed `δ`-neighbourhood of `s`
for every `x ∈ s` and every `t` in the closed support of `ρ`. -/
theorem sub_mem_cthickening_of_mem_tsupport {G M : Type*} [NormedAddCommGroup G] [Zero M]
    {ρ : G → M} {δ : ℝ} (hρ : Function.support ρ ⊆ ball 0 δ) {s : Set G} {x t : G} (hx : x ∈ s)
    (ht : t ∈ tsupport ρ) : x - t ∈ cthickening δ s := by
  refine mem_cthickening_of_dist_le _ x _ _ hx ?_
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, ← mem_closedBall_zero_iff]
  exact closure_ball_subset_closedBall (closure_mono hρ ht)

section Measure

variable {G F : Type*} [NormedAddCommGroup G] [ProperSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {g : G → F}

/-- **Mollifying a measure is dual to mollifying a test function.** Let `ν` be a measure on an open
set `Ω`, finite on compact sets, and `g` a continuous function with compact support. If the
continuous kernel `ρ` is supported in `ball 0 δ` and the closed `δ`-neighbourhood of the support of
`g` lies in `Ω`, then pairing the mollification `x ↦ ∫ ρ (x - t) dν(t)` of `ν` with `g` is pairing
`ν` with the mollification `ρ' ⋆ g` of `g` by the reflected kernel `ρ' = fun y ↦ ρ (-y)`:
`∫ (∫ ρ (x - t) dν(t)) • g x dx = ∫ (ρ' ⋆ g) dν`. -/
theorem integral_integral_sub_smul_eq_integral_convolution {Ω : TopologicalSpace.Opens G}
    {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ] (hg : Continuous g)
    (hgc : HasCompactSupport g) {ρ : G → ℝ} (hρ : Continuous ρ) {δ : ℝ}
    (hρs : Function.support ρ ⊆ ball 0 δ) (hδΩ : cthickening δ (tsupport g) ⊆ Ω) :
    ∫ x, (∫ t, ρ (x - t) ∂ν) • g x ∂μ =
      ∫ t, ((fun y ↦ ρ (-y)) ⋆[lsmul ℝ ℝ, μ] g) t ∂ν := by
  -- Only the `t` in the closed `δ`-neighbourhood `s` of the support of `g` contribute.
  set s : Set Ω := (↑) ⁻¹' cthickening δ (tsupport g)
  have hs : IsCompact s :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hδΩ)).2
      hgc.isCompact.cthickening
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
  -- Where `ρ (x - t) ≠ 0` and `x ∈ tsupport g`, the point `t` lies in `s`.
  have hmem {x : G} {t : Ω} (hx : x ∈ tsupport g) (ht : ρ (x - t) ≠ 0) : t ∈ s := by
    have h := hρs ht
    rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at h
    exact mem_cthickening_of_dist_le _ x δ _ hx h.le
  -- The mollification of `g` by the reflected kernel, written as an integral against `ρ (· - t)`.
  have hconv (t : G) : ((fun y ↦ ρ (-y)) ⋆[lsmul ℝ ℝ, μ] g) t = ∫ x, ρ (x - t) • g x ∂μ := by
    rw [convolution_def, ← integral_sub_left_eq_self _ μ t]
    simp
  have hzero (t : Ω) (ht : t ∉ s) : ∫ x, ρ (x - t) • g x ∂μ = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    by_cases hx : g x = 0
    · simp [hx]
    · by_contra h
      exact ht (hmem (subset_tsupport _ hx) (left_ne_zero_of_smul h))
  -- A kernel supported in a ball has compact support, so it is bounded.
  have hρk : HasCompactSupport ρ :=
    .of_support_subset_isCompact (isCompact_closedBall 0 δ) (hρs.trans ball_subset_closedBall)
  obtain ⟨M, hM⟩ := hρ.norm.bddAbove_range_of_hasCompactSupport hρk.norm
  have hM' (y : G) : ‖ρ y‖ ≤ M := hM ⟨y, rfl⟩
  have hint : Integrable (Function.uncurry fun x (t : Ω) ↦ ρ (x - t) • g x)
      (μ.prod (ν.restrict s)) := by
    refine Integrable.mono' (((hg.integrable_of_hasCompactSupport hgc).norm.const_mul M).comp_fst
      _) ((hρ.comp (continuous_fst.sub (continuous_subtypeVal.comp continuous_snd))).smul
        (hg.comp continuous_fst)).aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Function.uncurry_apply_pair, norm_smul]
    exact mul_le_mul_of_nonneg_right (hM' _) (norm_nonneg _)
  calc ∫ x, (∫ t, ρ (x - t) ∂ν) • g x ∂μ
      = ∫ x, ∫ t in s, ρ (x - t) • g x ∂ν ∂μ := by
        congr 1 with x
        rw [integral_smul_const]
        by_cases hx : g x = 0
        · simp [hx]
        refine congrArg (· • g x)
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
        by_contra h
        exact ht (hmem (subset_tsupport _ hx) h)
    _ = ∫ t in s, ∫ x, ρ (x - t) • g x ∂μ ∂ν := integral_integral_swap hint
    _ = ∫ t, ((fun y ↦ ρ (-y)) ⋆[lsmul ℝ ℝ, μ] g) t ∂ν := by
        simp only [hconv]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero

/-- **Mollified measures converge vaguely.** Let `ν` be a measure on an open set `Ω`, finite on
compact sets, and let `ρ i` be continuous nonnegative kernels of integral `1` whose supports shrink
to `0`. The mollifications `x ↦ ∫ ρ i (x - t) dν(t)` of `ν` converge to `ν` against every
continuous `g` with compact support in `Ω`: `∫ (∫ ρ i (x - t) dν(t)) • g x dx → ∫ g dν`. -/
theorem tendsto_integral_integral_sub_smul [IsFiniteMeasureOnCompacts μ]
    {Ω : TopologicalSpace.Opens G} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν] (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω) {ι : Type*} {l : Filter ι}
    {ρ : ι → G → ℝ} (hρc : ∀ᶠ i in l, Continuous (ρ i)) (hρ0 : ∀ᶠ i in l, ∀ x, 0 ≤ ρ i x)
    (hρ1 : ∀ᶠ i in l, ∫ x, ρ i x ∂μ = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets) :
    Tendsto (fun i ↦ ∫ x, (∫ t, ρ i (x - t) ∂ν) • g x ∂μ) l (𝓝 (∫ t, g t ∂ν)) := by
  -- A compact neighbourhood `K` of the support of `g` in `Ω`, and its preimage `s` in `Ω`.
  obtain ⟨δ, hδ, hδΩ⟩ := hgc.isCompact.exists_cthickening_subset_open Ω.isOpen hgΩ
  set s : Set Ω := (↑) ⁻¹' cthickening δ (tsupport g)
  have hs : IsCompact s :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hδΩ)).2
      hgc.isCompact.cthickening
  have hgs (t : Ω) (ht : t ∉ s) : g t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (self_subset_cthickening _ h)
  -- The reflected kernels are nonnegative of integral `1`, with supports shrinking to `0`.
  set ρ' : ι → G → ℝ := fun i y ↦ ρ i (-y)
  have hρ's : Tendsto (fun i ↦ Function.support (ρ' i)) l (𝓝 0).smallSets := by
    have h := (tendsto_smallSets_iff.1 hρs)
    refine tendsto_smallSets_iff.2 fun t ht ↦ ?_
    have hneg : (-·) ⁻¹' t ∈ 𝓝 (0 : G) :=
      continuous_neg.continuousAt.preimage_mem_nhds (by simpa using ht)
    filter_upwards [h _ hneg] with i hi y hy
    simpa using hi hy
  -- The mollifications of `g` by the reflected kernels converge to `g` uniformly.
  have hunif : TendstoUniformly (fun i ↦ ρ' i ⋆[lsmul ℝ ℝ, μ] g) g l := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    obtain ⟨η, hη, hηg⟩ := Metric.uniformContinuous_iff.1
      (hgc.uniformContinuous_of_continuous hg) (ε / 2) (half_pos hε)
    filter_upwards [hρ0, hρ1, tendsto_smallSets_iff.1 hρ's _ (ball_mem_nhds 0 hη)] with i h0 h1 hi t
    rw [dist_comm]
    refine (dist_convolution_le (half_pos hε).le hi (fun y ↦ h0 _)
      (by rw [integral_neg_eq_self (fun y ↦ ρ i y) μ, h1]) hg.aestronglyMeasurable
      fun x hx ↦ (hηg (mem_ball.1 hx)).le).trans_lt (half_lt_self hε)
  have hlim := (hunif.comp Subtype.val).tendstoUniformlyOn.tendsto_setIntegral_of_continuousOn
    (s := s) (μ := ν) hs hs.isClosed.measurableSet (hρc.mono fun i hi ↦
      ((hgc.continuous_convolution_right (lsmul ℝ ℝ) (f := ρ' i)
        (hi.comp continuous_neg).locallyIntegrable hg).comp continuous_subtypeVal).continuousOn)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hgs]
  refine hlim.congr' ?_
  filter_upwards [hρc, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hδ)] with i hc hsupp
  rw [integral_integral_sub_smul_eq_integral_convolution hg hgc hc hsupp hδΩ]
  -- For supports in `ball 0 δ`, the mollification `ρ' i ⋆ g` vanishes off `s`.
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) fun t ht ↦ ?_
  rw [Function.comp_apply, convolution_def]
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  by_cases hy : g (t - y) = 0
  · simp [hy]
  by_cases hρy : ρ i (-y) = 0
  · simp [ρ', hρy]
  exfalso
  refine ht (mem_cthickening_of_dist_le _ (t - y) δ _ (subset_tsupport _ hy) ?_)
  have h := hsupp hρy
  rw [mem_ball_zero_iff, norm_neg] at h
  simpa [dist_eq_norm] using h.le

end Measure

end TauCeti
