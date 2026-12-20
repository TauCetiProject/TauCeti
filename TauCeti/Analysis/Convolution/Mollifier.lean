/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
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
of Mathlib are not radial in general. This file mollifies a measure on an open set `Ω` by an
arbitrary family of kernels `ρ i : G → ℝ` that are nonnegative, of integral `1` and supported in
sets shrinking to `0`, the hypotheses of Mathlib's `MeasureTheory.convolution_tendsto_right`.

A measure `ν` on `Ω`, finite on compact sets, is mollified to the functions
`x ↦ ∫ ρ i (x - t) dν(t)`, and these converge to `ν` against every continuous `g` with compact
support in `Ω` (`TauCeti.tendsto_integral_integral_sub_smul`): the mollified measures converge
vaguely. By Fubini, pairing the mollification with `g` is pairing `ν` with the mollification of
`g` by the reflected kernel `y ↦ ρ i (-y)`
(`TauCeti.integral_integral_sub_smul_eq_integral_convolution`), which tends to `g` uniformly.
This is the convergence `μ_{ρ ⋆ u} → μ_u` of the Riesz measures of the mollifications of a
subharmonic function `u`. The smoothing of functions locally integrable on an open set by such
kernels is `HasCompactSupport.contDiffAt_convolution_left_of_locallyIntegrableOn`.
-/

public section

open ContinuousLinearMap Filter Metric MeasureTheory Set
open scoped Convolution Pointwise Topology

namespace TauCeti

section Measure

variable {G F : Type*} [NormedAddCommGroup G] [ProperSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {g : G → F}

omit [ProperSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The support of the reflected kernel `y ↦ ρ (-y)` is the reflection of the support of `ρ`. -/
private theorem support_comp_neg (ρ : G → ℝ) :
    Function.support (fun y ↦ ρ (-y)) = -Function.support ρ := by
  ext y
  simp only [Function.mem_support, Set.mem_neg]

omit [ProperSpace G] [BorelSpace G] [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [CompleteSpace F] in
/-- If `ρ` is supported in `ball 0 δ`, the mollification of `g` by the reflected kernel
`y ↦ ρ (-y)` vanishes off the closed `δ`-neighbourhood of the support of `g`. -/
private theorem convolution_neg_eq_zero_of_notMem_cthickening {ρ : G → ℝ} {δ : ℝ}
    (hρs : Function.support ρ ⊆ ball 0 δ) {t : G} (ht : t ∉ cthickening δ (tsupport g)) :
    ((fun y ↦ ρ (-y)) ⋆[lsmul ℝ ℝ, μ] g) t = 0 := by
  -- The reflected kernel is supported in `-ball 0 δ = ball 0 δ` as well.
  have hρ's : Function.support (fun y ↦ ρ (-y)) ⊆ ball 0 δ := by
    rw [support_comp_neg]
    intro y hy
    simpa only [mem_ball_zero_iff, norm_neg] using hρs (Set.mem_neg.1 hy)
  exact Function.notMem_support.1 fun h ↦
    ht (support_convolution_subset_cthickening (lsmul ℝ ℝ) hρ's h)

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
    have h := hρs (Function.mem_support.2 ht)
    rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at h
    exact mem_cthickening_of_dist_le _ x δ _ hx h.le
  -- The mollification of `g` by the reflected kernel, written as an integral against `ρ (· - t)`.
  have hconv (t : G) : ((fun y ↦ ρ (-y)) ⋆[lsmul ℝ ℝ, μ] g) t = ∫ x, ρ (x - t) • g x ∂μ := by
    simp only [convolution_lsmul_swap, neg_sub]
  -- A kernel supported in a ball has compact support, so it is bounded.
  have hρk : HasCompactSupport ρ :=
    .of_support_subset_isCompact (isCompact_closedBall 0 δ) (hρs.trans ball_subset_closedBall)
  obtain ⟨M, hM⟩ := hρ.norm.bddAbove_range_of_hasCompactSupport hρk.norm
  have hM' (y : G) : ‖ρ y‖ ≤ M := hM ⟨y, rfl⟩
  have hint : Integrable (Function.uncurry fun x (t : Ω) ↦ ρ (x - t) • g x)
      (μ.prod (ν.restrict s)) :=
    ((hg.integrable_of_hasCompactSupport hgc).comp_fst _).bdd_smul M
      (hρ.comp (continuous_fst.sub
        (continuous_subtypeVal.comp continuous_snd))).aestronglyMeasurable
      (.of_forall fun q ↦ hM' _)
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
    _ = ∫ t in s, ((fun y ↦ ρ (-y)) ⋆[lsmul ℝ ℝ, μ] g) t ∂ν := by simp only [hconv]
    _ = ∫ t, ((fun y ↦ ρ (-y)) ⋆[lsmul ℝ ℝ, μ] g) t ∂ν :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
          convolution_neg_eq_zero_of_notMem_cthickening hρs ht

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
  set ρ' : ι → G → ℝ := fun i y ↦ ρ i (-y) with hρ'
  have hρ's : Tendsto (fun i ↦ Function.support (ρ' i)) l (𝓝 0).smallSets :=
    ((tendsto_image_smallSets.2 (continuous_neg.tendsto' (0 : G) 0 neg_zero)).comp hρs).congr
      fun i ↦ by rw [hρ', Function.comp_apply, Set.image_neg_eq_neg, support_comp_neg]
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
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) fun t ht ↦
    convolution_neg_eq_zero_of_notMem_cthickening hsupp ht

end Measure

end TauCeti
