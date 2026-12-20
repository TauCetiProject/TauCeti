/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Sets.Opens

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Mollified measures converge vaguely

Let `ν` be a measure on an open set `Ω` of a finite-dimensional real normed space `G` with an
additive Haar measure `μ`, finite on compact sets. A kernel `ρ : G → ℝ` mollifies `ν` to the
function `x ↦ ∫ ρ (x - t) dν(t)`. By Fubini, pairing this function with a continuous `g` of compact
support is pairing `ν` with the function `t ↦ ∫ ρ (x - t) • g x dx`
(`TauCeti.integral_integral_sub_smul_swap`), once the support of `ρ` is small enough for the
thickening of the support of `g` to stay in `Ω`. Convolution with any nonnegative kernels `ρ i`
of integral `1` whose supports shrink to `0` converges uniformly on uniformly continuous functions
(`TauCeti.tendstoUniformly_convolution`). So for continuous such kernels these functions converge
to `g` uniformly, and the mollified measures converge to `ν` against every such `g` with support in
`Ω` (`TauCeti.tendsto_integral_integral_sub_smul`): they converge vaguely.

No symmetry of the kernels is needed, and they need not be normalized bumps. Arguments that
compare mollifications of a subharmonic function with its sphere means use radial kernels, and the
convergence of the Laplacians of such mollifications to the Riesz measure rests on this statement.
-/

public section

open MeasureTheory Metric Set Filter Topology Function ContinuousLinearMap
open scoped Convolution

namespace TauCeti

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {g : G → F}

omit [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
  [CompleteSpace F] in
/-- A kernel supported in `ball 0 δ` only sees, in `x ↦ ρ (x - t) • g x`, the points `t` of the
closed `δ`-thickening of the support of `g`. -/
private theorem sub_smul_eq_zero_of_notMem_cthickening {ρ : G → ℝ} {δ : ℝ}
    (hρs : support ρ ⊆ ball 0 δ) {t : G} (ht : t ∉ cthickening δ (tsupport g)) (x : G) :
    ρ (x - t) • g x = 0 := by
  by_cases hx : x ∈ tsupport g
  · by_cases hρ : ρ (x - t) = 0
    · simp [hρ]
    refine absurd (mem_cthickening_of_dist_le t x δ _ hx ?_) ht
    rw [dist_comm, dist_eq_norm, ← mem_closedBall_zero_iff]
    exact ball_subset_closedBall (hρs hρ)
  · simp [image_eq_zero_of_notMem_tsupport hx]

omit [NormedSpace ℝ G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- **Mollifiers approximate uniformly continuous functions uniformly.** If the kernels `ρ i` are
eventually nonnegative with integral `1` and their supports shrink to `0`, then `ρ i ⋆ g → g`
uniformly for every uniformly continuous `g`. The kernels need not be continuous, symmetric or
normalized bumps. -/
theorem tendstoUniformly_convolution [SecondCountableTopology G] [μ.IsAddLeftInvariant]
    [SFinite μ] {ι : Type*} {l : Filter ι} {ρ : ι → G → ℝ} (hρ0 : ∀ᶠ i in l, ∀ x, 0 ≤ ρ i x)
    (hρ1 : ∀ᶠ i in l, ∫ x, ρ i x ∂μ = 1) (hρs : Tendsto (fun i ↦ support (ρ i)) l (𝓝 0).smallSets)
    (hg : UniformContinuous g) :
    TendstoUniformly (fun i ↦ ρ i ⋆[lsmul ℝ ℝ, μ] g) g l := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, hgr⟩ := Metric.uniformContinuous_iff.1 hg (ε / 2) (half_pos hε)
  filter_upwards [hρ0, hρ1, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hr)]
    with i h0 h1 hsupp x
  rw [dist_comm]
  exact (dist_convolution_le (half_pos hε).le hsupp h0 h1 hg.continuous.aestronglyMeasurable
    fun y hy ↦ (hgr (mem_ball.1 hy)).le).trans_lt (half_lt_self hε)

/-- **Mollifying a measure is dual to mollifying a test function.** Let `ν` be a measure on an
open set `Ω`, finite on compact sets, `g` a continuous function with compact support whose closed
`δ`-thickening lies in `Ω`, and `ρ` a continuous kernel supported in `ball 0 δ`. Then pairing the
mollification `x ↦ ∫ ρ (x - t) dν(t)` of `ν` with `g` is pairing `ν` with
`t ↦ ∫ ρ (x - t) • g x dx`. -/
theorem integral_integral_sub_smul_swap
    {Ω : TopologicalSpace.Opens G} {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν]
    (hg : Continuous g) (hgc : HasCompactSupport g) {ρ : G → ℝ} (hρ : Continuous ρ) {δ : ℝ}
    (hρs : support ρ ⊆ ball 0 δ) (hΩ : cthickening δ (tsupport g) ⊆ Ω) :
    ∫ x, (∫ t, ρ (x - t) ∂ν) • g x ∂μ = ∫ t, ∫ x, ρ (x - t) • g x ∂μ ∂ν := by
  -- Only the `t` in the closed `δ`-neighbourhood `s` of the support of `g` contribute.
  set s : Set Ω := (↑) ⁻¹' cthickening δ (tsupport g)
  have hs : IsCompact s :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hΩ)).2
      hgc.isCompact.cthickening
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
  have hzero (t : Ω) (ht : t ∉ s) (x : G) : ρ (x - t) • g x = 0 :=
    sub_smul_eq_zero_of_notMem_cthickening hρs ht x
  have hρc : HasCompactSupport ρ :=
    HasCompactSupport.intro (isCompact_closedBall 0 δ) fun x hx ↦
      notMem_support.1 fun h ↦ hx (ball_subset_closedBall (hρs h))
  obtain ⟨M, hM⟩ := hρ.bounded_above_of_compact_support hρc
  have hint : Integrable (uncurry fun x (t : Ω) ↦ ρ (x - t) • g x) (μ.prod (ν.restrict s)) := by
    refine Integrable.mono' (((hg.integrable_of_hasCompactSupport hgc).norm.const_mul M).comp_fst
      _) ((hρ.comp (continuous_fst.sub (continuous_subtypeVal.comp continuous_snd))).smul
        (hg.comp continuous_fst)).aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [uncurry_apply_pair, norm_smul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  calc ∫ x, (∫ t, ρ (x - t) ∂ν) • g x ∂μ
      = ∫ x, ∫ t in s, ρ (x - t) • g x ∂ν ∂μ := by
        congr 1 with x
        rw [integral_smul_const]
        by_cases hx : g x = 0
        · simp [hx]
        refine congrArg (· • g x)
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
        by_contra h
        exact hx ((smul_eq_zero.1 (hzero t ht x)).resolve_left h)
    _ = ∫ t in s, ∫ x, ρ (x - t) • g x ∂μ ∂ν := integral_integral_swap hint
    _ = ∫ t, ∫ x, ρ (x - t) • g x ∂μ ∂ν :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by simp [hzero t ht]

/-- **Mollified measures converge vaguely.** Let `ν` be a measure on an open set `Ω`, finite on
compact sets, and let `ρ i` be continuous nonnegative kernels of integral `1` whose supports shrink
to `0`. The mollifications `x ↦ ∫ ρ i (x - t) dν(t)` of `ν` converge to `ν` against every
continuous `g` with compact support in `Ω`: `∫ (∫ ρ i (x - t) dν(t)) • g x dx → ∫ g dν`. -/
theorem tendsto_integral_integral_sub_smul {Ω : TopologicalSpace.Opens G}
    {ν : Measure Ω} [IsFiniteMeasureOnCompacts ν] (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgΩ : tsupport g ⊆ Ω) {ι : Type*} {l : Filter ι} {ρ : ι → G → ℝ}
    (hρc : ∀ᶠ i in l, Continuous (ρ i)) (hρ0 : ∀ᶠ i in l, ∀ x, 0 ≤ ρ i x)
    (hρ1 : ∀ᶠ i in l, ∫ x, ρ i x ∂μ = 1)
    (hρs : Tendsto (fun i ↦ support (ρ i)) l (𝓝 0).smallSets) :
    Tendsto (fun i ↦ ∫ x, (∫ t, ρ i (x - t) ∂ν) • g x ∂μ) l (𝓝 (∫ t, g t ∂ν)) := by
  -- A compact neighbourhood `K` of the support of `g` in `Ω`, and its preimage `s` in `Ω`.
  obtain ⟨δ, hδ, hδΩ⟩ := hgc.isCompact.exists_cthickening_subset_open Ω.isOpen hgΩ
  set s : Set Ω := (↑) ⁻¹' cthickening δ (tsupport g)
  have hs : IsCompact s :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hδΩ)).2
      hgc.isCompact.cthickening
  have hgs (t : Ω) (ht : t ∉ s) : g t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (self_subset_cthickening _ h)
  -- The function `t ↦ ∫ ρ i (x - t) • g x dx` is the convolution of `g` with the reflected kernel.
  have hconv (i : ι) (t : G) :
      ∫ x, ρ i (x - t) • g x ∂μ = ((fun z ↦ ρ i (-z)) ⋆[lsmul ℝ ℝ, μ] g) t := by
    simp [convolution_eq_swap]
  -- These convolutions converge to `g` uniformly, since `g` is uniformly continuous.
  have hunif : TendstoUniformly (fun i ↦ (fun z ↦ ρ i (-z)) ⋆[lsmul ℝ ℝ, μ] g) g l := by
    refine tendstoUniformly_convolution (hρ0.mono fun i h z ↦ h _)
      (hρ1.mono fun i h ↦ by rwa [integral_neg_eq_self (fun z ↦ ρ i z) μ])
      (tendsto_smallSets_iff.2 fun t ht ↦ ?_) (hgc.uniformContinuous_of_continuous hg)
    filter_upwards [tendsto_smallSets_iff.1 hρs _ (neg_mem_nhds_zero G ht)] with i hi z hz
    simpa using hi hz
  have hlim := ((hunif.comp Subtype.val).tendstoUniformlyOn (s := s))
    |>.tendsto_setIntegral_of_continuousOn (μ := ν) hs hs.isClosed.measurableSet ?_
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hgs]
    refine hlim.congr' ?_
    filter_upwards [hρc, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hδ)] with i hi hsupp
    rw [integral_integral_sub_smul_swap hg hgc hi hsupp hδΩ]
    simp only [hconv, comp_apply]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    rw [← hconv]
    simp [sub_smul_eq_zero_of_notMem_cthickening hsupp ht]
  · filter_upwards [hρc, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hδ)] with i hi hsupp
    refine ((HasCompactSupport.continuous_convolution_left (lsmul ℝ ℝ) ?_ (hi.comp continuous_neg)
      hg.locallyIntegrable).comp continuous_subtypeVal).continuousOn
    refine HasCompactSupport.intro (isCompact_closedBall 0 δ) fun x hx ↦
      notMem_support.1 fun h ↦ hx (ball_subset_closedBall ?_)
    simpa using hsupp h

end TauCeti
