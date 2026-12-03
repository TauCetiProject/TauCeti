/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Constancy from a vanishing manifold differential

A differentiable map with zero differential on an open subset of a real manifold is locally
constant there. Both manifolds may have boundary or corners, and neither needs to be finite
dimensional. On a preconnected source, or on a preconnected open set, the map is constant.
Conversely, a locally constant map is smooth (`IsLocallyConstant.contMDiff`), and a locally
constant vector-valued function has zero differential (`IsLocallyConstant.mvfderiv_eq_zero`).

These results turn infinitesimal independence of a parameter into independence of that
parameter itself, for example when separating the factors of a product isometry.
The argument applies Mathlib's `Convex.is_const_of_fderivWithin_eq_zero` in source and target
charts, on a ball intersected with the convex range of the source model.
-/

public section

open Set Filter Topology
open scoped Manifold

namespace MDifferentiableOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold I 1 M] [IsManifold J 1 N]
  {f : M → N} {s : Set M}

/-- A differentiable map with zero differential on an open set agrees locally with its
value at each point of that set. Both manifolds may have boundary or corners. -/
theorem eventuallyEq_const_of_mfderiv_eq_zero (hf : MDifferentiableOn I J f s)
    (hs : IsOpen s) (hzero : ∀ y ∈ s, mfderiv I J f y = 0) {x : M} (hx : x ∈ s) :
    f =ᶠ[𝓝 x] fun _ => f x := by
  -- Work in one source chart, and shrink to where the image stays in one target chart.
  let c := extChartAt I x
  let d := extChartAt J (f x)
  let U := c.target ∩ c.symm ⁻¹' (s ∩ f ⁻¹' d.source)
  let g : E → F := d ∘ f ∘ c.symm
  have hdopen : IsOpen d.source := isOpen_extChartAt_source (f x)
  have hVopen : IsOpen (s ∩ f ⁻¹' d.source) :=
    hf.continuousOn.isOpen_inter_preimage hs hdopen
  have hcx : c x ∈ U := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    simp only [mem_preimage, c, extChartAt_to_inv]
    exact ⟨hx, mem_extChartAt_source (f x)⟩
  have hU : U ∈ 𝓝[range I] c x :=
    inter_mem (extChartAt_target_mem_nhdsWithin x)
      ((continuousAt_extChartAt_symm x).continuousWithinAt.preimage_mem_nhdsWithin
        (hVopen.mem_nhds hcx.2))
  have hdiff : ∀ u ∈ U,
      DifferentiableWithinAt ℝ g (range I) u ∧ fderivWithin ℝ g (range I) u = 0 :=
    fun u hu =>
      MDifferentiableAt.differentiableWithinAt_and_fderivWithin_extChartAt_comp_eq_zero hu.1
      ((hf _ hu.2.1).mdifferentiableAt (hs.mem_nhds hu.2.1)) (hzero _ hu.2.1) hu.2.2
  -- The mean value theorem on a convex neighbourhood in the model range makes the coordinate
  -- expression constant there; chart injectivity recovers `f`.
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
  have hconv : Convex ℝ (range I ∩ Metric.ball (c x) r) :=
    I.convex_range.inter (convex_ball _ _)
  have hsub : range I ∩ Metric.ball (c x) r ⊆ U := fun u hu => hball ⟨hu.2, hu.1⟩
  have hcxr : c x ∈ range I ∩ Metric.ball (c x) r :=
    ⟨extChartAt_target_subset_range x (mem_extChartAt_target x), Metric.mem_ball_self hr⟩
  have hconst : ∀ u ∈ range I ∩ Metric.ball (c x) r, g u = g (c x) := fun u hu =>
    hconv.is_const_of_fderivWithin_eq_zero
      (fun v hv => (hdiff v (hsub hv)).1.mono inter_subset_left)
      (fun v hv => by
        rw [fderivWithin_inter (Metric.isOpen_ball.mem_nhds hv.2)]
        exact (hdiff v (hsub hv)).2) hu hcxr
  have hnear : ∀ᶠ y in 𝓝 x, c y ∈ Metric.ball (c x) r :=
    (continuousAt_extChartAt (I := I) x).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  filter_upwards [hnear, (isOpen_extChartAt_source (I := I) x).mem_nhds
    (mem_extChartAt_source x)] with y hy hys
  have hyr : c y ∈ range I ∩ Metric.ball (c x) r :=
    ⟨extChartAt_target_subset_range x (c.map_source hys), hy⟩
  have hfy : f y ∈ d.source := by
    simpa only [mem_preimage, c.left_inv hys] using (hsub hyr).2.2
  apply d.injOn hfy (mem_extChartAt_source (f x))
  simpa only [g, Function.comp_apply, c.left_inv hys, c.left_inv (mem_extChartAt_source x)]
    using hconst _ hyr

/-- A differentiable map with zero differential on a preconnected open set takes the same value at
any two points of that set. Both manifolds may have boundary or corners. -/
theorem apply_eq_of_mfderiv_eq_zero (hf : MDifferentiableOn I J f s) (hs : IsOpen s)
    (hs' : IsPreconnected s) (hzero : ∀ y ∈ s, mfderiv I J f y = 0) {x y : M} (hx : x ∈ s)
    (hy : y ∈ s) : f x = f y := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs'
  -- The restriction of `f` to `s` is locally constant, hence constant on the preconnected `s`.
  have hloc : IsLocallyConstant (s.domRestrict f) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun z ↦
      (continuous_subtypeVal.tendsto z).eventually
        (hf.eventuallyEq_const_of_mfderiv_eq_zero hs hzero z.property)
  exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- A compactly supported differentiable function with zero differential on a preconnected open
set whose closure is not compact vanishes on that set: it is constant there, and the set is not
contained in its support. -/
theorem eqOn_zero_of_hasCompactSupport {f : M → F}
    (hf : MDifferentiableOn I 𝓘(ℝ, F) f s) (hs : IsOpen s) (hs' : IsPreconnected s)
    (hzero : ∀ y ∈ s, mfderiv I 𝓘(ℝ, F) f y = 0) (hc : HasCompactSupport f)
    (hcl : ¬IsCompact (closure s)) : EqOn f 0 s := by
  obtain ⟨u, hus, hu⟩ : ∃ u ∈ s, u ∉ tsupport f := by
    by_contra! h
    exact hcl (hc.of_isClosed_subset isClosed_closure (closure_minimal h (isClosed_tsupport f)))
  intro x hx
  rw [hf.apply_eq_of_mfderiv_eq_zero hs hs' hzero hx hus, image_eq_zero_of_notMem_tsupport hu,
    Pi.zero_apply]

end MDifferentiableOn

namespace MDifferentiable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold I 1 M] [IsManifold J 1 N] {f : M → N}

/-- A differentiable map from a real manifold with zero differential is locally constant.
The source may have boundary or corners. -/
theorem isLocallyConstant_of_mfderiv_eq_zero (hf : MDifferentiable I J f)
    (hzero : ∀ x, mfderiv I J f x = 0) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq f).mpr fun x =>
    hf.mdifferentiableOn.eventuallyEq_const_of_mfderiv_eq_zero isOpen_univ
      (fun y _ => hzero y) (mem_univ x)

/-- A differentiable map with zero differential on a preconnected real manifold takes the
same value at every two points. -/
theorem apply_eq_of_mfderiv_eq_zero [PreconnectedSpace M] (hf : MDifferentiable I J f)
    (hzero : ∀ x, mfderiv I J f x = 0) (x y : M) : f x = f y :=
  (hf.isLocallyConstant_of_mfderiv_eq_zero hzero).apply_eq_of_preconnectedSpace x y

end MDifferentiable

namespace IsLocallyConstant

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] {f : M → N}

/-- Conversely, a locally constant map between manifolds is `C^n` for every `n`: near each point it
agrees with a constant map. -/
theorem contMDiff (hf : IsLocallyConstant f) {n : WithTop ℕ∞} : ContMDiff I J n f := fun x ↦
  contMDiffAt_const.congr_of_eventuallyEq ((IsLocallyConstant.iff_eventually_eq f).mp hf x)

/-- A locally constant vector-valued function on a manifold has zero differential: near each point
it agrees with a constant function. -/
theorem mvfderiv_eq_zero {g : M → F} (hg : IsLocallyConstant g) (x : M) : mvfderiv I g x = 0 := by
  rw [mvfderiv, Filter.EventuallyEq.mfderiv_eq ((IsLocallyConstant.iff_eventually_eq g).mp hg x),
    mfderiv_const]
  exact ContinuousLinearMap.comp_zero _

end IsLocallyConstant

namespace Convex

/-- Extends constancy of a continuous curve in a charted space over a `T2` model from
`interior s` to `s` when `s` is convex with nonempty interior, using chart injectivity rather
than `T2Space M`. -/
theorem eq_of_forall_mem_interior_eq {H M : Type*} [TopologicalSpace H] [T2Space H]
    [TopologicalSpace M] [ChartedSpace H M] {γ : ℝ → M} {s : Set ℝ} (hconv_s : Convex ℝ s)
    (hcont : ContinuousOn γ s) {t : ℝ} (ht : t ∈ interior s)
    (hconst_int : ∀ r ∈ interior s, γ r = γ t) {z : ℝ} (hz : z ∈ s) :
    γ z = γ t := by
  have hclos : s ⊆ closure (interior s) := by
    rw [hconv_s.closure_interior_eq_closure_of_nonempty_interior ⟨t, ht⟩]
    exact subset_closure
  let e := chartAt H (γ z)
  have he_open : IsOpen e.source := e.open_source
  have hz_nebot : (𝓝[interior s] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclos hz)
  have hsub_nhds : 𝓝[interior s] z ≤ 𝓝[s] z := nhdsWithin_mono z interior_subset
  have hcont_z : ContinuousWithinAt γ s z := hcont z hz
  have hpre_e : γ ⁻¹' e.source ∈ 𝓝[interior s] z :=
    hsub_nhds (hcont_z.preimage_mem_nhdsWithin (he_open.mem_nhds (mem_chart_source H _)))
  have hev_eq : ∀ᶠ r in 𝓝[interior s] z, γ r = γ t := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hconst_int r hr
  obtain ⟨w, hw_e, hw_eq⟩ := (Filter.Eventually.and hpre_e hev_eq).exists
  have hγt_e : γ t ∈ e.source := hw_eq ▸ hw_e
  have htend : Tendsto (e ∘ γ) (𝓝[interior s] z) (𝓝 (e (γ z))) :=
    ((e.continuousAt (mem_chart_source H (γ z))).tendsto.comp hcont_z).mono_left hsub_nhds
  have htend_const : Tendsto (fun _ : ℝ ↦ e (γ t)) (𝓝[interior s] z) (𝓝 (e (γ z))) :=
    htend.congr' (hev_eq.mono fun r hr ↦ by simp [hr])
  exact (e.injOn hγt_e (mem_chart_source H (γ z))
    (tendsto_nhds_unique tendsto_const_nhds htend_const)).symm

end Convex
