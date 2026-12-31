/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Exponential
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapSpace.Basic

/-!
# The Banach manifold of Sobolev maps and the exponential charts

Let `M` be a closed manifold, `N` a manifold without boundary and `p` above the dimension of `M`.
For a smooth map `u : M → N`, the manifold `TauCeti.SobolevMapSpace` of the bundle `V = u^* TN` is
modelled on the space `W^{1,p}(u^* TN)` of Sobolev vector fields along `u`. For a Riemannian metric
on `N`, the exponential chart `ξ ↦ (x ↦ exp_{u x} (ξ x))` belongs to its atlas.

This file shows that these manifolds together describe all the `W^{1,p}` maps from `M` to `N`. Every
`W^{1,p}` map is an element of the manifold of `u^* TN` for a smooth map `u` homotopic to it, and in
fact lies in the image of the exponential chart at `u`. Two of the manifolds with a common element
have the same elements and the same structure of Banach manifold. An element of a manifold can be
replaced by any homotopic `W^{1,p}` map. So the set of all `W^{1,p}` maps from `M` to `N` is the
disjoint union of the manifolds for the bundles `u^* TN`, each of which is a union of homotopy
classes.

## Main results

* `TauCeti.SobolevMapSpace.exists_mem_atlas_symm_eq_expChart`: the exponential chart at `u` is the
  inverse of a chart of the manifold for `u^* TN`.
* `TauCeti.SobolevSection.exists_contMDiff_homotopic_mem_expChart_target`: the exponential charts at
  smooth maps cover all the `W^{1,p}` maps.
* `TauCeti.SobolevMapSpace.exists_contMDiff_homotopic_forall_exists_coe_eq`: the manifolds for the
  bundles `u^* TN` cover all the `W^{1,p}` maps.
* `TauCeti.SobolevMapSpace.exists_coe_eq_of_contMDiff`: a smooth map `u` is an element of the
  manifold for `u^* TN`.
* `TauCeti.SobolevMapSpace.exists_diffeomorph_forall_coe_eq`: two of the manifolds with a common
  element are the same.
* `ContinuousMap.Homotopic.exists_coe_eq_iff`: homotopic `W^{1,p}` maps are elements of the same
  manifolds.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

open SobolevSection

/-! ### The exponential charts -/

section Exponential

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)]

/-- **The exponential charts belong to the atlas.** For a smooth map `u : M → N`, the exponential
chart `ξ ↦ (x ↦ exp_{u x} (ξ x))` is the inverse of a chart of the manifold of Sobolev maps defined
by the bundle `u^* TN`. -/
theorem SobolevMapSpace.exists_mem_atlas_symm_eq_expChart {u : C(M, N)}
    (hu : ContMDiff 𝓘(ℝ, E) J ∞ u)
    {A : FiniteBundleAtlas E M E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))}
    (h : HasContinuousRepresentatives A volume p 1) {U : Set N} {r : ℝ} (hU : IsOpen U)
    (hr : ∀ q ∈ U, Manifold.IsNormalDomain J N q (Metric.ball 0 r)) :
    haveI : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) 𝓘(ℝ, E) :=
      Bundle.Pullback.contMDiffVectorBundle hu
    ∀ [Nonempty (SobolevMapSpace J N h)],
      ∃ e ∈ atlas (SobolevSection A volume p 1) (SobolevMapSpace J N h),
        (∀ f, f ∈ e.source ↔ ⇑f ∈ (expChart hu h hU hr).target) ∧
        e.target = (expChart hu h hU hr).source ∧
        ∀ ξ ∈ e.target, ⇑(e.symm ξ) = expChart hu h hU hr ξ := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  intro _
  have hproj : ∀ z ∈ (Manifold.riemannianExpGraphTube hu hU hr).source,
      (Manifold.riemannianExpGraphTube hu hU hr z).1 = z.proj := fun z _ ↦ by
    rw [Manifold.riemannianExpGraphTube_apply]
  obtain ⟨e, he, h₁⟩ := exists_mem_atlas_toPartialEquiv_eq (h := h) hproj
  have htarget : e.target = (chart h hproj).target := congrArg PartialEquiv.target h₁
  refine ⟨e, he, fun f ↦ ?_, ?_, fun ξ hξ ↦ ?_⟩
  · have hsource : e.source = (chart h hproj).source := congrArg PartialEquiv.source h₁
    rw [hsource, mem_chart_source, expChart_eq_mapChart, mapChart_target]
    exact (and_iff_right f.isSobolevMap).symm
  · rw [htarget, expChart_eq_mapChart, chart_target, mapChart_source]
  · rw [← OpenPartialHomeomorph.coe_toPartialEquiv_symm, h₁, expChart_eq_mapChart]
    exact coe_chart_symm hproj (htarget ▸ hξ)

/-- **The exponential charts cover.** Let `p` be above the dimension of the closed manifold `M`.
Every `W^{1,p}` map `f : M → N` is homotopic to a smooth map `u` such that `f` lies in the image of
an exponential chart at `u`. -/
theorem SobolevSection.exists_contMDiff_homotopic_mem_expChart_target [T2Space M] [CompactSpace M]
    (hp : (finrank ℝ E : ℝ≥0∞) < p) {f : C(M, N)} (hf : IsSobolevMap 𝓘(ℝ, E) J p f) :
    ∃ (u : C(M, N)) (hu : ContMDiff 𝓘(ℝ, E) J ∞ u) (U : Set N) (hU : IsOpen U) (r : ℝ)
      (hr : ∀ q ∈ U, Manifold.IsNormalDomain J N q (Metric.ball 0 r)),
      f.Homotopic u ∧ (∀ x, u x ∈ U) ∧
        ∀ A : FiniteBundleAtlas E M E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)),
          ⇑f ∈ (expChart (A := A) hu (.of_finrank_lt hp) hU hr).target := by
  obtain ⟨u, hu, U, hU, r, hr, hfu, huU, h⟩ :=
    exists_contMDiff_homotopic_mem_riemannianExpGraphTube_target 𝓘(ℝ, E) J f
  refine ⟨u, hu, U, hU, r, hr, hfu, huU, fun A ↦ ?_⟩
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  rw [expChart_eq_mapChart, mapChart_target]
  exact ⟨hf, h⟩

end Exponential

/-! ### All Sobolev maps -/

/-- **The manifolds for the bundles `u^* TN` cover.** Let `p` be above the dimension of the closed
manifold `M`. Every `W^{1,p}` map `f : M → N` is homotopic to a smooth map `u` such that `f` is an
element of the manifold of Sobolev maps defined by the bundle `u^* TN`. -/
theorem SobolevMapSpace.exists_contMDiff_homotopic_forall_exists_coe_eq [T2Space M] [CompactSpace M]
    [SigmaCompactSpace N] (hp : (finrank ℝ E : ℝ≥0∞) < p) {f : C(M, N)}
    (hf : IsSobolevMap 𝓘(ℝ, E) J p f) :
    ∃ (u : C(M, N)) (hu : ContMDiff 𝓘(ℝ, E) J ∞ u), f.Homotopic u ∧
      haveI : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))
        𝓘(ℝ, E) := Bundle.Pullback.contMDiffVectorBundle hu
      ∀ A : FiniteBundleAtlas E M E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)),
        ∃ g : SobolevMapSpace J N (HasContinuousRepresentatives.of_finrank_lt (A := A) hp),
          ⇑g = f := by
  obtain ⟨u, hu, hfu, h⟩ :=
    exists_contMDiff_homotopic_mem_fiberwiseChartMaps_pullback 𝓘(ℝ, E) J f
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  exact ⟨u, hu, hfu, fun A ↦ exists_coe_eq_iff.2 ⟨hf, h⟩⟩

/-- A smooth map `u : M → N` is an element of the manifold of Sobolev maps defined by the bundle
`u^* TN`. -/
theorem SobolevMapSpace.exists_coe_eq_of_contMDiff [SigmaCompactSpace N] {u : C(M, N)}
    (hu : ContMDiff 𝓘(ℝ, E) J ∞ u)
    {A : FiniteBundleAtlas E M E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))}
    (h : HasContinuousRepresentatives A volume p 1) :
    haveI : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) 𝓘(ℝ, E) :=
      Bundle.Pullback.contMDiffVectorBundle hu
    ∃ g : SobolevMapSpace J N h, ⇑g = u := by
  have := A.compactSpace
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  exact exists_coe_eq_iff.2 ⟨(hu.of_le (by simp)).isSobolevMap,
    mem_fiberwiseChartMaps_pullback_self hu⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {A : FiniteBundleAtlas E M F V}
  {h : HasContinuousRepresentatives A volume p 1}

/-- **Two of the manifolds of Sobolev maps with a common element are the same.** If the manifolds
defined by the bundles `V` and `W` have a common element, then the identity is a diffeomorphism
between them. -/
theorem SobolevMapSpace.exists_diffeomorph_forall_coe_eq
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)] {B : FiniteBundleAtlas E M G W}
    {h' : HasContinuousRepresentatives B volume p 1}
    {f : SobolevMapSpace J N h} {g : SobolevMapSpace J N h'} (hfg : ⇑f = g) :
    ∃ Θ : SobolevMapSpace J N h ≃ₘ^∞⟮𝓘(ℝ, SobolevSection A volume p 1),
      𝓘(ℝ, SobolevSection B volume p 1)⟯ SobolevMapSpace J N h', ∀ f, ⇑(Θ f) = f := by
  have := A.compactSpace
  have := A.t2Space
  have hg := g.coe_mem_fiberwiseChartMaps
  rw [← show ContinuousMap.ofClass f = ContinuousMap.ofClass g from
    ContinuousMap.ext (congrFun hfg)] at hg
  exact ⟨diffeomorphOfEq J N h h'
    (fiberwiseChartMaps_eq_of_mem f.coe_mem_fiberwiseChartMaps hg), coe_diffeomorphOfEq _⟩

/-- **Homotopic Sobolev maps are elements of the same manifolds.** -/
theorem _root_.ContinuousMap.Homotopic.exists_coe_eq_iff [SigmaCompactSpace N]
    {f g : C(M, N)} (hfg : f.Homotopic g) (hf : IsSobolevMap 𝓘(ℝ, E) J p f)
    (hg : IsSobolevMap 𝓘(ℝ, E) J p g) :
    (∃ a : SobolevMapSpace J N h, ⇑a = f) ↔ ∃ b : SobolevMapSpace J N h, ⇑b = g := by
  have := A.compactSpace
  have := A.t2Space
  rw [SobolevMapSpace.exists_coe_eq_iff, SobolevMapSpace.exists_coe_eq_iff,
    exists_prop_of_true hf, exists_prop_of_true hg]
  exact hfg.mem_fiberwiseChartMaps_iff

end TauCeti
