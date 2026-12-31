/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.GraphTube
import TauCeti.Data.Bundle.PartialEquiv
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.SmoothApprox.Graph
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.FiberwiseDeriv
import TauCeti.Topology.CompactOpen

/-!
# Maps with a fibrewise chart modelled on a vector bundle

Let `V → M` be a smooth vector bundle over a compact manifold and let `N` be a manifold without
boundary. A *fibrewise chart* is a diffeomorphism `Φ (x, v) = (x, φ_x v)` from an open subset of the
total space of `V` onto an open subset of `M × N`. This file studies the set
`TauCeti.fiberwiseChartMaps` of the continuous maps `f : M → N` whose graph lies in the target of
some fibrewise chart. These are the maps near which a space of maps from `M` to `N` has a chart with
values in a space of sections of `V`.

The derivative of `Φ` along the fibres shows that a smooth map `u` lies in this set exactly when `V`
is isomorphic to `u^* TN`. The set is open and closed in the compact-open topology, hence contains
with each map all the maps homotopic to it, and two vector bundles give disjoint or equal sets.
Every continuous map `f` lies in the set of `u^* TN` for some smooth `u` homotopic to `f`. So the
sets of the bundles `u^* TN`, for `u` smooth, are a partition of `C(M, N)` into open and closed
subsets. On each of them, spaces of maps from `M` to `N` are modelled on sections of one vector
bundle.

## Main definitions

* `TauCeti.fiberwiseChartMaps`: the maps `M → N` with graph in the target of a fibrewise chart
  defined on `V`.

## Main results

* `TauCeti.exists_equiv_pullback_tangentSpace`: a fibrewise chart around the graph of a smooth map
  `u` gives an isomorphism of smooth vector bundles from `V` to `u^* TN`.
* `TauCeti.mem_fiberwiseChartMaps_pullback_self`,
  `TauCeti.exists_contMDiff_homotopic_mem_fiberwiseChartMaps_pullback`: a smooth map `u` lies in the
  set of `u^* TN`, and every continuous map lies in the set of `u^* TN` for some smooth `u`.
* `TauCeti.exists_contMDiff_homotopic_mem_riemannianExpGraphTube_target`: on a Riemannian target the
  fibrewise charts can be taken to be exponential maps.
* `TauCeti.mem_fiberwiseChartMaps_iff_exists_equiv`: a smooth map `u` lies in the set of `V`
  exactly when `V` is isomorphic to `u^* TN`.
* `TauCeti.fiberwiseChartMaps_eq_of_mem`: two bundles whose sets have a common element have the same
  set.
* `TauCeti.isClopen_fiberwiseChartMaps`, `ContinuousMap.Homotopic.mem_fiberwiseChartMaps_iff`: the
  set is open and closed, and invariant under homotopy.
-/

public section

noncomputable section

open Bundle Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, TopologicalSpace (W x)] [FiberBundle G W]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

variable (I J F V N) in
/-- The continuous maps `f : M → N` whose graph lies in the target of a smooth fibrewise chart
defined on an open subset of the total space of `V`: a partial diffeomorphism `Φ` from the total
space of `V` to `M × N` over the identity of `M`. -/
def fiberwiseChartMaps : Set C(M, N) :=
  {f | ∃ Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod J) (TotalSpace F V) (M × N) ∞,
    (∀ z ∈ Φ.source, (Φ z).1 = z.proj) ∧ ∀ x, (x, f x) ∈ Φ.target}

theorem mem_fiberwiseChartMaps_iff {f : C(M, N)} : f ∈ fiberwiseChartMaps I F V J N ↔
    ∃ Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod J) (TotalSpace F V) (M × N) ∞,
      (∀ z ∈ Φ.source, (Φ z).1 = z.proj) ∧ ∀ x, (x, f x) ∈ Φ.target :=
  Iff.rfl

/-- The maps with a fibrewise chart defined on `V` form an open set. -/
theorem isOpen_fiberwiseChartMaps [CompactSpace M] [LocallyCompactSpace M] :
    IsOpen (fiberwiseChartMaps I F V J N) := by
  refine isOpen_iff_mem_nhds.2 fun f ⟨Φ, hproj, hf⟩ ↦ ?_
  filter_upwards [(ContinuousMap.isOpen_setOfPred_forall_prodMk_mem isCompact_univ
    Φ.open_target).mem_nhds fun x _ ↦ hf x] with g hg
  exact ⟨Φ, hproj, fun x ↦ hg x (mem_univ x)⟩

/-- A diffeomorphism from the total space of `V` to the total space of `W` over the identity of `M`
carries the fibrewise charts of `W` to fibrewise charts of `V` with the same target. -/
private theorem fiberwiseChartMaps_subset_of_diffeomorph
    (D : TotalSpace F V ≃ₘ^∞⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, G)⟯ TotalSpace G W)
    (hD : ∀ z, (D z).proj = z.proj) :
    fiberwiseChartMaps I G W J N ⊆ fiberwiseChartMaps I F V J N := by
  rintro f ⟨Φ, hproj, hf⟩
  refine ⟨D.toPartialDiffeomorph.trans Φ, fun z hz ↦ ?_, fun x ↦ ?_⟩
  · have h := hproj _ hz.2
    exact h.trans ((congrArg TotalSpace.proj (congrFun D.coe_toPartialDiffeomorph z)).trans (hD z))
  · simpa [D.toPartialDiffeomorph_toPartialEquiv, PartialEquiv.trans_target] using hf x

/-- Two bundles whose total spaces are diffeomorphic over the identity of `M`, for instance
isomorphic smooth vector bundles (`TauCeti.bundleDiffeomorph`), have the same maps with a fibrewise
chart. -/
theorem fiberwiseChartMaps_eq_of_diffeomorph
    (D : TotalSpace F V ≃ₘ^∞⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, G)⟯ TotalSpace G W)
    (hD : ∀ z, (D z).proj = z.proj) :
    fiberwiseChartMaps I F V J N = fiberwiseChartMaps I G W J N :=
  (fiberwiseChartMaps_subset_of_diffeomorph D.symm fun z ↦ by
    rw [← hD, D.apply_symm_apply]).antisymm (fiberwiseChartMaps_subset_of_diffeomorph D hD)

variable [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [VectorBundle ℝ G W]

section Pullback

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold J ∞ N]

/-- **A fibrewise chart around a smooth map identifies the bundles.** Let `Φ` be a smooth fibrewise
chart defined on `V` whose target contains the graph of a smooth map `u : M → N`. Its derivative
along the fibres, at the section of `V` corresponding to `u`, is an isomorphism of smooth vector
bundles from `V` to `u^* TN`. -/
theorem exists_equiv_pullback_tangentSpace
    {Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod J) (TotalSpace F V) (M × N) ∞}
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {u : C(M, N)} (hu : ContMDiff I J ∞ u)
    (huΦ : ∀ x, (x, u x) ∈ Φ.target) :
    ∃ e : ∀ x, V x ≃L[ℝ] ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) x,
      ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E')) ∞
        fun z : TotalSpace F V ↦ TotalSpace.mk' E' z.proj (e z.proj z.snd) := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    Bundle.Pullback.contMDiffVectorBundle hu
  -- The section `s` of `V` corresponding to `u`.
  choose s hs using fun x ↦ Φ.toPartialEquiv.exists_mk_eq_symm hproj (huΦ x)
  have hsΦ (x : M) : TotalSpace.mk' F x (s x) ∈ Φ.source := hs x ▸ Φ.map_target (huΦ x)
  have hsm : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (s x) := by
    simp only [hs]
    exact Φ.symm.contMDiffOn.comp_contMDiff (contMDiff_id.prodMk hu) huΦ
  have hΦs (x : M) : (Φ (TotalSpace.mk' F x (s x))).2 = u x := by
    rw [hs x]
    exact congrArg Prod.snd (Φ.right_inv (huΦ x))
  -- The derivative along the fibres; the tangent spaces of `N` are all `E'` by definition.
  let L (x : M) : V x →L[ℝ] ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) x :=
    Manifold.fiberwiseDeriv I J Φ (TotalSpace.mk' F x (s x))
  have hL : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E')) ∞ fun x ↦ TotalSpace.mk' (F →L[ℝ] E')
      (E := fun y ↦ V y →L[ℝ] ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x (L x) := by
    rw [← contMDiffOn_univ]
    refine Manifold.contMDiffOn_hom_of_forall_contMDiff le_rfl le_rfl fun b hb ↦ ?_
    refine contMDiffOn_univ.2 ((Bundle.Pullback.contMDiff_mk_iff (F := E')
      (E := fun y : N ↦ TangentSpace J y) u hu (s := fun y ↦ L y (b y))).2 fun x ↦ ?_)
    have h := (Manifold.contMDiffAt_fiberwiseDeriv_apply (I := I) (I' := J)
      (w₀ := TotalSpace.mk' F x (s x)) (b := fun w ↦ b w.proj)
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hsΦ x)))
      ((hb.comp (contMDiff_proj V)) _)).comp x (hsm x)
    refine h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    exact congrArg (fun q : N ↦ (⟨q, (L y (b y) : E')⟩ : TangentBundle J N)) (hΦs y).symm
  have hbij (x : M) : Function.Bijective (L x) :=
    Manifold.bijective_fiberwiseDeriv (by simp) hproj (hsΦ x)
  -- The fibres are finite-dimensional, so the bijections `L x` are isomorphisms.
  have he (x : M) : ∃ e : V x ≃L[ℝ] ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) x,
      ⇑e = L x := by
    have := VectorBundle.isTopologicalAddGroup ℝ F V x
    have := VectorBundle.continuousSMul ℝ F V x
    have := FiberBundle.t2Space F V x
    have : T2Space (((u : M → N) *ᵖ (TangentSpace J : N → Type _)) x) :=
      inferInstanceAs (T2Space E')
    have := VectorBundle.finiteDimensional ℝ F V x
    exact ⟨(LinearEquiv.ofBijective (L x).toLinearMap (hbij x)).toContinuousLinearEquiv, rfl⟩
  choose e he using he
  exact ⟨e, ((contMDiff_hom_bundle_iff L).1 hL).congr fun z ↦ by rw [he]⟩

variable {f : C(M, N)}

/-- **Two bundles with a common map have the same maps.** If a continuous map `f` from a compact
manifold to a manifold without boundary points has fibrewise charts defined on `V` and on `W`, then
exactly the same maps have fibrewise charts defined on `V` and on `W`: both bundles are isomorphic
to `u^* TN`, for a smooth map `u` close to `f`. -/
theorem fiberwiseChartMaps_eq_of_mem [CompactSpace M] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ G W I] [FiniteDimensional ℝ E'] [T2Space N] [BoundarylessManifold J N]
    (hV : f ∈ fiberwiseChartMaps I F V J N) (hW : f ∈ fiberwiseChartMaps I G W J N) :
    fiberwiseChartMaps I F V J N = fiberwiseChartMaps I G W J N := by
  obtain ⟨Φ, hΦ, hfΦ⟩ := hV
  obtain ⟨Ψ, hΨ, hfΨ⟩ := hW
  obtain ⟨u, hu, K, hK⟩ := f.exists_contMDiff_homotopy_forall_prodMk_mem I J ⊤
    (Φ.open_target.inter Ψ.open_target) fun x ↦ ⟨hfΦ x, hfΨ x⟩
  have huK (x : M) : (x, u x) ∈ Φ.target ∩ Ψ.target := K.apply_one x ▸ hK 1 x
  obtain ⟨e, he⟩ := exists_equiv_pullback_tangentSpace hΦ hu fun x ↦ (huK x).1
  obtain ⟨e', he'⟩ := exists_equiv_pullback_tangentSpace hΨ hu fun x ↦ (huK x).2
  exact (fiberwiseChartMaps_eq_of_diffeomorph (bundleDiffeomorph e he) fun z ↦ by simp).trans
    (fiberwiseChartMaps_eq_of_diffeomorph (bundleDiffeomorph e' he') fun z ↦ by simp).symm

end Pullback

section Cover

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]

section Riemannian

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)]

variable (I J) in
/-- **The exponential charts cover.** Let `f` be a continuous map from a compact manifold to a
Riemannian manifold without boundary. There are a smooth map `u` homotopic to `f` and a radius `r`
such that the tangent balls of radius `r` at the points of a neighbourhood `U` of `u(M)` are normal
domains, and `f x` lies in the image of the ball of radius `r` under `exp_{u x}` for all `x`. -/
theorem exists_contMDiff_homotopic_mem_riemannianExpGraphTube_target (f : C(M, N)) :
    ∃ (u : C(M, N)) (hu : ContMDiff I J ∞ u) (U : Set N) (hU : IsOpen U) (r : ℝ)
      (hr : ∀ q ∈ U, Manifold.IsNormalDomain J N q (Metric.ball 0 r)),
      f.Homotopic u ∧ (∀ x, u x ∈ U) ∧
        ∀ x, (x, f x) ∈ (Manifold.riemannianExpGraphTube hu hU hr).target := by
  obtain ⟨r, hr₀, U, hU, hfU, hr⟩ := (isCompact_range
    f.continuous).exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := J)
  -- The pairs `(x, y)` with `y ∈ U` and `f x ∈ exp_y (B(0, r))`.
  have hW : IsOpen {p : M × N | p.2 ∈ U ∧ f p.1 ∈ Manifold.riemannianExp J N p.2 ''
      Metric.ball 0 r} :=
    (Manifold.isOpen_setOf_mem_riemannianExp_image_ball hU (fun q hq ↦ (hr q hq).subset_expDomain)
      fun q hq ↦ (hr q hq).isLocalDiffeomorphOn).preimage
        (f := fun p : M × N ↦ (p.2, f p.1)) (by fun_prop)
  obtain ⟨u, hu, K, hK⟩ := f.exists_contMDiff_homotopy_forall_prodMk_mem I J ⊤ hW fun x ↦
    ⟨hfU (mem_range_self x), 0, Metric.mem_ball_self hr₀, Manifold.riemannianExp_zero _⟩
  have huK (x : M) : u x ∈ U ∧ f x ∈ Manifold.riemannianExp J N (u x) '' Metric.ball 0 r :=
    K.apply_one x ▸ hK 1 x
  exact ⟨u, hu, U, hU, r, hr, ⟨K⟩, fun x ↦ (huK x).1, fun x ↦
    (Manifold.mem_riemannianExpGraphTube_target hr hu hU).2 (huK x)⟩

end Riemannian

variable [SigmaCompactSpace N]

variable (I J) in
/-- **The bundles `u^* TN` cover all maps.** Every continuous map `f` from a compact manifold to a
manifold without boundary is homotopic to a smooth map `u` such that `f` has a fibrewise chart
defined on `u^* TN`. -/
theorem exists_contMDiff_homotopic_mem_fiberwiseChartMaps_pullback (f : C(M, N)) :
    ∃ u : C(M, N), ContMDiff I J ∞ u ∧ f.Homotopic u ∧
      f ∈ fiberwiseChartMaps I E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) J N := by
  obtain ⟨m⟩ := nonempty_contMDiffRiemannianMetric (IB := J) (n := ⊤) (F := E')
    (E := fun y : N ↦ TangentSpace J y)
  let : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨m.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y) :=
    Bundle.instIsContMDiffRiemannianBundle m
  obtain ⟨u, hu, U, hU, r, hr, hfu, -, h⟩ :=
    exists_contMDiff_homotopic_mem_riemannianExpGraphTube_target I J f
  exact ⟨u, hu, hfu, _, fun z _ ↦ by rw [Manifold.riemannianExpGraphTube_apply], h⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- A smooth map `u` has a fibrewise chart defined on `u^* TN`. -/
theorem mem_fiberwiseChartMaps_pullback_self {u : C(M, N)} (hu : ContMDiff I J ∞ u) :
    u ∈ fiberwiseChartMaps I E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) J N := by
  obtain ⟨m⟩ := nonempty_contMDiffRiemannianMetric (IB := J) (n := ⊤) (F := E')
    (E := fun y : N ↦ TangentSpace J y)
  let : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨m.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y) :=
    Bundle.instIsContMDiffRiemannianBundle m
  obtain ⟨r, hr₀, U, hU, huU, hr⟩ := (isCompact_range
    u.continuous).exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := J)
  exact ⟨Manifold.riemannianExpGraphTube hu hU hr,
    fun z _ ↦ by rw [Manifold.riemannianExpGraphTube_apply],
    Manifold.prodMk_mem_riemannianExpGraphTube_target hr hu hU
      (fun x ↦ huU (mem_range_self x)) hr₀⟩

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

/-- **The bundle of a map.** A smooth map `u` from a compact manifold to a manifold without boundary
has a fibrewise chart defined on `V` exactly when `V` and `u^* TN` are isomorphic smooth vector
bundles. -/
theorem mem_fiberwiseChartMaps_iff_exists_equiv {u : C(M, N)} (hu : ContMDiff I J ∞ u) :
    u ∈ fiberwiseChartMaps I F V J N ↔
      ∃ e : ∀ x, V x ≃L[ℝ] ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) x,
        ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E')) ∞
          fun z : TotalSpace F V ↦ TotalSpace.mk' E' z.proj (e z.proj z.snd) := by
  refine ⟨fun ⟨Φ, hproj, h⟩ ↦ exists_equiv_pullback_tangentSpace hproj hu h, fun ⟨e, he⟩ ↦ ?_⟩
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    Bundle.Pullback.contMDiffVectorBundle hu
  rw [fiberwiseChartMaps_eq_of_diffeomorph (bundleDiffeomorph e he) fun z ↦ by simp]
  exact mem_fiberwiseChartMaps_pullback_self hu

/-- **The maps with a fibrewise chart defined on `V` form an open and closed set**, for the
topology of uniform convergence on maps from a compact manifold to a manifold without boundary. -/
theorem isClopen_fiberwiseChartMaps : IsClopen (fiberwiseChartMaps I F V J N) := by
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun f hf ↦ ?_), isOpen_fiberwiseChartMaps⟩
  obtain ⟨u, hu, -, hfu⟩ := exists_contMDiff_homotopic_mem_fiberwiseChartMaps_pullback I J f
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    Bundle.Pullback.contMDiffVectorBundle hu
  filter_upwards [isOpen_fiberwiseChartMaps.mem_nhds hfu] with g hgu hgV
  exact hf (fiberwiseChartMaps_eq_of_mem hgV hgu ▸ hfu)

/-- **Homotopy invariance.** Homotopic maps from a compact manifold to a manifold without boundary
have fibrewise charts defined on the same vector bundles. -/
theorem _root_.ContinuousMap.Homotopic.mem_fiberwiseChartMaps_iff {f g : C(M, N)}
    (h : f.Homotopic g) :
    f ∈ fiberwiseChartMaps I F V J N ↔ g ∈ fiberwiseChartMaps I F V J N := by
  obtain ⟨K⟩ := h
  have hK := (isClopen_fiberwiseChartMaps (I := I) (F := F) (V := V) (J := J) (N := N)).preimage
    K.curry.continuous
  have h0 : f ∈ fiberwiseChartMaps I F V J N ↔
      (0 : unitInterval) ∈ K.curry ⁻¹' fiberwiseChartMaps I F V J N := by
    rw [mem_preimage, show K.curry 0 = f from ContinuousMap.ext K.apply_zero]
  have h1 : g ∈ fiberwiseChartMaps I F V J N ↔
      (1 : unitInterval) ∈ K.curry ⁻¹' fiberwiseChartMaps I F V J N := by
    rw [mem_preimage, show K.curry 1 = g from ContinuousMap.ext K.apply_one]
  rw [h0, h1]
  rcases isClopen_iff.1 hK with h | h <;> simp only [h, mem_empty_iff_false, mem_univ]

end Cover

end TauCeti
