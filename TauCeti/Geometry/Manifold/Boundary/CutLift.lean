/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Topology.ClusterSet
import TauCeti.Topology.ContinuousOn.Extension
import Mathlib.Tactic.TypeStar

/-!
# Lifting a homeomorphism across a surface cut

`ContinuousMap.exists_homeomorph_lift_of_boundary_cut` supplies the topological lift
for cutting along a fixed proper arc in the boundary-relative induction of
[Epstein, *Curves on 2-manifolds and isotopies*, Theorem 6.3, pp. 99–101](https://doi.org/10.1007/BF02392203)
(TeichmullerGeometry §0.0d).

The quotient identifies the intrinsic interior homeomorphically with the complement of
the boundary image. A homeomorphism preserving the boundary image setwise also preserves
its complement. Each point has a neighborhood basis whose intersections with the interior
are preconnected. The interior lift therefore has preconnected cluster sets, each contained
in a quotient fiber. Total disconnectedness of the fibers makes each cluster set a
subsingleton. The cluster-set extension theorem extends the interior lift and its inverse.
Density of the interior gives the inverse equations and extends the commuting relation to
the whole cut surface.
-/

public section

open Set Topology Filter TopologicalSpace
open scoped Manifold
noncomputable section
namespace TauCeti

private theorem cluster_in_fiber {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (q : C(X, Y)) (f : C(Y, Y)) {U : Set X} {g : X → X}
    (hrel : ∀ x ∈ U, q (g x) = f (q x)) {x y : X}
    (hy : y ∈ TauCeti.clusterSetOn g U x) : q y = f (q x) := by
  have hc := (TauCeti.mem_clusterSetOn_iff.mp hy).continuousAt_comp q.continuous.continuousAt
  have he : (q ∘ g) =ᶠ[𝓝[U] x] (f ∘ q) := eventually_nhdsWithin_of_forall hrel
  have hc' := hc.congrFun he
  have : NeBot (𝓝[U] x) := (hc'.clusterPt.neBot.mono inf_le_right).of_map
  have ht : Tendsto (f ∘ q) (𝓝[U] x) (𝓝 (f (q x))) :=
    (f.continuous.comp q.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.mapClusterPt_iff_eq.mp hc'

private theorem surface_approach {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] (x : X) :
    TauCeti.IsPreconnectedApproachAt ((𝓡∂ 2).interior X) x := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X
  rw [TauCeti.isPreconnectedApproachAt_def]
  intro s hs
  obtain ⟨V, ⟨hVo, hxV, hVc⟩, hVs⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp hs
  let O : Opens X := ⟨V, hVo⟩
  let : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.mp hVc.isPreconnected
  have hp := (𝓡∂ 2).isPreconnected_interior_of_finiteDimensional (M := O)
  have he : (Subtype.val : O → X) '' (𝓡∂ 2).interior O =
      (𝓡∂ 2).interior X ∩ V := by
    rw [ModelWithCorners.interior_open]
    exact (Subtype.image_preimage_val V ((𝓡∂ 2).interior X)).trans (inter_comm _ _)
  refine ⟨V, hVo.mem_nhds hxV, hVs, ?_⟩
  rw [← he]
  exact hp.image _ continuous_subtypeVal.continuousOn

private theorem extend_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X] [T2Space X] [T2Space Y]
    (q : C(X, Y)) (f : C(Y, Y)) (htd : ∀ y, IsTotallyDisconnected (q ⁻¹' {y}))
    (g : X → X) (hg : ContinuousOn g ((𝓡∂ 2).interior X))
    (hrel : ∀ x ∈ (𝓡∂ 2).interior X, q (g x) = f (q x)) :
    ∃ F : C(X, X), EqOn F g ((𝓡∂ 2).interior X) ∧ ∀ x, q (F x) = f (q x) := by
  have hsub (x : X) : (TauCeti.clusterSetOn g ((𝓡∂ 2).interior X) x).Subsingleton := by
    have hp := TauCeti.isPreconnected_clusterSetOn isCompact_univ (mapsTo_univ _ _) hg
      (surface_approach x)
    exact htd (f (q x)) _ (fun _ hy ↦ cluster_in_fiber q f hrel hy) hp
  obtain ⟨F, hFc, heq⟩ := TauCeti.exists_continuousOn_closure_eqOn hg isCompact_univ
    (mapsTo_univ _ _) (fun x _ => hsub x)
  have hdense : Dense ((𝓡∂ 2).interior X) := (𝓡∂ 2).dense_interior_of_finiteDimensional
  have hcontF : Continuous F := continuousOn_univ.mp (hdense.closure_eq ▸ hFc)
  refine ⟨⟨F, hcontF⟩, heq, ?_⟩
  have he : EqOn (q ∘ F) (f ∘ q) ((𝓡∂ 2).interior X) :=
    (heq.comp_left (g := q)).trans (fun x hx ↦ hrel x hx)
  exact congrFun (Continuous.ext_on hdense (q.continuous.comp hcontF)
    (f.continuous.comp q.continuous) he)

private theorem extend_interior_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X] [T2Space X] [T2Space Y]
    (q : C(X, Y)) (f : C(Y, Y)) (htd : ∀ y, IsTotallyDisconnected (q ⁻¹' {y}))
    (e : C((𝓡∂ 2).interior X, (𝓡∂ 2).interior X))
    (hrel : ∀ x, q (e x : X) = f (q x)) :
    ∃ F : C(X, X), (∀ x : (𝓡∂ 2).interior X, F x = (e x : X)) ∧
      ∀ x, q (F x) = f (q x) := by
  let g : X → X := Function.extend Subtype.val (Subtype.val ∘ e) id
  have he (x : (𝓡∂ 2).interior X) : g x = (e x : X) :=
    Subtype.val_injective.extend_apply (Subtype.val ∘ e) id x
  have hgc : ContinuousOn g ((𝓡∂ 2).interior X) :=
    (continuous_subtypeVal.comp e.continuous).continuousOn_extend_subtypeVal id
  obtain ⟨F, hF, hqF⟩ := extend_lift q f htd g hgc
    (fun x hx => (congrArg q (he ⟨x, hx⟩)).trans (hrel ⟨x, hx⟩))
  exact ⟨F, fun x => (hF x.property).trans (he x), hqF⟩

private theorem inverse_on_interior {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [T2Space X]
    (F G : C(X, X)) (e : (𝓡∂ 2).interior X ≃ₜ (𝓡∂ 2).interior X)
    (hF : ∀ x : (𝓡∂ 2).interior X, F x = (e x : X))
    (hG : ∀ x : (𝓡∂ 2).interior X, G x = (e.symm x : X)) :
    Function.LeftInverse G F := by
  have he : EqOn (G ∘ F) id ((𝓡∂ 2).interior X) := by
    intro x hx
    change G (F x) = x
    rw [hF ⟨x, hx⟩, hG (e ⟨x, hx⟩), e.symm_apply_apply]
  exact congrFun (Continuous.ext_on (𝓡∂ 2).dense_interior_of_finiteDimensional
    (G.continuous.comp F.continuous) continuous_id he)

private theorem homeomorph_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X] [T2Space X] [T2Space Y]
    (q : C(X, Y)) (f : Y ≃ₜ Y) (htd : ∀ y, IsTotallyDisconnected (q ⁻¹' {y}))
    (e : (𝓡∂ 2).interior X ≃ₜ (𝓡∂ 2).interior X)
    (hrel : ∀ x, q (e x : X) = f (q x)) :
    ∃ F : X ≃ₜ X, (∀ x : (𝓡∂ 2).interior X, F x = (e x : X)) ∧
      ∀ x, q (F x) = f (q x) := by
  have hsemi : Function.Semiconj (fun x : (𝓡∂ 2).interior X ↦ q x) e f := hrel
  have hinv := hsemi.inverses_right e.right_inv f.left_inv
  obtain ⟨F, hF, hqF⟩ := extend_interior_map q f.toContinuousMap htd e.toContinuousMap hrel
  obtain ⟨G, hG, _hqG⟩ :=
    extend_interior_map q f.symm.toContinuousMap htd e.symm.toContinuousMap hinv
  let Φ : X ≃ₜ X :=
    { toEquiv := ⟨F, G, inverse_on_interior F G e hF hG,
        inverse_on_interior G F e.symm hG hF⟩
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  exact ⟨Φ, hF, hqF⟩

private theorem interior_quotient_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) X]
    [CompactSpace X] [T2Space Y] (q : C(X, Y)) (hq : IsQuotientMap q)
    (hu : ∀ x ∈ (𝓡∂ 2).interior X, ∀ y, q y = q x → y = x) :
    ∃ e : (𝓡∂ 2).interior X ≃ₜ ↥((q '' (𝓡∂ 2).boundary X)ᶜ),
      ∀ x, (e x : Y) = q x := by
  let V : Set Y := (q '' (𝓡∂ 2).boundary X)ᶜ
  have ho : IsOpen V := ((𝓡∂ 2).isClosed_boundary_of_finiteDimensional X).isCompact.image
    q.continuous |>.isClosed |>.isOpen_compl
  have hboundary : q ⁻¹' (q '' (𝓡∂ 2).boundary X) = (𝓡∂ 2).boundary X := by
    refine subset_antisymm ?_ (subset_preimage_image _ _)
    rintro x ⟨y, hy, hyx⟩
    by_contra hx
    have hi : x ∈ (𝓡∂ 2).interior X := by rwa [← ModelWithCorners.compl_boundary]
    exact hx (hu x hi y hyx ▸ hy)
  have he : q ⁻¹' V = (𝓡∂ 2).interior X := by
    change q ⁻¹' (q '' (𝓡∂ 2).boundary X)ᶜ = (𝓡∂ 2).interior X
    rw [preimage_compl, hboundary, ModelWithCorners.compl_boundary]
  let r := V.restrictPreimage q
  have hqr : IsQuotientMap r := hq.restrictPreimage_isOpen ho
  have hr : Function.Injective r := (Set.mapsTo_preimage q V).restrict_inj.mpr <| by
    intro x _ y hy hxy
    exact hu y (he ▸ hy) x hxy
  let e : (𝓡∂ 2).interior X ≃ₜ V := (Homeomorph.setCongr he.symm).trans
    ((isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hqr, hr⟩).homeomorph r)
  exact ⟨e, fun _ => rfl⟩

/-- Let `q` be a quotient map from a compact Hausdorff surface to a Hausdorff space.
Suppose its fibers are totally disconnected and the fiber through every interior point is
a singleton. A homeomorphism `f` preserving the image of the intrinsic boundary setwise
admits a lift `F` with `q (F x) = f (q x)` for every `x`. -/
theorem _root_.ContinuousMap.exists_homeomorph_lift_of_boundary_cut {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X] [T2Space X] [T2Space Y]
    (q : C(X, Y)) (hq : IsQuotientMap q) (f : Y ≃ₜ Y)
    (htd : ∀ y, IsTotallyDisconnected (q ⁻¹' {y}))
    (hu : ∀ x ∈ (𝓡∂ 2).interior X, ∀ y, q y = q x → y = x)
    (hpreserve : f '' (q '' (𝓡∂ 2).boundary X) = q '' (𝓡∂ 2).boundary X) :
    ∃ F : X ≃ₜ X, ∀ x, q (F x) = f (q x) := by
  obtain ⟨c, hc⟩ := interior_quotient_homeomorph q hq hu
  let B : Set Y := q '' (𝓡∂ 2).boundary X
  have hB : f '' B = B := hpreserve
  have hpreimage : f ⁻¹' B = B := by
    simpa only [hB] using f.preimage_image B
  let fV : ↥(Bᶜ) ≃ₜ ↥(Bᶜ) := f.subtype fun y ↦ by
    change y ∈ Bᶜ ↔ y ∈ f ⁻¹' Bᶜ
    rw [preimage_compl, hpreimage]
  let e := c.trans (fV.trans c.symm)
  have he (x : (𝓡∂ 2).interior X) : q (e x : X) = f (q x) := by
    rw [← hc, show c (e x) = fV (c x) from c.apply_symm_apply _]
    exact congrArg f (hc x)
  obtain ⟨F, _hF, hqF⟩ := homeomorph_lift q f htd e he
  exact ⟨F, hqF⟩

end TauCeti
