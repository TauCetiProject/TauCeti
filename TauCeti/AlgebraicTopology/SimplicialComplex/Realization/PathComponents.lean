/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Graph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.FacePoints
import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Path components of the realization of a simplicial complex

Let `L` be a precomplex on `ι`, and `L.facePoints` its realization inside the realization of the
full simplex on `ι`. Two points of `L.facePoints` are joined by a path in it exactly when the
vertices of their carriers are joined in the edge graph of `L`
(`PreAbstractSimplicialComplex.joinedIn_facePoints_iff`). Indeed every point is joined to the
vertices of its carrier, and the connected component of these vertices in the edge graph does not
change on the open star of a vertex, so it is locally constant.

If every element of `ι` is a vertex of `L`, this identifies the path components of `L.facePoints`
with the connected components of the edge graph
(`PreAbstractSimplicialComplex.zerothHomotopyFacePointsEquiv`). Otherwise the edge graph has
additional components, the elements of `ι` that are not vertices of `L`.

## Main definitions

* `PreAbstractSimplicialComplex.zerothHomotopyFacePointsEquiv`: the path components of the
  realization of `L` correspond to the connected components of its edge graph, if every element of
  `ι` is a vertex of `L`.

## Main results

* `PreAbstractSimplicialComplex.joinedIn_facePoints_vertex`: a point of the realization of `L` is
  joined inside it to every vertex of its carrier.
* `PreAbstractSimplicialComplex.joinedIn_facePoints_iff`: two points of the realization of `L` are
  joined inside it exactly when vertices of their carriers are joined in the edge graph.
* `PreAbstractSimplicialComplex.zerothHomotopyFacePointsEquiv_mk`,
  `PreAbstractSimplicialComplex.zerothHomotopyFacePointsEquiv_symm_mk`: the equivalence on the
  component of a point, and its inverse on the component of a vertex.
-/

public section

noncomputable section

open AbstractSimplicialComplex Topology

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
  {x y : Realization (⊤ : AbstractSimplicialComplex ι)} {v w : ι}

/-- The connected component, in the edge graph, of the vertices of the face carrying a point. -/
private def component (x : L.facePoints) : L.edgeGraph.ConnectedComponent :=
  L.edgeGraph.connectedComponentMk (support_nonempty _ x.val).choose

/-- Every vertex of the face carrying `x` lies in `component x`. -/
private theorem component_eq (x : L.facePoints) (hv : v ∈ x.val.val.support) :
    component x = L.edgeGraph.connectedComponentMk v :=
  SimpleGraph.ConnectedComponent.sound
    (reachable_edgeGraph_of_mem_of_mem (mem_facePoints.mp x.property) (Exists.choose_spec _) hv)

/-- The component is constant on open stars, so it is locally constant. -/
private theorem isLocallyConstant_component : IsLocallyConstant (component (L := L)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  obtain ⟨v, hv⟩ := support_nonempty _ x.val
  have hopen := (isOpen_openStarRealization _ v).preimage
    (continuous_subtypeVal (p := (· ∈ L.facePoints)))
  filter_upwards [hopen.mem_nhds ((mem_openStarRealization_iff_mem_support _).mpr hv)] with y hy
  rw [component_eq y ((mem_openStarRealization_iff_mem_support _).mp hy), component_eq x hv]

/-- Points joined by a path have the same component. -/
private theorem component_eq_of_path {x y : L.facePoints} (γ : Path x y) :
    component x = component y := by
  simpa using (isLocallyConstant_component.comp_continuous
    γ.continuous).apply_eq_of_preconnectedSpace 0 1

omit [DecidableEq ι] in
/-- A point of the realization of `L` is joined inside it to every vertex of its carrier. -/
theorem joinedIn_facePoints_vertex (hx : x ∈ L.facePoints) (hv : v ∈ x.val.support) :
    JoinedIn L.facePoints x (vertex _ v) := by
  classical
  have h : x.val.support ∪ (vertex (⊤ : AbstractSimplicialComplex ι) v).val.support =
      x.val.support := by
    rw [support_vertex, Finset.union_eq_left, Finset.singleton_subset_iff]
    exact hv
  rw [facePoints_def]
  exact joinedIn_of_support_union_mem (P := L) (by rw [h]; exact support_mem _ x)
    (by rw [h]; exact mem_facePoints.mp hx)

/-- Two points of the realization of `L` are joined by a path inside it exactly when a vertex `v` of
the carrier of the first and a vertex `w` of the carrier of the second are joined in the edge graph
of `L`. -/
theorem joinedIn_facePoints_iff (hx : x ∈ L.facePoints) (hy : y ∈ L.facePoints)
    (hv : v ∈ x.val.support) (hw : w ∈ y.val.support) :
    JoinedIn L.facePoints x y ↔ L.edgeGraph.Reachable v w := by
  constructor
  · intro h
    have hc := component_eq_of_path h.joined_subtype.somePath
    rw [component_eq ⟨x, _⟩ hv, component_eq ⟨y, _⟩ hw] at hc
    exact SimpleGraph.ConnectedComponent.exact hc
  · rintro ⟨p⟩
    refine (joinedIn_facePoints_vertex hx hv).trans <|
      JoinedIn.trans ?_ (joinedIn_facePoints_vertex hy hw).symm
    have hvL : {v} ∈ L := singleton_mem_of_mem (mem_facePoints.mp hx) hv
    clear hx hy hv hw
    induction p with
    | nil => exact .refl (by simpa [mem_facePoints] using hvL)
    | @cons a b _ hab _ ih =>
      have hface := ((L.edgeGraph_adj a b).mp hab).2
      have hsupp : (vertex (⊤ : AbstractSimplicialComplex ι) a).val.support ∪
          (vertex (⊤ : AbstractSimplicialComplex ι) b).val.support = {a, b} := by
        rw [support_vertex, support_vertex, ← Finset.insert_eq]
      refine JoinedIn.trans ?_ (ih (singleton_mem_of_mem hface (by simp)))
      rw [facePoints_def]
      exact joinedIn_of_support_union_mem (P := L)
        (hsupp ▸ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty a {b}))
        (hsupp ▸ hface)

/-- If every element of `ι` is a vertex of `L`, the component is a complete invariant of path
components and takes every value. -/
private theorem bijective_lift_component (h : ∀ v, {v} ∈ L) :
    Function.Bijective
      (ZerothHomotopy.lift (component (L := L)) fun _ _ ↦ component_eq_of_path) := by
  refine ⟨fun a b ↦ ?_, fun C ↦ ?_⟩
  · induction a with | mk x
    induction b with | mk y
    obtain ⟨v, hv⟩ := support_nonempty _ x.val
    obtain ⟨w, hw⟩ := support_nonempty _ y.val
    rw [ZerothHomotopy.lift_mk, ZerothHomotopy.lift_mk, component_eq x hv, component_eq y hw,
      SimpleGraph.ConnectedComponent.eq, ← joinedIn_facePoints_iff x.property y.property hv hw]
    exact fun hxy ↦ ZerothHomotopy.sound hxy.joined_subtype.somePath
  · induction C using SimpleGraph.ConnectedComponent.ind with | _ v
    refine ⟨.mk ⟨vertex _ v, by simpa [mem_facePoints] using h v⟩, ?_⟩
    rw [ZerothHomotopy.lift_mk, component_eq _ (v := v) (by simp)]

/-- **Path components of a simplicial complex.** If every element of `ι` is a vertex of `L`, the
path components of the realization of `L` correspond to the connected components of its edge
graph. -/
def zerothHomotopyFacePointsEquiv (h : ∀ v, {v} ∈ L) :
    ZerothHomotopy L.facePoints ≃ L.edgeGraph.ConnectedComponent :=
  .ofBijective _ (bijective_lift_component h)

/-- The path component of a point corresponds to the component of any vertex of its carrier. -/
theorem zerothHomotopyFacePointsEquiv_mk (h : ∀ v, {v} ∈ L) (x : L.facePoints)
    (hv : v ∈ x.val.val.support) :
    zerothHomotopyFacePointsEquiv h (.mk x) = L.edgeGraph.connectedComponentMk v := by
  rw [zerothHomotopyFacePointsEquiv, Equiv.ofBijective_apply, ZerothHomotopy.lift_mk,
    component_eq x hv]

/-- The component of a vertex `v` in the edge graph corresponds to the path component of the point
`v`. -/
@[simp]
theorem zerothHomotopyFacePointsEquiv_symm_mk (h : ∀ v, {v} ∈ L) (v : ι) :
    (zerothHomotopyFacePointsEquiv h).symm (L.edgeGraph.connectedComponentMk v) =
      .mk ⟨vertex _ v, by simpa [mem_facePoints] using h v⟩ := by
  rw [Equiv.symm_apply_eq, zerothHomotopyFacePointsEquiv_mk h _ (v := v) (by simp)]

end PreAbstractSimplicialComplex
