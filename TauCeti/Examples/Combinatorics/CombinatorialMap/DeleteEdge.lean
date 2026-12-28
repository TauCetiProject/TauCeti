/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.DeleteEdge.Component
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps
import TauCeti.Combinatorics.PermutationTriple.Decidable

/-!
# Examples of the deletion of an edge

* The digon, two parallel edges between two vertices, has two faces of degree `2`. Deleting one of
  its edges leaves a planar map in which the face of every dart has degree `2`.
* The figure eight has a face of degree `2` and two of degree `1`. Deleting one of its loops merges
  the face of degree `2` with a face of degree `1` into a face of degree `1`.
* The loop has two faces of degree `1`, and no dart remains when its edge is deleted. Another edge
  is needed for the result to be connected.
* When a loop lies beside a disjoint edge, deleting the loop removes its vertex. A remaining dart at
  the vertex of the deleted edge is needed for the number of vertices not to change.
* Deleting the middle edge of the path with three edges leaves two planar components with two edges
  in total. The degrees of their faces add up to `6 - 2`.
* Deleting an end edge of the path with two edges leaves a single edge.
* The map on the torus with one vertex and one face has the same face on both sides of the edge
  `{0, 1}`, but the two remaining darts lie in one component after deleting this edge. Planarity is
  needed for an edge of this kind to be a bridge.
-/

public section

namespace TauCeti.Examples.CombinatorialMap

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.SmallMaps

/-! ### The digon -/

/-- The two faces of the digon, `{0, 3}` and `{1, 2}`, have degree `2`. -/
theorem faceDegree_digon (d : Fin 4) : digon.faceDegree d = 2 := by
  rw [faceDegree_def, facePerm_def, ← Perm.cycleLenOf_eq_minimalPeriod]
  revert d
  decide +kernel

/-- The darts `0` and `1` of the first edge of the digon lie in different faces. -/
theorem faceOf_digon_ne : digon.faceOf 0 ≠ digon.faceOf (digon.α 0) := by
  rw [Ne, faceOf_eq_faceOf_iff, facePerm_def]
  decide +kernel

example : (digon.deleteEdge 0).IsPlanar := by
  have : Nonempty ({0, digon.α 0}ᶜ : Set (Fin 4)) :=
    ⟨2, by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; decide⟩
  exact isPlanar_digon.deleteEdge faceOf_digon_ne

-- After the deletion there is one face, of degree `2 + 2 - 2 = 2`.
example (d : ({0, digon.α 0}ᶜ : Set (Fin 4))) :
    (digon.deleteEdge 0).faceDegree d = 2 := by
  by_cases hd : digon.faceOf d = digon.faceOf 0 ∨ digon.faceOf d = digon.faceOf (digon.α 0)
  · simpa [faceDegree_digon] using faceDegree_deleteEdge_add_two faceOf_digon_ne hd
  · rw [not_or] at hd
    rw [faceDegree_deleteEdge_of_ne hd.1 hd.2, faceDegree_digon]

/-! ### The figure eight -/

-- Deleting the loop with darts `0` and `1` merges the outer face `{0, 2}` with the face `{1}` into
-- the face `{2}`, of degree `2 + 1 - 2 = 1`: the dart `2` becomes the dart after itself. Since `1`
-- is alone in its face, the walk goes from `2` directly to the dart after `0`.
example (h : (2 : Fin 4) ∈ ({0, figureEight.α 0}ᶜ : Set (Fin 4))) :
    ((figureEight.deleteEdge 0).facePerm ⟨2, h⟩ : Fin 4) = 2 ∧
      (figureEight.deleteEdge 0).faceDegree ⟨2, h⟩ = 1 := by
  have hd : figureEight.faceOf 2 = figureEight.faceOf 0 := by
    rw [faceOf_eq_faceOf_iff, facePerm_def]
    decide +kernel
  have hr : figureEight.faceOf 0 ≠ figureEight.faceOf (figureEight.α 0) := by
    rw [Ne, faceOf_eq_faceOf_iff, facePerm_def]
    decide +kernel
  have hdeg := faceDegree_deleteEdge_add_two hr (d := ⟨2, h⟩) (Or.inl hd)
  have hα : figureEight.α 0 = 1 := by decide
  have hφ : figureEight.facePerm 2 = 0 := by
    rw [facePerm_def]
    decide
  refine ⟨?_, by simpa [faceDegree_figureEight, hα] using hdeg⟩
  rw [coe_deleteEdge_facePerm_of_eq hφ, facePerm_def]
  decide

/-! ### Two degenerate cases -/

-- The two darts of the loop lie in different faces, and no dart remains.
example : loop.faceOf 0 ≠ loop.faceOf (loop.α 0) ∧ IsEmpty ({0, loop.α 0}ᶜ : Set (Fin 2)) := by
  constructor
  · rw [Ne, faceOf_eq_faceOf_iff, facePerm_def]
    decide +kernel
  · rw [Set.isEmpty_coe_sort, Set.compl_empty_iff, Set.eq_univ_iff_forall]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

-- A loop with darts `0` and `1` beside a disjoint edge: the darts `0` and `1` lie in different
-- faces, and deleting the loop removes its vertex.
example : (ofFinFour (swap 0 1)).faceOf 0 ≠
      (ofFinFour (swap 0 1)).faceOf ((ofFinFour (swap 0 1)).α 0) ∧
    ((ofFinFour (swap 0 1)).deleteEdge 0).vertexCount < (ofFinFour (swap 0 1)).vertexCount := by
  constructor
  · rw [Ne, faceOf_eq_faceOf_iff, facePerm_def]
    decide +kernel
  · have h₁ : ((ofFinFour (swap 0 1)).deleteEdge 0).vertexCount ≤ 2 := by
      have hE := (ofFinFour (swap 0 1)).edgeCount_deleteEdge_add_one 0
      have hE' := (ofFinFour (swap 0 1)).two_mul_edgeCount
      have hD := ((ofFinFour (swap 0 1)).deleteEdge 0).two_mul_edgeCount
      have hV := ((ofFinFour (swap 0 1)).deleteEdge 0).σ.orbitCount_le_card
      rw [Nat.card_fin] at hE'
      rw [← vertexCount_def] at hV
      omega
    have h₂ : (ofFinFour (swap 0 1)).vertexCount = 3 := by
      have h := cycleCounts_toPermutationTriple (ofFinFour (swap 0 1)) (Equiv.refl _)
      rw [toPermutationTriple_refl, ← PermutationTriple.computedCycleCounts_eq] at h
      exact (congrArg Prod.fst h).symm.trans (by decide +kernel)
    omega

/-! ### The path with three edges -/

/-- The path with three edges `{0, 1}`, `{2, 3}` and `{4, 5}`, with inner vertices `{1, 2}` and
`{3, 4}`. -/
def threeEdgePath : CombinatorialMap (Fin 6) where
  σ := swap 1 2 * swap 3 4
  α := swap 0 1 * swap 2 3 * swap 4 5
  α_involutive := by unfold Function.Involutive; decide
  α_free := by decide

/-- The rotation of the path with three edges is `(1 2)(3 4)`. -/
theorem threeEdgePath_σ : threeEdgePath.σ = swap 1 2 * swap 3 4 := (rfl)

/-- The edge involution of the path with three edges is `(0 1)(2 3)(4 5)`. -/
theorem threeEdgePath_α : threeEdgePath.α = swap 0 1 * swap 2 3 * swap 4 5 := (rfl)

/-- The path with three edges is planar. -/
theorem isPlanar_threeEdgePath : threeEdgePath.IsPlanar := by
  rw [isPlanar_iff_ofTwo]
  decide +kernel

/-- The two darts of the middle edge of the path lie in the same face. -/
theorem faceOf_threeEdgePath_eq :
    threeEdgePath.faceOf 2 = threeEdgePath.faceOf (threeEdgePath.α 2) := by
  rw [faceOf_eq_faceOf_iff, facePerm_def]
  decide +kernel

/-- The face of the path with three edges has degree `6`. -/
theorem faceDegree_threeEdgePath (d : Fin 6) : threeEdgePath.faceDegree d = 6 := by
  rw [faceDegree_def, facePerm_def, ← Perm.cycleLenOf_eq_minimalPeriod]
  revert d
  decide +kernel

-- The components of the darts `1` and `4` after deleting the middle edge are different planar maps
-- with `3 - 1` edges in total, and the degrees of the faces of these darts add up to `6 - 2`.
example :
    let N := threeEdgePath.deleteEdge 2
    let x : ({2, threeEdgePath.α 2}ᶜ : Set (Fin 6)) :=
      ⟨1, by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; decide⟩
    let y : ({2, threeEdgePath.α 2}ᶜ : Set (Fin 6)) :=
      ⟨4, by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; decide⟩
    N.componentOf x ≠ N.componentOf y ∧
      (N.component (N.componentOf x)).IsPlanar ∧
      (N.component (N.componentOf y)).IsPlanar ∧
      (N.component (N.componentOf x)).edgeCount + (N.component (N.componentOf y)).edgeCount = 2 ∧
      (N.component (N.componentOf x)).faceDegree ⟨x, rfl⟩ +
        (N.component (N.componentOf y)).faceDegree ⟨y, rfl⟩ = 4 := by
  intro N x y
  have hx : (1 : Fin 6) = threeEdgePath.σ 2 := by decide
  have hy : (4 : Fin 6) = threeEdgePath.σ (threeEdgePath.α 2) := by decide
  have hM := isPlanar_threeEdgePath
  have hr := faceOf_threeEdgePath_eq
  have hE : (N.component (N.componentOf x)).edgeCount + (N.component (N.componentOf y)).edgeCount +
      1 = threeEdgePath.edgeCount := hM.edgeCount_component_deleteEdge_add hr hx hy
  have hF : N.faceDegree x + N.faceDegree y + 2 = threeEdgePath.faceDegree 2 :=
    faceDegree_deleteEdge_add_faceDegree_deleteEdge_add_two hr hx hy
  rw [edgeCount_fin (n := 3)] at hE
  rw [faceDegree_threeEdgePath] at hF
  refine ⟨hM.componentOf_deleteEdge_ne hr hx hy, hM.isPlanar_component_deleteEdge _,
    hM.isPlanar_component_deleteEdge _, by omega, ?_⟩
  simp only [faceDegree_component]
  omega

/-! ### The path with two edges -/

-- The path with edges `{0, 1}` and `{2, 3}` and middle vertex `{1, 2}`. The dart `0` is alone at
-- its vertex, and deleting its edge leaves the single edge `{2, 3}`, whose face has degree `4 - 2`.
example : ((ofFinFour (swap 1 2)).deleteEdge 0).IsPlanar ∧
    ∀ d, ((ofFinFour (swap 1 2)).deleteEdge 0).faceDegree d = 2 := by
  have hM : (ofFinFour (swap 1 2)).IsPlanar := by
    rw [isPlanar_iff_ofTwo]
    decide +kernel
  have hσ : (ofFinFour (swap 1 2)).σ 0 = 0 := by decide
  have hface (d : Fin 4) : (ofFinFour (swap 1 2)).faceOf d = (ofFinFour (swap 1 2)).faceOf 0 := by
    rw [faceOf_eq_faceOf_iff, facePerm_def]
    revert d
    decide +kernel
  have hdeg : (ofFinFour (swap 1 2)).faceDegree 0 = 4 := by
    rw [faceDegree_def, facePerm_def, ← Perm.cycleLenOf_eq_minimalPeriod]
    decide +kernel
  have : Nonempty ({0, (ofFinFour (swap 1 2)).α 0}ᶜ : Set (Fin 4)) :=
    ⟨2, by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; decide⟩
  refine ⟨hM.deleteEdge_of_σ_eq (.inl rfl) hσ, fun d ↦ ?_⟩
  have := faceDegree_deleteEdge_add_two_of_σ_eq (.inl rfl) hσ (hface d)
  omega

/-! ### The torus -/

-- Both darts of the edge `{0, 1}` lie in the only face of the torus map. After deleting this edge,
-- the darts `2 = σ 0` and `3 = σ 1` are the two darts of the other edge, in one component.
example :
    let x : ({0, torus.α 0}ᶜ : Set (Fin 4)) := ⟨2, by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, torus_α]; decide⟩
    let y : ({0, torus.α 0}ᶜ : Set (Fin 4)) := ⟨3, by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, torus_α]; decide⟩
    torus.faceOf 0 = torus.faceOf (torus.α 0) ∧ 2 = torus.σ 0 ∧ 3 = torus.σ (torus.α 0) ∧
      (torus.deleteEdge 0).componentOf x = (torus.deleteEdge 0).componentOf y := by
  intro x y
  refine ⟨?_, by rw [torus_σ]; decide, by rw [torus_σ, torus_α]; decide, ?_⟩
  · rw [faceOf_eq_faceOf_iff, facePerm_def, torus_σ, torus_α]
    decide +kernel
  · have h : torus.α 3 = 2 := by rw [torus_α]; decide
    have hα : (torus.deleteEdge 0).α y = x :=
      Subtype.ext ((coe_deleteEdge_α_apply _).trans h)
    rw [← hα, componentOf_α]

end TauCeti.Examples.CombinatorialMap
