/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.DeleteEdge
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

end TauCeti.Examples.CombinatorialMap
