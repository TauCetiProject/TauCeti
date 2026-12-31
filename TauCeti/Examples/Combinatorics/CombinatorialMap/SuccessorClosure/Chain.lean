/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Chain
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SuccessorClosure.Successor

/-!
# Examples of distances read from the chains of successors

* The tree with one edge, root label `0` and child label `1`: in the closed map, the root is at
  distance `1` from the extra vertex, and the child at distance `2`. Without the `+ 1` of the
  pointed-distance identity, the root, whose label is minimal, would be at distance `0`, the
  distance of the extra vertex to itself.
* The same tree with child label `0`: both vertices are at distance `1` from the extra vertex.
-/

public section

open Function Set

namespace TauCeti.Examples.SuccessorClosure

open CombinatorialMap SmallMaps

/-- The single edge is a tree: it is planar with one face. -/
theorem isTree_singleEdge : singleEdge.IsTree := by
  have hE := edgeCount_fin (n := 1) singleEdge
  have hF := mul_faceCount_eq_two_mul_edgeCount faceDegree_singleEdge
  exact isTree_iff.2 ⟨isPlanar_singleEdge, by omega⟩

/-- The labels `0` at the root and `1` at the child make the single edge a labelled tree map. -/
theorem isLabelledTreeMap_singleEdge : singleEdge.IsLabelledTreeMap edgeLabel 0 where
  isTree := isTree_singleEdge
  apply_σ := by
    rw [edgeLabel_def]
    decide
  abs_apply_α_sub_le_one := by
    rw [edgeLabel_def]
    decide
  apply_root := by rw [edgeLabel_def]; rfl

-- The root is at distance `1` from the extra vertex, and the child at distance `2`.
example (h : Bijective (singleEdge.closureRotation edgeLabel univ)) :
    (singleEdge.closureMap edgeLabel univ h).graph.dist
        ((singleEdge.closureMap edgeLabel univ h).vertexOf (⟨0, mem_univ _⟩, true))
        ((singleEdge.closureMap edgeLabel univ h).vertexOf (⟨0, mem_univ _⟩, false)) = 1 ∧
      (singleEdge.closureMap edgeLabel univ h).graph.dist
        ((singleEdge.closureMap edgeLabel univ h).vertexOf (⟨1, mem_univ _⟩, true))
        ((singleEdge.closureMap edgeLabel univ h).vertexOf (⟨0, mem_univ _⟩, false)) = 2 := by
  have hd := isLabelledTreeMap_singleEdge.dist_closureMap_true_false h (d₀ := 0)
    (by rw [edgeLabel_def]; decide)
  have h₀ := hd 0
  have h₁ := hd 1
  rw [show edgeLabel 0 = 0 by rw [edgeLabel_def]; rfl] at h₀ h₁
  rw [show edgeLabel 1 = 1 by rw [edgeLabel_def]; rfl] at h₁
  omega

/-- The label `0` at the root and at the child. -/
def flatEdgeLabel : Fin 2 → ℤ := fun _ ↦ 0

/-- All labels of `flatEdgeLabel` are `0`. -/
theorem flatEdgeLabel_apply (d : Fin 2) : flatEdgeLabel d = 0 := (rfl)

/-- The labels `0` at both ends make the single edge a labelled tree map. -/
theorem isLabelledTreeMap_singleEdge_flat : singleEdge.IsLabelledTreeMap flatEdgeLabel 0 where
  isTree := isTree_singleEdge
  apply_σ _ := by simp only [flatEdgeLabel_apply]
  abs_apply_α_sub_le_one _ := by simp only [flatEdgeLabel_apply, sub_self, abs_zero, zero_le_one]
  apply_root := flatEdgeLabel_apply 0

-- Both vertices are at distance `1` from the extra vertex.
example (h : Bijective (singleEdge.closureRotation flatEdgeLabel univ)) (d : Fin 2) :
    (singleEdge.closureMap flatEdgeLabel univ h).graph.dist
      ((singleEdge.closureMap flatEdgeLabel univ h).vertexOf (⟨d, mem_univ _⟩, true))
      ((singleEdge.closureMap flatEdgeLabel univ h).vertexOf (⟨0, mem_univ _⟩, false)) = 1 := by
  have hd := isLabelledTreeMap_singleEdge_flat.dist_closureMap_true_false h (d₀ := 0)
    (fun _ ↦ by simp only [flatEdgeLabel_apply, le_refl]) d
  rw [flatEdgeLabel_apply, flatEdgeLabel_apply] at hd
  omega

end TauCeti.Examples.SuccessorClosure
