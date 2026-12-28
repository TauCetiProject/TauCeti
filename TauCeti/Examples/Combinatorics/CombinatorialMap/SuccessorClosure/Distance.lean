/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Mobile
public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Distance
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SuccessorClosure.Successor
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Examples of lower bounds for distances in the closure of labelled corners

* The tree with one edge, root label `0` and child label `1`: in the closed map, the root is at
  distance at least `1` from the extra vertex, and the child at distance at least `2`.
* A root of label `0` with three leaf children of labels `1`, `1`, `-1` in contour order. The path
  between the first two leaves only visits these leaves and the root, so the cactus bound says that
  they are at distance at least `2` in the closed map, although their labels are equal. The least
  label `-1` of the whole tree is not on this path. Using it instead would give the bound `4`, but
  the successors of the two leaves are both corners of the root.
* The closed map of a labelled mobile along its white corners is bipartite.
-/

public section

open Equiv Function Set

namespace TauCeti.Examples.SuccessorClosure

open CombinatorialMap ContourMap SmallMaps

/-! ### One edge -/

-- The extra vertex is that of the arriving end `(0, false)`, since the corner `0` has no successor.
example (h : Bijective (singleEdge.closureRotation edgeLabel univ)) :
    1 ≤ (singleEdge.closureMap edgeLabel univ h).rootDist
        (⟨0, mem_univ _⟩, true) (⟨0, mem_univ _⟩, false) ∧
      2 ≤ (singleEdge.closureMap edgeLabel univ h).rootDist
        (⟨1, mem_univ _⟩, true) (⟨0, mem_univ _⟩, false) := by
  have hT : singleEdge.IsUnitDrop edgeLabel univ :=
    isUnitDrop_univ_iff.2 (by rw [edgeLabel_def]; decide)
  have hℓ : ∀ d ∈ univ, ∀ d' ∈ univ, singleEdge.vertexOf d = singleEdge.vertexOf d' →
      edgeLabel d = edgeLabel d' := by
    simp only [vertexOf_eq_vertexOf_iff, edgeLabel_def]
    decide
  have hφ : univ ⊆ periodicPts singleEdge.facePerm :=
    fun d _ ↦ singleEdge.facePerm.injective.mem_periodicPts d
  constructor
  · simpa [edgeLabel_def] using hT.natAbs_closureLabel_sub_le_rootDist_closureMap hφ hℓ h
      (⟨0, mem_univ _⟩, true) (⟨0, mem_univ _⟩, false)
  · simpa [edgeLabel_def] using hT.natAbs_closureLabel_sub_le_rootDist_closureMap hφ hℓ h
      (⟨1, mem_univ _⟩, true) (⟨0, mem_univ _⟩, false)

/-! ### A root with three leaves -/

/-- The labels `1`, `1`, `-1` of the three leaves in contour order, and `0` at the root. -/
def threeLeavesLabel : Fin (2 * 3) → ℤ := ![0, 1, 0, 1, 0, -1]

/-- The labels of the root with three leaf children, dart by dart. -/
theorem threeLeavesLabel_def : threeLeavesLabel = ![0, 1, 0, 1, 0, -1] := (rfl)

/-- The labels `threeLeavesLabel` make the root with three leaf children a labelled tree map. -/
theorem isLabelledTreeMap_threeLeaves : threeLeaves.IsLabelledTreeMap threeLeavesLabel 0 where
  isTree := isContourMap_threeLeaves.isTree three_ne_zero
  apply_σ := by
    rw [threeLeaves_σ]
    decide
  abs_apply_α_sub_le_one := by
    rw [threeLeaves_α]
    decide
  apply_root := by decide

/-- The root is between the first two leaves. -/
theorem dist_threeLeaves :
    threeLeaves.graph.dist (threeLeaves.vertexOf 1) (threeLeaves.vertexOf 2) +
      threeLeaves.graph.dist (threeLeaves.vertexOf 2) (threeLeaves.vertexOf 3) =
        threeLeaves.graph.dist (threeLeaves.vertexOf 1) (threeLeaves.vertexOf 3) := by
  have hv (d d' : Fin (2 * 3)) : threeLeaves.vertexOf d = threeLeaves.vertexOf d' ↔
      (swap 0 2 * swap 2 4 : Perm (Fin (2 * 3))).SameCycle d d' := by
    rw [vertexOf_eq_vertexOf_iff, threeLeaves_σ]
  have h₁ : threeLeaves.graph.Adj (threeLeaves.vertexOf 1) (threeLeaves.vertexOf 2) := by
    simp only [graph_adj_iff_exists_dart, ne_eq, hv, threeLeaves_α]
    decide
  have h₃ : threeLeaves.graph.Adj (threeLeaves.vertexOf 3) (threeLeaves.vertexOf 2) := by
    simp only [graph_adj_iff_exists_dart, ne_eq, hv, threeLeaves_α]
    decide
  have h₁₃ : threeLeaves.vertexOf 1 ≠ threeLeaves.vertexOf 3 := by
    rw [ne_eq, hv]
    decide
  have hn : ¬ threeLeaves.graph.Adj (threeLeaves.vertexOf 1) (threeLeaves.vertexOf 3) := by
    simp only [graph_adj_iff_exists_dart, ne_eq, hv, threeLeaves_α]
    decide
  rw [SimpleGraph.dist_eq_one_iff_adj.2 h₁, SimpleGraph.dist_eq_one_iff_adj.2 h₃.symm,
    SimpleGraph.dist_eq_two_of_adj_of_not_adj h₁₃ hn h₁ h₃]

-- The first two leaves are at distance at least `2` in the closed map.
example (h : Bijective (threeLeaves.closureRotation threeLeavesLabel univ)) :
    2 ≤ (threeLeaves.closureMap threeLeavesLabel univ h).rootDist
      (⟨1, mem_univ _⟩, true) (⟨3, mem_univ _⟩, true) := by
  simpa [threeLeavesLabel_def] using
    isLabelledTreeMap_threeLeaves.toNat_label_add_sub_le_rootDist_closureMap h dist_threeLeaves

-- Their successors are the next corners of the root.
example : threeLeaves.closureSucc threeLeavesLabel univ 1 = some 2 ∧
    threeLeaves.closureSucc threeLeavesLabel univ 3 = some 4 := by
  have hφ (d : Fin (2 * 3)) : threeLeaves.facePerm d = finRotate (2 * 3) d := by
    rw [isContourMap_threeLeaves.facePerm_eq]
  have h₁ : threeLeaves.facePerm 1 = 2 := (hφ 1).trans (by decide)
  have h₃ : threeLeaves.facePerm 3 = 4 := (hφ 3).trans (by decide)
  constructor
  · rw [closureSucc_eq_some_facePerm (mem_univ _) (by rw [h₁]; decide), h₁]
  · rw [closureSucc_eq_some_facePerm (mem_univ _) (by rw [h₃]; decide), h₃]

/-! ### Labelled mobiles -/

-- The closed map of a labelled mobile along its white corners is bipartite.
example {D : Type*} [Finite D] {T : CombinatorialMap D} {c : D → Bool} {ℓ : D → ℤ} {r : D}
    (hT : T.IsMobileMap c ℓ r) (h : Bijective (T.closureRotation ℓ {d | c d = true})) :
    (T.closureMap ℓ {d | c d = true} h).IsBipartite :=
  hT.isUnitDrop.isBipartite_closureMap (fun d _ ↦ T.facePerm.injective.mem_periodicPts d)
    (fun _ _ _ _ hv ↦ hT.apply_eq_of_vertexOf_eq hv) h

end TauCeti.Examples.SuccessorClosure
