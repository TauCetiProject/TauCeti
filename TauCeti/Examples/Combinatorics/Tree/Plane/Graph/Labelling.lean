/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Graph.Labelling
import TauCeti.Combinatorics.SimpleGraph.Prufer

/-!
# Examples: labelled plane trees over a rooted labelled tree

Worked cases on three vertices. The nine rooted trees on `{0, 1, 2}` are the three cherries, whose
root has two children, and the six paths rooted at an end. A cherry comes from two labelled plane
trees, and a path rooted at an end from one.
-/

public section

open scoped Nat

namespace TauCeti.Examples.PlaneTreeLabelling

-- There are nine rooted trees on three vertices.
example : Nat.card {x : Fin 3 × SimpleGraph (Fin 3) // x.2.IsTree} = 9 := by
  rw [SimpleGraph.card_prod_isTree, Nat.card_fin]
  norm_num

/-- The parent map of the cherry on `{0, 1, 2}` with root `0`: the parent of `1` and `2` is `0`. -/
abbrev cherryParent : Fin 3 → Fin 3 := ![0, 0, 0]

/-- The parent map of the path `0 - 1 - 2` rooted at its end `0`. -/
abbrev pathParent : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The parent map of the cherry leads to the root `0`. -/
theorem isArborescence_cherryParent : IsArborescence 0 cherryParent := by decide

/-- The parent map of the path leads to the root `0`. -/
theorem isArborescence_pathParent : IsArborescence 0 pathParent := by decide

/-- The numbers of children in the cherry are `2, 0, 0`, with product of factorials `2`. -/
theorem prod_factorial_childCount_cherry :
    ∏ v, ((parentGraph 0 cherryParent).childCount 0 v)! = 2 := by
  simp_rw [isArborescence_cherryParent.childCount_parentGraph, Nat.card_eq_fintype_card]
  decide

/-- The numbers of children in the path are `1, 1, 0`, with product of factorials `1`. -/
theorem prod_factorial_childCount_path :
    ∏ v, ((parentGraph 0 pathParent).childCount 0 v)! = 1 := by
  simp_rw [isArborescence_pathParent.childCount_parentGraph, Nat.card_eq_fintype_card]
  decide

-- The cherry comes from two labelled plane trees, one for each order of the children of the root.
example : Nat.card {x : Σ t : PlaneTree Unit, TreeVertex t ≃ Fin 3 //
    x.2 default = 0 ∧ x.1.graph.map x.2 = parentGraph 0 cherryParent} = 2 := by
  rw [isArborescence_cherryParent.isTree_parentGraph.natCard_planeTree_labelling,
    prod_factorial_childCount_cherry]

-- The path rooted at an end comes from one labelled plane tree.
example : Nat.card {x : Σ t : PlaneTree Unit, TreeVertex t ≃ Fin 3 //
    x.2 default = 0 ∧ x.1.graph.map x.2 = parentGraph 0 pathParent} = 1 := by
  rw [isArborescence_pathParent.isTree_parentGraph.natCard_planeTree_labelling,
    prod_factorial_childCount_path]

end TauCeti.Examples.PlaneTreeLabelling
