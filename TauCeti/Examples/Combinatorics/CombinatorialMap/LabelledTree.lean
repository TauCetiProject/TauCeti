/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LabelledTree
public import TauCeti.Examples.Combinatorics.CombinatorialMap.ContourMap

/-!
# Examples of labelled tree maps

The single edge, rooted at the dart `0`, is a labelled tree map for three choices of the labels:
the root has label `0` and the other dart has label `-1`, `0` or `1`. The path with two edges,
rooted at its middle vertex, shows that the label must be the same at the two darts of the middle
vertex.
-/

public section

namespace TauCeti.Examples.LabelledTree

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.ContourMap

/-- The labels that make the single edge, rooted at `0`, a labelled tree map: the root has label `0`
and the other dart has label `-1`, `0` or `1`. -/
example (L : Fin (2 * 1) → ℤ) :
    (ofFacePerm (finRotate (2 * 1)) (swap 0 1)
      (isPerfectMatching_iff.2 ⟨by decide, by decide⟩)).IsLabelledTreeMap L 0 ↔
        L 0 = 0 ∧ |L 1| ≤ 1 := by
  simp [isLabelledTreeMap_iff, isContourMap_singleEdge.isTree one_ne_zero]
  grind

/-- The labels that make the path with two edges, rooted at its middle vertex, a labelled tree map:
the two darts of the middle vertex have label `0`, and the other two have labels in
`{-1, 0, 1}`. -/
example (L : Fin (2 * 2) → ℤ) :
    cherry.IsLabelledTreeMap L 0 ↔ L 0 = 0 ∧ |L 1| ≤ 1 ∧ L 2 = 0 ∧ |L 3| ≤ 1 := by
  simp [isLabelledTreeMap_iff, isContourMap_cherry.isTree two_ne_zero, Fin.forall_fin_succ,
    swap_apply_def]
  grind

/-- The labels `0, -1, 0, -1` along the walk around the tree whose root has two children, both with
label `-1`. -/
example : cherry.IsLabelledTreeMap ![0, -1, 0, -1] 0 := by
  simp [isLabelledTreeMap_iff, isContourMap_cherry.isTree two_ne_zero, Fin.forall_fin_succ,
    swap_apply_def]

end TauCeti.Examples.LabelledTree
