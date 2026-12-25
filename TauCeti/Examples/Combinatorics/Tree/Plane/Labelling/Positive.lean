/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Labelling.Positive

/-!
# Examples of counts of labelled plane trees with positive labels

The recursion `TauCeti.positiveLabelCount_succ_succ` computes the number of labelled plane trees
with a given number of edges whose labels are positive when the root has label `i`.

With one edge and root label `1`, the child has label `1` or `2`; with root label `2` it has label
`1`, `2` or `3`. With two edges and root labels `1`, `2`, `3` the counts are `9`, `17`, `18`. There
are `18` labelled trees with two edges, and exactly one of them reaches the label `0` from the root
label `2`: the path with two decreasing steps.

With root label `1` the counts for `1, 2, 3, 4` edges are `2, 9, 54, 378`, the numbers of rooted
planar maps with as many edges in Tutte's *A census of planar maps*, p. 254.
-/

public section

open Finset

namespace TauCeti.Examples.PositiveLabelCount

-- The label `0` is not positive, even for the tree with one vertex.
example : positiveLabelCount 0 0 = 0 := by simp

example : positiveLabelCount 1 1 = 2 ∧ positiveLabelCount 2 1 = 3 := by
  simp [positiveLabelCount_succ_succ]

example : positiveLabelCount 1 2 = 9 ∧ positiveLabelCount 2 2 = 17 ∧
    positiveLabelCount 3 2 = 18 := by
  simp [positiveLabelCount_succ_succ, Nat.antidiagonal_succ]

-- From the root label `3` on, all labelled trees with two edges are counted.
example : positiveLabelCount 3 2 = Nat.card (LabelledTree 2) := by
  rw [positiveLabelCount_eq_of_lt (by decide), natCard_labelledTree]

-- The well-labelled trees with `1, 2, 3, 4` edges.
example : Nat.card (WellLabelledTree 1) = 2 ∧ Nat.card (WellLabelledTree 2) = 9 ∧
    Nat.card (WellLabelledTree 3) = 54 ∧ Nat.card (WellLabelledTree 4) = 378 := by
  simp [← positiveLabelCount_one_left, positiveLabelCount_succ_succ, Nat.antidiagonal_succ]

end TauCeti.Examples.PositiveLabelCount
