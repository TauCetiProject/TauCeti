/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

/-!
# The number of leaves of a plane tree

The leaves of a plane tree are its vertices without children. They are the letters `0` of the
depth-first word of the tree, and the internal vertices are the other letters.

## Main definitions

* `TauCeti.PlaneTree.leafCount`: the number of leaves of a plane tree.

## Main results

* `TauCeti.PlaneTree.leafCount_node_of_ne_nil`: the leaves of a tree whose root has children are
  those of the subtrees of the children.
* `TauCeti.PlaneTree.leafCount_pos` and `TauCeti.PlaneTree.leafCount_le_size`: a plane tree with `n`
  vertices has at least `1` and at most `n` leaves.
* `TauCeti.PlaneTree.countP_ne_zero_degrees_add_leafCount`: the internal vertices and the leaves
  together are all the vertices.
-/

public section

namespace TauCeti.PlaneTree

variable {α : Type*}

/-- The number of leaves of a plane tree: the number of its vertices without children. -/
def leafCount (t : PlaneTree α) : ℕ :=
  t.degrees.count 0

/-- The leaves of a tree are the letters `0` of its depth-first word. -/
theorem leafCount_def (t : PlaneTree α) : t.leafCount = t.degrees.count 0 := by
  rw [leafCount]

/-- The leaves of a forest are the letters `0` of its depth-first word. -/
theorem _root_.TauCeti.PlaneForest.count_zero_degrees_eq_sum (f : PlaneForest α) :
    (PlaneForest.degrees f).count 0 = (f.map leafCount).sum := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih, leafCount_def]

@[simp] theorem leafCount_leaf (a : α) : (leaf a).leafCount = 1 := by
  simp [leafCount_def]

/-- The leaves of a tree whose root has children are those of the subtrees of the children. -/
@[simp] theorem leafCount_node_of_ne_nil (a : α) {ts : PlaneForest α} (h : ts ≠ []) :
    (node a ts).leafCount = (ts.map leafCount).sum := by
  rw [leafCount_def, degrees_node, List.count_cons_of_ne (by simpa using h),
    PlaneForest.count_zero_degrees_eq_sum]

/-- Putting a chain of `n` vertices with one child each above a tree does not change its number of
leaves. -/
@[simp] theorem leafCount_iterate_node_singleton (a : α) (t : PlaneTree α) (n : ℕ) :
    ((fun t ↦ node a [t])^[n] t).leafCount = t.leafCount := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- Every plane tree has a leaf. -/
theorem leafCount_pos (t : PlaneTree α) : 0 < t.leafCount := by
  rw [leafCount_def, List.count_pos_iff, ← t.isForestCode_degrees.dropLast_append_zero]
  simp

theorem leafCount_le_size (t : PlaneTree α) : t.leafCount ≤ t.size := by
  rw [leafCount_def, ← length_degrees]
  exact List.count_le_length

/-- The internal vertices of a tree with `n` vertices and `m` leaves are `n - m` in number. -/
theorem countP_ne_zero_degrees_add_leafCount (t : PlaneTree α) :
    t.degrees.countP (· ≠ 0) + t.leafCount = t.size := by
  rw [leafCount_def, ← length_degrees, List.length_eq_countP_add_countP (· ≠ 0), List.count]
  simp [beq_eq_decide]

end TauCeti.PlaneTree
