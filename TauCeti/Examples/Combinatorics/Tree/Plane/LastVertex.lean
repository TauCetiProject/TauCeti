/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Tree.Plane.LastVertex

/-!
# Examples: the last vertex of a plane tree

The depth `H_{n - 1}` of the last vertex of a tree with `n` vertices, in depth-first order, is
positive as soon as `n ≥ 2`, although `H_n = 0` by convention. It can be smaller than the height.
-/

public section

open TauCeti TauCeti.PlaneTree

-- The tree with a single edge: the last vertex has depth `1`.
example : (node () [leaf ()]).heights.getD ((node () [leaf ()]).size - 1) 0 = 1 := by
  simp

-- The last vertex has positive depth exactly when the root has a child.
example (t : PlaneTree Unit) : 1 ≤ t.heights.getD (t.size - 1) 0 ↔ t.children ≠ [] := by
  rw [le_heights_getD_size_sub_one_iff]
  obtain ⟨a, ts⟩ := t
  obtain rfl | ⟨ts, s, rfl⟩ := List.eq_nil_or_concat' ts <;> simp

-- The rightmost branch has length `1`, and the tree has height `2`.
example : (node () [node () [leaf ()], leaf ()]).heights = [0, 1, 2, 1] := by
  simp
