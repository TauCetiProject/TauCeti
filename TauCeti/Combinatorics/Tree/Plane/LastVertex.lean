/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.HeightFunction
public import TauCeti.Combinatorics.Tree.Plane.Mirror

/-!
# The last vertex of a plane tree

The last vertex of a plane tree in depth-first order is the end of its rightmost branch: from the
root, go to the last child until a leaf is reached. In the mirror image this branch is the leftmost
one, whose vertices have the Ulam–Harris addresses `[1, …, 1]`. So the last vertex of `t`, which has
`n` vertices, has depth at least `m` exactly when the word of `m` letters `1` is a vertex of the
mirror image of `t`. This turns the last term `H_{n - 1}` of the height function into a property of
the vertices near the root.

## Main statements

* `TauCeti.PlaneTree.le_heights_getD_size_sub_one_iff`: the depth of the last vertex, read off the
  mirror image.
-/

public section

namespace TauCeti.PlaneTree

variable {α : Type*}

/-- The last vertex of `t` in depth-first order has depth at least `m` exactly when the leftmost
branch of the mirror image of `t` has a vertex at depth `m`. -/
theorem le_heights_getD_size_sub_one_iff {t : PlaneTree α} {m : ℕ} :
    m ≤ t.heights.getD (t.size - 1) 0 ↔ List.replicate m 1 ∈ t.mirror.vertices := by
  rw [← length_heights, List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?]
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    obtain ⟨a, ts⟩ := t
    obtain rfl | ⟨ts, s, rfl⟩ := List.eq_nil_or_concat' ts
    · simp
    · obtain ⟨h, hh⟩ : ∃ h, s.heights.getLast? = some h :=
        Option.isSome_iff_exists.1 (by cases s; simp [List.getLast?_cons])
      rw [List.replicate_succ, mirror_node, PlaneForest.mirror_append, PlaneForest.mirror_cons,
        PlaneForest.mirror_nil, List.nil_append, List.singleton_append,
        one_cons_mem_vertices_node_cons, ← ih]
      simp [List.getLast?_cons, hh]

end TauCeti.PlaneTree
