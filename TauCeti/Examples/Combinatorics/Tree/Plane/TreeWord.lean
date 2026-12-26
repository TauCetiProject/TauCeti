/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.TreeWord

/-!
# Examples of tree words and of their circular decoding

* `[2, 0, 0]` is a tree word. `[0, 2, 0]` has the same height `-1`, but it is not a product of tree
  words, since its prefix `[0]` already has height `-1`.
* `[1, 0, 2, 0, 0, 0]` is the product of the tree words `[1, 0]`, `[2, 0, 0]` and `[0]`. Its path
  first reaches `-1, -2, -3` at the times `2, 5, 6`, the ends of the factors. Cutting at the last
  visit to `-1`, at time `4`, would give `[1, 0, 2, 0]`, which is not a tree word.
* `[2, 0]` has height `0` and is not a product of tree words, while the empty word is one, although
  it is not a tree word.
* `[1, 0, 0]` is the product of `[1, 0]` and `[0]`. Its rotation by `2`, the boundary of the two
  factors, is a product of tree words, and its rotation by `1` is not.
* Both `uv` and `vu` must be products of tree words to conclude that `u` is one: `[1] ++ [0]` is a
  tree word, and `[1]` is not a product of tree words.
-/

public section

open scoped Computability

namespace TauCeti.Examples.TreeWord

example : [2, 0, 0] ∈ treeWords := by simp

example : ([0, 2, 0] : List ℕ).wordHeight = -1 := by simp

example : [0, 2, 0] ∉ treeWords∗ := fun h ↦ by
  simpa using mem_kstar_treeWords_iff_forall_lt.1 h 1 (by simp)

example : (List.range 7).map ([1, 0, 2, 0, 0, 0] : List ℕ).lukasiewiczPath =
    [0, 0, -1, 0, -1, -2, -3] := by
  simp [List.range_succ]

example : (∀ b ∈ [[1, 0], [2, 0, 0], [0]], b ∈ treeWords) ∧
    [[1, 0], [2, 0, 0], [0]].flatten = [1, 0, 2, 0, 0, 0] := by
  simp

example : ([1, 0, 2, 0] : List ℕ).wordHeight = -1 ∧ [1, 0, 2, 0] ∉ treeWords := by
  simp

example : [2, 0] ∉ treeWords∗ := fun h ↦ by
  simpa using mem_kstar_treeWords_iff_forall_lt.1 h 0 (by simp)

example : [] ∈ treeWords∗ ∧ [] ∉ treeWords :=
  ⟨Language.nil_mem_kstar _, by simp⟩

example : [1, 0, 0].rotate 2 = [[0], [1, 0]].flatten ∧ [1, 0, 0].rotate 2 ∈ treeWords∗ :=
  ⟨rfl, Language.join_mem_kstar (L := [[0], [1, 0]]) (by simp)⟩

example : [1, 0, 0].rotate 1 ∉ treeWords∗ := fun h ↦ by
  simpa using mem_kstar_treeWords_iff_forall_lt.1 h 2 (by simp)

example : [1] ++ [0] ∈ treeWords∗ ∧ [1] ∉ treeWords∗ :=
  ⟨Language.join_mem_kstar (L := [[1, 0]]) (by simp), fun h ↦ by
    simpa using mem_kstar_treeWords_iff_forall_lt.1 h 0 (by simp)⟩

end TauCeti.Examples.TreeWord
