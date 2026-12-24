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
* Unique decoding does not imply very purity: over an alphabet with one letter `a`, the language
  `{aa}` is uniquely decodable, but `a ++ a` can be cut in the middle.
* The empty word has height `0` and is a product of tree words, so the hypothesis `w ≠ []` in
  `TauCeti.exists_rotate_mem_kstar_treeWords_iff` is needed.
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

/-- The language `{aa}` over a one-letter alphabet. -/
def doubleLetter : Language Unit := {[(), ()]}

/-- The only word of `doubleLetter` is `aa`. -/
theorem mem_doubleLetter {b : List Unit} : b ∈ doubleLetter ↔ b = [(), ()] :=
  Iff.rfl

example : InformationTheory.IsUniquelyDecodable doubleLetter ∧ ¬doubleLetter.IsVeryPure := by
  have hflat {L : List (List Unit)} (hL : ∀ b ∈ L, b ∈ doubleLetter) :
      L = List.replicate L.length [(), ()] :=
    List.eq_replicate_length.2 fun b hb ↦ mem_doubleLetter.1 (hL b hb)
  have hlen {L : List (List Unit)} (hL : ∀ b ∈ L, b ∈ doubleLetter) :
      L.flatten.length = L.length * 2 := by
    rw [hflat hL]; simp
  refine ⟨fun L₁ L₂ h₁ h₂ h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg List.length h
    rw [hlen h₁, hlen h₂] at this
    rw [hflat h₁, hflat h₂, Nat.eq_of_mul_eq_mul_right (by decide) this]
  · have hmem : [()] ++ [()] ∈ doubleLetter∗ :=
      Language.join_mem_kstar (L := [[(), ()]]) (by simp [mem_doubleLetter])
    obtain ⟨L, hw, hL⟩ := (h.mem_kstar_of_append_mem hmem hmem).1
    have := hlen hL
    rw [← hw, List.length_singleton] at this
    omega

example : [] ∈ treeWords∗ ∧ ¬([] : List ℕ).wordHeight < 0 :=
  ⟨Language.nil_mem_kstar _, by simp⟩

end TauCeti.Examples.TreeWord
