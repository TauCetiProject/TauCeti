/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent.Alternating
public import TauCeti.Combinatorics.Enumerative.IncreasingTree.Binary
public import TauCeti.Combinatorics.Enumerative.Zigzag
public import TauCeti.Data.Tree.Subtrees
import TauCeti.Combinatorics.Enumerative.Descent.Andre
import TauCeti.Combinatorics.Enumerative.ListStatistics
import TauCeti.Data.List.AppendCons
import TauCeti.Data.List.InductionOnMin

/-!
# The children in the increasing binary tree of a word, and complete increasing trees

The vertices of the binary tree `T(l)` of a word `l`, in symmetric order, are the letters of `l`.
Which children a vertex has depends only on the neighbors of its letter in `l`: the vertex has a
left child exactly when there is a letter immediately before it and that letter is larger, and a
right child exactly when there is a letter immediately after it and that letter is at least as
large. For a word with distinct letters, extended by a letter
smaller than all others at both ends, this gives the following table.

| letter `y` in the word `… x y z …` | children of the vertex `y` |
|---|---|
| double rise, `x < y < z` | only a right child |
| double fall, `x > y > z` | only a left child |
| valley, `x > y < z` | two children |
| peak, `x < y > z` | no child |

So the tree of a word of odd length is complete, meaning that every vertex has no child or two
children, exactly when the word is alternating. For odd `n` the complete increasing binary trees
labeled by `Fin n` are therefore as many as the alternating permutations of `Fin n`, and by André's
theorem their number is the Euler zigzag number `E_n`.

## Main results

* `List.left_getElem_inorderSubtrees_increasingTree_eq_nil_iff`,
  `List.right_getElem_inorderSubtrees_increasingTree_eq_nil_iff`: when the vertex of `T(l)` at a
  given position has no left child, and no right child.
* `List.left_getElem_inorderSubtrees_increasingTree_ofFn_eq_nil_iff`,
  `List.right_getElem_inorderSubtrees_increasingTree_ofFn_eq_nil_iff`: the same for words given as
  functions, such as permutations.
* `List.isComplete_increasingTree_iff`, `List.isComplete_increasingTree_ofFn_iff`: the tree of a
  word of odd length is complete exactly when the word is alternating.
* `TauCeti.ncard_increasingBinaryTrees_isComplete`: for odd `n` there are as many complete
  increasing binary trees labeled by `Fin n` as alternating permutations of `Fin n`.
* `TauCeti.ncard_increasingBinaryTrees_isComplete_eq_zigzag`: their number is the zigzag number
  `E_n`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.5, p. 52, and
  Proposition 1.5.3 (c).
* The statements follow `childPattern_minTree_getD`, `childPattern_minTree`,
  `isComplete_minTree_permWord_iff` and `ncard_complete_increasingBinaryTree` in
  `EnumerativeCombinatorics/Permutation/IncreasingTree.lean` of AxiomMath/EnumerativeCombinatorics
  by Colin Defant (Apache-2.0), commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, and the proofs of
  the first and third follow theirs. There the letters are distinct natural numbers and a vertex is
  found by its label; here a vertex is found by its position, which also allows repeated letters.
-/

public section

open Finset TauCeti

namespace List

open BinaryTree

variable {α : Type*} [LinearOrder α]

/-- The children of the vertex at position `i` of `T(l)`, on both sides at once. -/
private theorem children_getElem_inorderSubtrees_increasingTree (l : List α) {i : ℕ}
    (hi : i < l.increasingTree.inorderSubtrees.length) (hi' : i < l.length) :
    (l.increasingTree.inorderSubtrees[i].left = .nil ↔ l[i - 1] ≤ l[i]) ∧
      (l.increasingTree.inorderSubtrees[i].right = .nil ↔
        ∀ h : i + 1 < l.length, l[i + 1] < l[i]) := by
  induction l using induction_on_min generalizing i with
  | nil => simp at hi'
  | append_cons u m v hu hv ihu ihv =>
    have hlen : (u ++ m :: v).length = u.length + v.length + 1 := by simp [Nat.add_assoc]
    simp only [increasingTree_append_cons hu hv, inorderSubtrees_node]
    rcases lt_trichotomy i u.length with h | rfl | h
    · -- A letter of `u`. If it is the last one, then the next letter `m` is smaller.
      rw [getElem_append_left (by simpa using h), (ihu _ h).1, (ihu _ h).2,
        getElem_append_left (by omega), getElem_append_left h]
      refine ⟨Iff.rfl, ?_⟩
      rcases Nat.lt_or_ge (i + 1) u.length with h' | h'
      · simp only [h', getElem_append_left h', hlen, forall_true_left]
        exact ⟨fun h _ ↦ h, fun h ↦ h (by omega)⟩
      · have : i + 1 = u.length := by omega
        simp [this, hu]
    · -- The root `m`.
      rw [getElem_of_append rfl (by simp), left, right, increasingTree_eq_nil_iff,
        increasingTree_eq_nil_iff]
      constructor
      · rcases u.eq_nil_or_concat' with rfl | ⟨u, b, rfl⟩
        · simp
        · simpa using hu b (by simp)
      · cases v with
        | nil => simp
        | cons b v => simpa [getElem_append_right] using hv b (by simp)
    · -- A letter of `v`. If it is the first one, then the letter `m` before it is at most as large.
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      have hk : k < v.length := by omega
      have hget (j : ℕ) (hj : j < v.length) :
          (u ++ m :: v)[u.length + j + 1]'(by omega) = v[j] :=
        getElem_append_cons_add_succ u v m rfl hj
      rw [getElem_append_cons_add_succ _ _ _ (j := k) (by simp) (by simpa), (ihv _ hk).1,
        (ihv _ hk).2, hget k hk]
      constructor
      · cases k with
        | zero => simp [hv]
        | succ k => simp only [Nat.add_sub_cancel, ← Nat.add_assoc, hget k (by omega)]
      · exact ⟨fun h h' ↦ (hget (k + 1) (by omega)).trans_lt (h _),
          fun h h' ↦ (hget (k + 1) h').symm.trans_lt (h (by omega))⟩

/-- **Left children in `T(l)`**: the vertex at position `i` of the tree of a word has no left child
exactly when the letter before it is at most as large. For `i = 0` there is no letter before it, and
the condition holds because `0 - 1 = 0`. -/
theorem left_getElem_inorderSubtrees_increasingTree_eq_nil_iff (l : List α) {i : ℕ}
    (hi : i < l.increasingTree.inorderSubtrees.length) :
    l.increasingTree.inorderSubtrees[i].left = .nil ↔
      l[i - 1]'(by simp at hi; omega) ≤ l[i]'(by simpa using hi) :=
  (children_getElem_inorderSubtrees_increasingTree l hi (by simpa using hi)).1

/-- **Right children in `T(l)`**: the vertex at position `i` of the tree of a word has no right
child exactly when its letter is the last one or the next letter is smaller. -/
theorem right_getElem_inorderSubtrees_increasingTree_eq_nil_iff (l : List α) {i : ℕ}
    (hi : i < l.increasingTree.inorderSubtrees.length) :
    l.increasingTree.inorderSubtrees[i].right = .nil ↔
      ∀ h : i + 1 < l.length, l[i + 1] < l[i] :=
  (children_getElem_inorderSubtrees_increasingTree l hi (by simpa using hi)).2

/-- The vertex `u i` in the tree of the word `u 0, …, u (n - 1)` has no left child exactly when
the letter before `u i`, if there is one, is at most as large. -/
theorem left_getElem_inorderSubtrees_increasingTree_ofFn_eq_nil_iff {n : ℕ} (u : Fin n → α)
    (i : Fin n) :
    ((ofFn u).increasingTree.inorderSubtrees[(i : ℕ)]'(by simp)).left = .nil ↔
      ∀ j : Fin n, (j : ℕ) + 1 = i → u j ≤ u i := by
  rw [left_getElem_inorderSubtrees_increasingTree_eq_nil_iff]
  simp only [List.getElem_ofFn]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · have hj' : (⟨i - 1, by omega⟩ : Fin n) = j := Fin.ext (Nat.sub_eq_of_eq_add hj.symm)
    rwa [hj', Fin.eta] at h
  · rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · simp [hi]
    · exact h ⟨i - 1, by omega⟩ (Nat.sub_add_cancel hi)

/-- The vertex `u i` in the tree of the word `u 0, …, u (n - 1)` has no right child exactly when
the letter after `u i`, if there is one, is smaller. -/
theorem right_getElem_inorderSubtrees_increasingTree_ofFn_eq_nil_iff {n : ℕ} (u : Fin n → α)
    (i : Fin n) :
    ((ofFn u).increasingTree.inorderSubtrees[(i : ℕ)]'(by simp)).right = .nil ↔
      ∀ j : Fin n, (j : ℕ) = i + 1 → u j < u i := by
  rw [right_getElem_inorderSubtrees_increasingTree_eq_nil_iff]
  simp [Fin.forall_iff]

/-- **Alternating words have complete trees**: the tree `T(l)` of a word `l` of odd length is
complete exactly when `l` is alternating. The tree of a nonempty word of even length is never
complete, by `BinaryTree.IsComplete.odd_numNodes`. -/
theorem isComplete_increasingTree_iff {l : List α} (hl : Odd l.length) :
    l.increasingTree.IsComplete ↔ IsAlternating l.get := by
  have key : l.increasingTree.IsComplete ↔ ∀ i (hi : i < l.length),
      l[i - 1] ≤ l[i] ↔ ∀ h : i + 1 < l.length, l[i + 1] < l[i] := by
    simp only [isComplete_def, forall_mem_iff_getElem,
      left_getElem_inorderSubtrees_increasingTree_eq_nil_iff,
      right_getElem_inorderSubtrees_increasingTree_eq_nil_iff, length_inorderSubtrees,
      numNodes_increasingTree]
  rw [key, isAlternating_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · -- Descents and ascents take turns, starting with a descent at the position `0`.
    induction i with
    | zero => simpa [hi] using h 0 (by omega)
    | succ i ih =>
      have := h (i + 1) (by omega)
      grind
  · cases i with
    | zero => simpa using h 0
    | succ i =>
      have := h i hi
      grind

/-- The tree of a word `u 0, …, u (n - 1)` of odd length is complete exactly when `u` is
alternating. -/
theorem isComplete_increasingTree_ofFn_iff {n : ℕ} (hn : Odd n) {u : Fin n → α} :
    (ofFn u).increasingTree.IsComplete ↔ IsAlternating u := by
  rw [isComplete_increasingTree_iff (by simpa), isAlternating_def, isAlternating_def,
    descentSet_get_ofFn, length_ofFn]

end List

namespace TauCeti

/-- For odd `n`, the complete increasing binary trees labeled by `Fin n` are as many as the
alternating permutations of `Fin n`. -/
theorem ncard_increasingBinaryTrees_isComplete {n : ℕ} (hn : Odd n) :
    {t ∈ increasingBinaryTrees n | t.IsComplete}.ncard =
      #{σ : Equiv.Perm (Fin n) | IsAlternating σ} := by
  classical
  simp only [ncard_sep_increasingBinaryTrees, List.isComplete_increasingTree_ofFn_iff hn]

/-- For odd `n`, the complete increasing binary trees labeled by `Fin n`, those in which every
vertex has no child or two children, are counted by the zigzag number `E_n`. For even `n ≥ 2` there
are none, by `BinaryTree.IsComplete.odd_numNodes`. -/
theorem ncard_increasingBinaryTrees_isComplete_eq_zigzag {n : ℕ} (hn : Odd n) :
    {t ∈ increasingBinaryTrees n | t.IsComplete}.ncard = zigzag n := by
  rw [ncard_increasingBinaryTrees_isComplete hn, card_filter_isAlternating_eq_zigzag]

end TauCeti
