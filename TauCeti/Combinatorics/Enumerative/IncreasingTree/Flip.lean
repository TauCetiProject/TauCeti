/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncreasingTree.Binary
public import TauCeti.Data.Tree.Flip

/-!
# Flips of increasing binary trees

A flip exchanges the two subtrees of a vertex of a binary tree. It carries increasing trees to
increasing trees, so it acts on the increasing binary trees in which each element of `Fin n` labels
exactly one vertex. Two of these trees are flip equivalent exactly when they have the same pairs of
a parent and a child, that is, when they become equal once left and right children are no longer
distinguished.

## Main results

* `BinaryTree.isIncreasing_flip`: flips preserve increasing trees.
* `BinaryTree.FlipEquiv.mem_increasingBinaryTrees_iff`: the set `TauCeti.increasingBinaryTrees n` is
  a union of classes of flip equivalent trees.
* `TauCeti.flipEquiv_iff_of_mem_increasingBinaryTrees`: flip equivalence of the trees in
  `TauCeti.increasingBinaryTrees n` is equality of their pairs of a parent and a child.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.2, pp. 56–57.
* The statements follow `isIncreasing_flipAt`, `isIncreasingBinaryTree_flipAt`, `parentFun_flipAt`
  and `quot_mk_eq_of_parentFun_eq` in
  `EnumerativeCombinatorics/Permutation/FlipEquivalence.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. There the last two are about
  the parent function of a tree labeled by `1, …, n`.
-/

public section

namespace BinaryTree

variable {α : Type*} [LT α] [DecidableEq α]

/-- A flip of a tree is increasing exactly when the tree is. -/
@[simp]
theorem isIncreasing_flip {S : Finset α} {t : BinaryTree α} :
    (t.flip S).IsIncreasing ↔ t.IsIncreasing := by
  induction t with
  | nil => simp
  | node a l r hl hr =>
    rw [flip_node]
    split_ifs <;> simp only [isIncreasing_node, mem_inorder_flip, hl, hr]
    tauto

/-- Of two flip equivalent trees, one is increasing exactly when the other is. -/
theorem FlipEquiv.isIncreasing_iff {s t : BinaryTree α} (h : s.FlipEquiv t) :
    s.IsIncreasing ↔ t.IsIncreasing := by
  obtain ⟨S, rfl⟩ := flipEquiv_def.1 h
  exact isIncreasing_flip.symm

/-- Of two flip equivalent trees labeled by `Fin n`, one is an increasing binary tree in which each
element of `Fin n` labels exactly one vertex exactly when the other is. -/
theorem FlipEquiv.mem_increasingBinaryTrees_iff {n : ℕ} {s t : BinaryTree (Fin n)}
    (h : s.FlipEquiv t) :
    s ∈ TauCeti.increasingBinaryTrees n ↔ t ∈ TauCeti.increasingBinaryTrees n := by
  rw [TauCeti.mem_increasingBinaryTrees, TauCeti.mem_increasingBinaryTrees, h.isIncreasing_iff,
    h.perm_inorder.congr_left]

end BinaryTree

namespace TauCeti

/-- **Flip classes of increasing binary trees**: two increasing binary trees in which each element
of `Fin n` labels exactly one vertex are flip equivalent exactly when they have the same pairs of a
parent and a child. -/
theorem flipEquiv_iff_of_mem_increasingBinaryTrees {n : ℕ} {s t : BinaryTree (Fin n)}
    (hs : s ∈ increasingBinaryTrees n) (ht : t ∈ increasingBinaryTrees n) :
    s.FlipEquiv t ↔ ∀ a b, s.IsParent a b ↔ t.IsParent a b := by
  rw [BinaryTree.flipEquiv_iff (nodup_inorder_of_mem_increasingBinaryTrees hs)]
  rw [mem_increasingBinaryTrees] at hs ht
  rw [and_iff_right (hs.2.trans ht.2.symm)]

end TauCeti
