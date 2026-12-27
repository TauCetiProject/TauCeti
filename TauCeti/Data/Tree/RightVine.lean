/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Tree.Basic

/-!
# Right vines and the exponents of leaves

The *right vine* `BinaryTree.rightVine n` is the binary tree without labels with `n + 1` leaves in
which every left child is a leaf. The *right spine* of a binary tree is the path from the root
through right children. The *exponent* of a leaf is the length of the longest path of left edges
that goes up from the leaf without reaching the right spine.

These exponents read off Thompson's group `F`: the element of `F` that maps the leaf intervals of
the right vine with `n + 1` leaves onto those of a tree `T` is `x 0 ^ b₀ * ⋯ * x n ^ bₙ`, where
`b₀, …, bₙ` are the exponents of the leaves of `T`.

## Main definitions

* `BinaryTree.rightVine n`: the right vine with `n + 1` leaves.
* `BinaryTree.leftPathLengths T`: for each leaf of `T`, the length of the longest path of left
  edges going up from it.
* `BinaryTree.leafExponents T`: the exponents of the leaves of `T`.

## Main results

* `BinaryTree.numLeaves_rightVine`: the right vine `rightVine n` has `n + 1` leaves.
* `BinaryTree.leafExponents_rightVine`: every leaf of the right vine has exponent `0`.
* `BinaryTree.getLast_leafExponents`: the last leaf of a tree has exponent `0`.
* `BinaryTree.leafExponents_node_node`: moving the left subtree of a left child to the root, as in
  `(A △ B) △ C ↦ A △ (B △ C)`, lowers the exponent of the first leaf by one and keeps the others.

## References

* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, §2.
* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*), §16.2.
-/

public section

namespace BinaryTree

variable {α : Type*}

/-- The *right vine* with `n + 1` leaves: the binary tree without labels in which every left child
is a leaf. -/
def rightVine : ℕ → BinaryTree Unit
  | 0 => nil
  | n + 1 => nil △ rightVine n

@[simp]
theorem rightVine_zero : rightVine 0 = nil := by
  rw [rightVine]

theorem rightVine_succ (n : ℕ) : rightVine (n + 1) = nil △ rightVine n := by
  rw [rightVine]

/-- The right vine `rightVine n` has `n + 1` leaves. -/
@[simp]
theorem numLeaves_rightVine (n : ℕ) : (rightVine n).numLeaves = n + 1 := by
  induction n with
  | zero => simp [numLeaves]
  | succ n ih => rw [rightVine_succ, numLeaves, ih, numLeaves, Nat.add_comm]

/-- The *left path lengths* of the leaves of a binary tree, from left to right: for each leaf, the
length of the longest path that goes up from the leaf through left children, that is, the number
of times one can pass from a left child to its parent, starting at the leaf. -/
def leftPathLengths : BinaryTree α → List ℕ
  | nil => [0]
  | node _ l r => (leftPathLengths l).modifyHead (· + 1) ++ leftPathLengths r

@[simp]
theorem leftPathLengths_nil : (nil : BinaryTree α).leftPathLengths = [0] := by
  rw [leftPathLengths]

@[simp]
theorem leftPathLengths_node (v : α) (l r : BinaryTree α) :
    (node v l r).leftPathLengths = l.leftPathLengths.modifyHead (· + 1) ++ r.leftPathLengths := by
  rw [leftPathLengths]

/-- There is one left path length for each leaf. -/
@[simp]
theorem length_leftPathLengths (T : BinaryTree α) : T.leftPathLengths.length = T.numLeaves := by
  induction T with
  | nil => simp [numLeaves]
  | node v l r ihl ihr => simp [numLeaves, ihl, ihr]

/-- The list of left path lengths is not empty, since every tree has a leaf. -/
@[simp]
theorem leftPathLengths_ne_nil (T : BinaryTree α) : T.leftPathLengths ≠ [] :=
  List.ne_nil_of_length_pos (T.length_leftPathLengths ▸ T.numLeaves_pos)

/-- The *exponents* of the leaves of a binary tree, from left to right. The exponent of a leaf is
the length of the longest path of left edges that goes up from the leaf without reaching the right
spine, the path from the root through right children. The last leaf, on the right spine, has
exponent `0`. -/
def leafExponents : BinaryTree α → List ℕ
  | nil => [0]
  | node _ l r => leftPathLengths l ++ leafExponents r

@[simp]
theorem leafExponents_nil : (nil : BinaryTree α).leafExponents = [0] := by
  rw [leafExponents]

@[simp]
theorem leafExponents_node (v : α) (l r : BinaryTree α) :
    (node v l r).leafExponents = l.leftPathLengths ++ r.leafExponents := by
  rw [leafExponents]

/-- There is one exponent for each leaf. -/
@[simp]
theorem length_leafExponents (T : BinaryTree α) : T.leafExponents.length = T.numLeaves := by
  induction T with
  | nil => simp [numLeaves]
  | node v l r _ ihr => simp [numLeaves, ihr]

/-- The list of exponents is not empty, since every tree has a leaf. -/
@[simp]
theorem leafExponents_ne_nil (T : BinaryTree α) : T.leafExponents ≠ [] :=
  List.ne_nil_of_length_pos (T.length_leafExponents ▸ T.numLeaves_pos)

/-- The last leaf, on the right spine, has exponent `0`. -/
@[simp]
theorem getLast_leafExponents (T : BinaryTree α) :
    T.leafExponents.getLast T.leafExponents_ne_nil = 0 := by
  induction T with
  | nil => simp
  | node v l r _ ihr => simp [List.getLast_append_of_ne_nil _ r.leafExponents_ne_nil, ihr]

/-- Every leaf of the right vine has exponent `0`. -/
@[simp]
theorem leafExponents_rightVine (n : ℕ) :
    (rightVine n).leafExponents = List.replicate (n + 1) 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [rightVine_succ, ih, List.replicate_succ]

/-- Moving the left subtree of a left child to the root, as in `(A △ B) △ C ↦ A △ (B △ C)`, lowers
the exponent of the first leaf by one and keeps the other exponents. -/
theorem leafExponents_node_node (u v : α) (A B C : BinaryTree α) :
    (node u (node v A B) C).leafExponents =
      (node v A (node u B C)).leafExponents.modifyHead (· + 1) := by
  obtain ⟨a, L, hA⟩ := List.exists_cons_of_ne_nil A.leftPathLengths_ne_nil
  simp [hA]

end BinaryTree
