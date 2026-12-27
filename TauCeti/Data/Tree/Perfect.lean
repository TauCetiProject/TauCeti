/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Tree.Basic

/-!
# Perfect binary trees

The perfect binary tree `BinaryTree.perfect n` of height `n` is the binary tree without labels all
of whose `2 ^ n` leaves have depth `n`.

## Main definitions

* `BinaryTree.perfect n`: the perfect binary tree of height `n`, without labels.

## Main results

* `BinaryTree.numLeaves_perfect`: the perfect tree of height `n` has `2 ^ n` leaves.
* `BinaryTree.height_perfect`: the perfect tree of height `n` has height `n`.
-/

public section

namespace BinaryTree

/-- The perfect binary tree of height `n`: all its `2 ^ n` leaves have depth `n`. -/
def perfect : ℕ → BinaryTree Unit
  | 0 => nil
  | n + 1 => perfect n △ perfect n

@[simp]
theorem perfect_zero : perfect 0 = nil := by
  rw [perfect]

theorem perfect_succ (n : ℕ) : perfect (n + 1) = perfect n △ perfect n := by
  rw [perfect]

/-- The perfect binary tree of height `n` has `2 ^ n` leaves. -/
@[simp]
theorem numLeaves_perfect (n : ℕ) : (perfect n).numLeaves = 2 ^ n := by
  induction n with
  | zero => simp [numLeaves]
  | succ n ih => rw [perfect_succ, numLeaves, ih, Nat.pow_succ, Nat.mul_two]

/-- The perfect binary tree of height `n` has height `n`. -/
@[simp]
theorem height_perfect (n : ℕ) : (perfect n).height = n := by
  induction n with
  | zero => simp [height]
  | succ n ih => rw [perfect_succ, height, ih, Nat.max_self]

end BinaryTree
