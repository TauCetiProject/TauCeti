/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-!
# Matrices whose differences from the identity have complementary supports

Let `A` and `B` be square matrices over a ring. If at every index `k` the column `k` of `A` is
that of the identity matrix, or the row `k` of `B` is, then `(A - 1) * (B - 1) = 0`: each term of
the product passes through an index `k` at which one of the two factors vanishes. When at every
index `k` both the row and the column `k` of `A`, or both those of `B`, are those of the identity
matrix, this holds in both orders, and `A` and `B` commute, since both `A * B` and `B * A` are
`A + B - 1`. This is how a matrix acting on some coordinates is seen to commute with a matrix
fixing those coordinates and preserving their complement, such as an element of a Weyl group with
an element of a Levi subgroup.

## Main results

* `Matrix.sub_one_mul_sub_one_eq_zero_of_forall`: `(A - 1) * (B - 1) = 0` when at every index the
  column of `A` or the row of `B` is that of `1`.
* `Matrix.mul_comm_of_forall_apply_eq_one_apply`: `A * B = B * A` when at every index the row and
  the column of `A`, or those of `B`, are those of `1`.
-/

public section

namespace Matrix

variable {m R : Type*} [Fintype m] [DecidableEq m] [NonAssocRing R] {A B : Matrix m m R}

/-- If at every index `k` the column `k` of `A` or the row `k` of `B` is that of the identity
matrix, then `(A - 1) * (B - 1) = 0`. -/
theorem sub_one_mul_sub_one_eq_zero_of_forall
    (h : ∀ k, (∀ i, A i k = (1 : Matrix m m R) i k) ∨ ∀ j, B k j = (1 : Matrix m m R) k j) :
    (A - 1) * (B - 1) = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases h k with h | h
  · rw [Matrix.sub_apply A, h i, sub_self, zero_mul]
  · rw [Matrix.sub_apply B, h j, sub_self, mul_zero]

/-- **Commuting matrices with complementary supports.** Two matrices commute when, at each index
`k`, the row and the column `k` of one of them are those of the identity matrix: then
`(A - 1) * (B - 1) = 0 = (B - 1) * (A - 1)`, and both `A * B` and `B * A` are `A + B - 1`. -/
theorem mul_comm_of_forall_apply_eq_one_apply
    (h : ∀ k, ((∀ i, A i k = (1 : Matrix m m R) i k) ∧ ∀ j, A k j = (1 : Matrix m m R) k j) ∨
      ((∀ i, B i k = (1 : Matrix m m R) i k) ∧ ∀ j, B k j = (1 : Matrix m m R) k j)) :
    A * B = B * A := by
  calc A * B = (A - 1) * (B - 1) + (A + B - 1) := by
        simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
        abel
    _ = (B - 1) * (A - 1) + (A + B - 1) := by
        rw [sub_one_mul_sub_one_eq_zero_of_forall fun k ↦ (h k).imp And.left And.right,
          sub_one_mul_sub_one_eq_zero_of_forall fun k ↦ (h k).symm.imp And.left And.right]
    _ = B * A := by
        simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
        abel

end Matrix
