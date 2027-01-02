/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.WellFounded

/-!
# Inverses of block-unitriangular matrices over noncommutative rings

Let `N` be a square matrix over a ring, not necessarily commutative, and `b` a ranking of its
indices in a linear order, such that `N i j` is the Kronecker symbol whenever `b i ≤ b j`. Then `N`
is a unit (`Matrix.isUnit_of_apply_eq_one_of_le`). This file shows that its inverse has the same
property (`Matrix.apply_eq_one_of_mul_eq_one_of_le`). Over a commutative ring this is
`Matrix.BlockUnitriangular.inv`, up to reversing the order.

Matrices of this kind over a differential graded algebra compare twisted complexes filtered by the
ranking, such as Floer complexes filtered by the action. That the inverse is again unitriangular
means that the comparison is an isomorphism of filtered complexes.
-/

public section

namespace Matrix

/-- **A right inverse of a block-unitriangular matrix is block unitriangular.** If `N i j` is the
Kronecker symbol whenever `b i ≤ b j`, for a ranking `b` of the indices, and `N * N' = 1`, then
`N' i j` is the Kronecker symbol whenever `b i ≤ b j`. Neither commutativity of the entries nor
injectivity of `b` is needed. -/
theorem apply_eq_one_of_mul_eq_one_of_le {m T α : Type*} [Fintype m] [DecidableEq m] [Ring T]
    [LinearOrder α] (b : m → α) {N N' : Matrix m m T}
    (hN : ∀ i j, b i ≤ b j → N i j = (1 : Matrix m m T) i j) (h : N * N' = 1) (i j : m)
    (hij : b i ≤ b j) : N' i j = (1 : Matrix m m T) i j := by
  have hwf : WellFounded fun k l : m ↦ b k < b l := Finite.wellFounded_of_trans_of_irrefl _
  induction i using hwf.induction with
  | _ i ih =>
    -- `N' = 1 - (N - 1) N'`, and `(N - 1) i k` vanishes unless `b k < b i`; for such `k` the
    -- entry `N' k j` is that of the identity matrix, hence zero, by induction.
    have hzero : ((N - 1) * N') i j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases le_or_gt (b i) (b k) with hik | hki
      · rw [Matrix.sub_apply, hN i k hik, sub_self, zero_mul]
      · rw [ih k hki (hki.le.trans hij), Matrix.one_apply_ne, mul_zero]
        rintro rfl
        exact (hki.trans_le hij).false
    rw [Matrix.sub_mul, h, Matrix.one_mul, Matrix.sub_apply, sub_eq_zero] at hzero
    exact hzero.symm

end Matrix
