/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul

/-!
# Inverses of block-unitriangular matrices over noncommutative rings

Let `N` be a square matrix over a ring, not necessarily commutative, and `b` a ranking of its
indices in a linear order, such that `N i j` is the Kronecker symbol whenever `b i ≤ b j`. Then `N`
is a unit (`Matrix.isUnit_of_apply_eq_one_of_le`). This file shows that its inverse has the same
property (`Matrix.apply_eq_one_of_mul_eq_one_of_le`). Over a commutative ring this is
`Matrix.BlockUnitriangular.inv`, up to reversing the order. Given the right inverse, the argument
uses neither subtraction nor associativity, so it is stated over a non-associative semiring. For
the reversed order and `b` injective, it is the closure under inverses of the upper-unitriangular
group `TauCeti.upperUnitriangularGroup` over an arbitrary ring.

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
theorem apply_eq_one_of_mul_eq_one_of_le {m T α : Type*} [Fintype m] [DecidableEq m]
    [NonAssocSemiring T] [LinearOrder α] (b : m → α) {N N' : Matrix m m T}
    (hN : ∀ i j, b i ≤ b j → N i j = (1 : Matrix m m T) i j) (h : N * N' = 1) (i j : m)
    (hij : b i ≤ b j) : N' i j = (1 : Matrix m m T) i j := by
  have hwf : WellFounded fun k l : m ↦ b k < b l := Finite.wellFounded_of_trans_of_irrefl _
  induction i using hwf.induction with
  | _ i ih =>
    -- In the sum `(N * N') i j`, the entry `N i k` with `k ≠ i` vanishes unless `b k < b i`; for
    -- such `k` the entry `N' k j` is that of the identity matrix, hence zero, by induction.
    rw [← h, Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hki ↦ ?_,
      hN i i le_rfl, Matrix.one_apply_eq, one_mul]
    rcases le_or_gt (b i) (b k) with hik | hlt
    · rw [hN i k hik, Matrix.one_apply_ne hki.symm, zero_mul]
    · rw [ih k hlt (hlt.le.trans hij), Matrix.one_apply_ne, mul_zero]
      rintro rfl
      exact (hlt.trans_le hij).false

end Matrix
