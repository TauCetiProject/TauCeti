/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Diagonal matrices transformed by a unitriangular congruence

The congruence `Nᵀ * diagonal d * N` of a diagonal matrix by an upper unitriangular matrix `N` is
the square-root-free Cholesky form of a symmetric matrix. This file computes its entries and its
determinant, and bounds its diagonal from below by `d`.

## Main results

* `Matrix.transpose_mul_diagonal_mul_apply`: the entries of `Aᵀ * diagonal d * B` are
  `∑ k, A k i * d k * B k j`, for rectangular `A` and `B`.
* `Matrix.IsUpperUnitriangular.le_transpose_mul_diagonal_mul_apply_self`: the `i`-th diagonal entry
  of `Nᵀ * diagonal d * N` is at least `d i` if the earlier entries of `d` are nonnegative.
* `Matrix.IsUpperUnitriangular.det_transpose_mul_diagonal_mul`: the determinant of
  `Nᵀ * diagonal d * N` is the product of the entries of `d`.
-/

public section

namespace Matrix

variable {m R : Type*} [Fintype m]

/-- The entries of `Aᵀ * diagonal d * B` are the pairings of the columns of `A` and `B` with
weights `d`. -/
theorem transpose_mul_diagonal_mul_apply {n o : Type*} [DecidableEq m] [NonUnitalNonAssocSemiring R]
    (A : Matrix m n R) (d : m → R) (B : Matrix m o R) (i : n) (j : o) :
    (Aᵀ * diagonal d * B) i j = ∑ k, A k i * d k * B k j := by
  simp only [Matrix.mul_apply (M := Aᵀ * diagonal d), mul_diagonal, transpose_apply]

namespace IsUpperUnitriangular

variable [LinearOrder m] [CommRing R] {N : Matrix m m R}

/-- The `i`-th diagonal entry of `Nᵀ * diagonal d * N`, for `N` upper unitriangular, is `d i` plus
the terms `d k * N k i ^ 2` with `k < i`, so it is at least `d i` if these `d k` are nonnegative. -/
theorem le_transpose_mul_diagonal_mul_apply_self [LinearOrder R] [IsOrderedRing R]
    (hN : N.IsUpperUnitriangular) {d : m → R} {i : m} (hd : ∀ k < i, 0 ≤ d k) :
    d i ≤ (Nᵀ * diagonal d * N) i i := by
  rw [transpose_mul_diagonal_mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    hN.apply_diag, one_mul, mul_one]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ ?_)
  obtain hki | hik := lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)
  · rw [mul_right_comm]
    exact mul_nonneg (mul_self_nonneg _) (hd k hki)
  · simp [hN.isUpperTriangular hik]

/-- The determinant of `Nᵀ * diagonal d * N`, for `N` upper unitriangular, is the product of the
entries of `d`. -/
theorem det_transpose_mul_diagonal_mul (hN : N.IsUpperUnitriangular) (d : m → R) :
    (Nᵀ * diagonal d * N).det = ∏ i, d i := by
  simp [hN.det_eq_one]

end IsUpperUnitriangular

end Matrix
