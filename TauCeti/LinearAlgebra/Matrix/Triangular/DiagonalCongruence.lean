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
the square-root-free Cholesky form of a symmetric matrix. This file computes its determinant,
bounds its diagonal from below by `d`, and bounds its entries in terms of `N` and `d`.

## Main results

* `Matrix.IsUpperTriangular.abs_transpose_mul_diagonal_mul_apply_le`: bounds on the entries of an
  upper triangular `N` and on the ratios of the entries of `d` bound the entries of
  `Nᵀ * diagonal d * N`.
* `Matrix.IsUpperUnitriangular.le_transpose_mul_diagonal_mul_apply_self`: the `i`-th diagonal entry
  of `Nᵀ * diagonal d * N` is at least `d i` if the earlier entries of `d` are nonnegative.
* `Matrix.IsUpperUnitriangular.det_transpose_mul_diagonal_mul`: the determinant of
  `Nᵀ * diagonal d * N` is the product of the entries of `d`.
-/

public section

namespace Matrix

variable {m R : Type*} [Fintype m]

variable [LinearOrder m] [CommRing R] {N : Matrix m m R}

/-- Let `N` be upper triangular, and suppose that the rows `k ≤ i` of `N` have entries at most `r`
in absolute value and that `0 ≤ d k ≤ q * d i` for `k ≤ i`. Then the entries in row `i` of
`Nᵀ * diagonal d * N` are at most `card m * (r ^ 2 * q) * d i` in absolute value. -/
theorem IsUpperTriangular.abs_transpose_mul_diagonal_mul_apply_le [LinearOrder R] [IsOrderedRing R]
    (hN : N.IsUpperTriangular) {d : m → R} {r q : R} {i : m} (hNr : ∀ k ≤ i, ∀ l, |N k l| ≤ r)
    (hd : ∀ k ≤ i, 0 ≤ d k) (hdq : ∀ k ≤ i, d k ≤ q * d i) (j : m) :
    |(Nᵀ * diagonal d * N) i j| ≤ Fintype.card m * (r ^ 2 * q) * d i := by
  have hqd : 0 ≤ q * d i := (hd i le_rfl).trans (hdq i le_rfl)
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (r ^ 2 * (q * d i)) fun k _ ↦ ?_).trans_eq ?_)
  · obtain hki | hik := le_or_gt k i
    · have hr : 0 ≤ r := (abs_nonneg _).trans (hNr k hki i)
      calc |N k i * d k * N k j| = |N k i| * d k * |N k j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hd k hki)]
        _ ≤ r * (q * d i) * r := mul_le_mul
            (mul_le_mul (hNr k hki i) (hdq k hki) (hd k hki) hr) (hNr k hki j) (abs_nonneg _)
            (mul_nonneg hr hqd)
        _ = r ^ 2 * (q * d i) := by ring
    · simpa [hN hik] using mul_nonneg (sq_nonneg r) hqd
  · rw [Finset.card_univ, nsmul_eq_mul]
    ring

namespace IsUpperUnitriangular

/-- The `i`-th diagonal entry of `Nᵀ * diagonal d * N`, for `N` upper unitriangular, is `d i` plus
the terms `d k * N k i ^ 2` with `k < i`, so it is at least `d i` if these `d k` are nonnegative. -/
theorem le_transpose_mul_diagonal_mul_apply_self [LinearOrder R] [IsOrderedRing R]
    (hN : N.IsUpperUnitriangular) {d : m → R} {i : m} (hd : ∀ k < i, 0 ≤ d k) :
    d i ≤ (Nᵀ * diagonal d * N) i i := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hN.apply_diag, one_mul, mul_one]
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
