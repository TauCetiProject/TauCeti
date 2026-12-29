/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Algebra.Order.BigOperators.Group.Finset

/-!
# Diagonal matrices transformed by a unitriangular congruence

The congruence `Nᵀ * diagonal d * N` of a diagonal matrix by an upper unitriangular matrix `N` is
the square-root-free Cholesky form of a symmetric matrix. This file computes its determinant,
bounds its diagonal from below by `d`, and bounds its entries in terms of `N` and `d`.

## Main results

* `Matrix.IsUpperTriangular.abs_transpose_mul_diagonal_mul_apply_le`: bounds on the entries of an
  upper triangular `N` and on the ratios of the entries of `d` bound the entries of
  `Nᵀ * diagonal d * N`. `Matrix.IsUpperTriangular.abs_sum_mul_mul_apply_le` is the version for a
  part of the sum that gives an entry.
* `Matrix.transpose_mul_diagonal_mul_apply_of_apply_self_eq_one`: the entries in row `i` of
  `Nᵀ * diagonal d * N` with the summand `d i * N i j` split off, when `N i i = 1`.
* `Matrix.IsUpperUnitriangular.le_transpose_mul_diagonal_mul_apply_self`: the `i`-th diagonal entry
  of `Nᵀ * diagonal d * N` is at least `d i` if the earlier entries of `d` are nonnegative.
* `Matrix.IsUpperUnitriangular.det_transpose_mul_diagonal_mul`: the determinant of
  `Nᵀ * diagonal d * N` is the product of the entries of `d`.
-/

public section

namespace Matrix

variable {m R : Type*} [LinearOrder m] [CommRing R] {N : Matrix m m R}

/-- Let `N` be upper triangular and `0 ≤ q * d i`, and suppose that `|N k i|` and `|N k j|` are at
most `r` and `0 ≤ d k ≤ q * d i` for the `k ≤ i` in a finite set `s`. Then the part of the entry
`(i, j)` of `Nᵀ * diagonal d * N` coming from `s` is at most `#s * (r ^ 2 * q) * d i` in absolute
value. -/
theorem IsUpperTriangular.abs_sum_mul_mul_apply_le [LinearOrder R] [IsOrderedRing R]
    (hN : N.IsUpperTriangular) {d : m → R} {r q : R} {i j : m} {s : Finset m}
    (hqd : 0 ≤ q * d i) (hr : ∀ k ∈ s, k ≤ i → |N k i| ≤ r ∧ |N k j| ≤ r)
    (hd : ∀ k ∈ s, k ≤ i → 0 ≤ d k ∧ d k ≤ q * d i) :
    |∑ k ∈ s, N k i * d k * N k j| ≤ s.card * (r ^ 2 * q) * d i := by
  refine (Finset.abs_sum_le_card_nsmul (B := r ^ 2 * (q * d i)) fun k hk ↦ ?_).trans_eq ?_
  · obtain hki | hik := le_or_gt k i
    · obtain ⟨hi, hj⟩ := hr k hk hki
      obtain ⟨h0, hq⟩ := hd k hk hki
      have hr0 : 0 ≤ r := (abs_nonneg _).trans hi
      calc |N k i * d k * N k j| = |N k i| * d k * |N k j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h0]
        _ ≤ r * (q * d i) * r := by gcongr
        _ = r ^ 2 * (q * d i) := by ring
    · simpa [hN hik] using mul_nonneg (sq_nonneg r) hqd
  · rw [nsmul_eq_mul]
    ring

variable [Fintype m]

/-- Let `N` be upper triangular, and suppose that the rows `k ≤ i` of `N` have entries at most `r`
in absolute value and that `0 ≤ d k ≤ q * d i` for `k ≤ i`. Then the entries in row `i` of
`Nᵀ * diagonal d * N` are at most `card m * (r ^ 2 * q) * d i` in absolute value. -/
theorem IsUpperTriangular.abs_transpose_mul_diagonal_mul_apply_le [LinearOrder R] [IsOrderedRing R]
    (hN : N.IsUpperTriangular) {d : m → R} {r q : R} {i : m} (hNr : ∀ k ≤ i, ∀ l, |N k l| ≤ r)
    (hd : ∀ k ≤ i, 0 ≤ d k) (hdq : ∀ k ≤ i, d k ≤ q * d i) (j : m) :
    |(Nᵀ * diagonal d * N) i j| ≤ Fintype.card m * (r ^ 2 * q) * d i := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]
  exact hN.abs_sum_mul_mul_apply_le ((hd i le_rfl).trans (hdq i le_rfl))
    (fun k _ hki ↦ ⟨hNr k hki i, hNr k hki j⟩) fun k _ hki ↦ ⟨hd k hki, hdq k hki⟩

/-- If `N i i = 1`, then the entry `(i, j)` of `Nᵀ * diagonal d * N` is the summand `d i * N i j`
of the index `i` plus the sum over the other indices. -/
theorem transpose_mul_diagonal_mul_apply_of_apply_self_eq_one {m R : Type*} [Fintype m]
    [DecidableEq m] [NonAssocSemiring R] {N : Matrix m m R} {i : m} (hi : N i i = 1) (d : m → R)
    (j : m) :
    (Nᵀ * diagonal d * N) i j = d i * N i j + ∑ k ∈ Finset.univ.erase i, N k i * d k * N k j := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, one_mul]

namespace IsUpperUnitriangular

/-- The `i`-th diagonal entry of `Nᵀ * diagonal d * N`, for `N` upper unitriangular, is `d i` plus
the terms `N k i * d k * N k i` with `k < i`, so it is at least `d i` if these `d k` are
nonnegative. -/
theorem le_transpose_mul_diagonal_mul_apply_self {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] {N : Matrix m m R} (hN : N.IsUpperUnitriangular) {d : m → R} {i : m}
    (hd : ∀ k < i, 0 ≤ d k) :
    d i ≤ (Nᵀ * diagonal d * N) i i := by
  rw [transpose_mul_diagonal_mul_apply_of_apply_self_eq_one (hN.apply_diag i), hN.apply_diag,
    mul_one]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ ?_)
  obtain hki | hik := lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)
  · obtain h | h := le_total 0 (N k i)
    · exact mul_nonneg (mul_nonneg h (hd k hki)) h
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (hd k hki)) h
  · simp [hN.isUpperTriangular hik]

/-- The determinant of `Nᵀ * diagonal d * N`, for `N` upper unitriangular, is the product of the
entries of `d`. -/
theorem det_transpose_mul_diagonal_mul (hN : N.IsUpperUnitriangular) (d : m → R) :
    (Nᵀ * diagonal d * N).det = ∏ i, d i := by
  simp [hN.det_eq_one]

end IsUpperUnitriangular

end Matrix
