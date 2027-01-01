/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The superdiagonal shift matrix

`TauCeti.superdiagonalShift n` is the nilpotent `n × n` matrix with ones on the superdiagonal and
zeros elsewhere. Subtracting a multiple of it from the identity gives an upper unitriangular
matrix, hence a unit, over any ring, and multiplying a row vector by `s • superdiagonalShift n`
moves each entry one place to the right, multiplied by `s` on the right. Multiplying a matrix on
the left by `superdiagonalShift n` moves its rows up by one place.

## Main results

* `TauCeti.isUnit_one_sub_smul_superdiagonalShift`: `1 - s • superdiagonalShift n` is a unit.
* `TauCeti.vecMul_smul_superdiagonalShift_succ`: row multiplication by `s • superdiagonalShift`
  shifts entries to the right.
* `TauCeti.superdiagonalShift_mul_apply`: left multiplication by `superdiagonalShift` shifts rows
  up.
* `TauCeti.superdiagonalShift_submatrix_succ`,
  `TauCeti.superdiagonalShift_submatrix_succAbove_castSucc`: removing the first row and column, or
  the second-to-last row and the last column, gives the shift of the next smaller size.
* `TauCeti.superdiagonalShift_pow_apply`, `TauCeti.isNilpotent_superdiagonalShift`,
  `TauCeti.superdiagonalShift_pow_ne_zero`: the `m`-th power has ones on the `m`-th
  superdiagonal; the `n`-th power vanishes and, over a nontrivial semiring, the lower ones do not.
* `TauCeti.not_isSquare_superdiagonalShift_two`: the size-two nilpotent Jordan block is not a
  square over a nontrivial commutative semiring. In particular, a multiplicative map cannot
  send an element with a square root to this block, even without preserving units or being
  continuous.

## References

`TauCeti.superdiagonalShift_pow_apply` is adapted from `pow_jordanBlock_zero_apply` in
`NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean` of
[lean-NASC](https://github.com/bjbraams/lean-NASC).
-/

public section

open Matrix

namespace TauCeti

variable {A : Type*}

section Shift

variable [Zero A] [One A]

/-- The nilpotent shift matrix of size `n`, with ones on the superdiagonal and zeros elsewhere. -/
def superdiagonalShift (n : ℕ) : Matrix (Fin n) (Fin n) A :=
  of fun i j => if (j : ℕ) = i + 1 then 1 else 0

/-- The entries of the superdiagonal shift. -/
theorem superdiagonalShift_apply (n : ℕ) (i j : Fin n) :
    superdiagonalShift n i j = if (j : ℕ) = i + 1 then (1 : A) else 0 :=
  (rfl)

/-- Maps that preserve `0` and `1` preserve the superdiagonal shift. -/
@[simp]
theorem superdiagonalShift_map {B : Type*} [Zero B] [One B] (f : A → B) (h₀ : f 0 = 0)
    (h₁ : f 1 = 1) (n : ℕ) : (superdiagonalShift n).map f = superdiagonalShift n := by
  ext i j
  simp [superdiagonalShift_apply, apply_ite f, h₀, h₁]

/-- The last row of the superdiagonal shift vanishes. -/
@[simp]
theorem superdiagonalShift_last_apply (d : ℕ) (j : Fin (d + 1)) :
    superdiagonalShift (d + 1) (Fin.last d) j = (0 : A) := by
  rw [superdiagonalShift_apply, ite_eq_right_iff]
  intro h
  have := j.isLt
  simp only [Fin.val_last] at h
  omega

/-- The first column of the superdiagonal shift vanishes. -/
@[simp]
theorem superdiagonalShift_apply_zero (d : ℕ) (i : Fin (d + 1)) :
    superdiagonalShift (d + 1) i 0 = (0 : A) := by
  simp [superdiagonalShift_apply]

/-- Removing the first row and column of the superdiagonal shift of size `d + 1` gives that of
size `d`. -/
@[simp]
theorem superdiagonalShift_submatrix_succ (d : ℕ) :
    (superdiagonalShift (d + 1)).submatrix Fin.succ Fin.succ =
      (superdiagonalShift d : Matrix _ _ A) := by
  ext i j
  simp [superdiagonalShift_apply]

/-- The last column of the superdiagonal shift is zero outside the second-to-last row. -/
theorem superdiagonalShift_succAbove_last (d : ℕ) (i : Fin (d + 1)) :
    superdiagonalShift (d + 2) ((Fin.last d).castSucc.succAbove i) (Fin.last _) = (0 : A) := by
  induction i using Fin.lastCases with
  | last => simp [Fin.succAbove_of_le_castSucc]
  | cast i =>
    rw [superdiagonalShift_apply, Fin.succAbove_of_castSucc_lt _ _ (by simp)]
    simp [i.isLt.ne']

/-- Removing the second-to-last row and the last column of the superdiagonal shift of size `d + 2`
gives that of size `d + 1`. -/
@[simp]
theorem superdiagonalShift_submatrix_succAbove_castSucc (d : ℕ) :
    (superdiagonalShift (d + 2)).submatrix (Fin.last d).castSucc.succAbove Fin.castSucc =
      (superdiagonalShift (d + 1) : Matrix _ _ A) := by
  ext i j
  induction i using Fin.lastCases with
  | last => simp [superdiagonalShift_apply, Fin.succAbove_of_le_castSucc, j.isLt.ne,
      (j.isLt.trans (Nat.lt_succ_self _)).ne]
  | cast i => simp [superdiagonalShift_apply, Fin.succAbove_of_castSucc_lt]

end Shift

section Semiring

variable [Semiring A] {d : ℕ}

/-- Row multiplication by a multiple of the superdiagonal shift: the first entry vanishes. -/
theorem vecMul_smul_superdiagonalShift_zero (v : Fin (d + 1) → A) (s : A) :
    (v ᵥ* (s • superdiagonalShift (d + 1))) 0 = 0 := by
  simp [vecMul, dotProduct, superdiagonalShift_apply]

/-- Row multiplication by a multiple of the superdiagonal shift moves each entry one place to
the right. -/
theorem vecMul_smul_superdiagonalShift_succ (v : Fin (d + 1) → A) (s : A) (j : Fin d) :
    (v ᵥ* (s • superdiagonalShift (d + 1))) j.succ = v j.castSucc * s := by
  simp only [vecMul, dotProduct, Matrix.smul_apply, superdiagonalShift_apply, Fin.val_succ,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single j.castSucc fun k hk ↦ ite_eq_right_iff.2 fun h ↦ absurd ?_ hk]
  · simp
  · rw [Fin.ext_iff, Fin.val_castSucc]
    omega

/-- Multiplying a matrix on the left by the superdiagonal shift moves each row up by one place,
and makes the last row zero. -/
theorem superdiagonalShift_mul_apply {k : ℕ} {l : Type*} (B : Matrix (Fin k) l A) (i : Fin k)
    (j : l) :
    ((superdiagonalShift k : Matrix (Fin k) (Fin k) A) * B) i j =
      if h : (i : ℕ) + 1 < k then B ⟨i + 1, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  simp only [superdiagonalShift_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨i + 1, h⟩ fun r hr ↦
      ite_eq_right_iff.2 fun hr' ↦ (hr (Fin.ext hr')).elim]
    simp
  · exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.2 fun hr ↦ absurd (hr ▸ r.isLt) h

/-- The entries of a power of the superdiagonal shift: `1` on the `m`-th superdiagonal and `0`
elsewhere. -/
@[simp low]
theorem superdiagonalShift_pow_apply {k : ℕ} (m : ℕ) (i j : Fin k) :
    ((superdiagonalShift k : Matrix (Fin k) (Fin k) A) ^ m) i j =
      if (j : ℕ) = i + m then 1 else 0 := by
  induction m generalizing i with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ m ih =>
    rw [pow_succ', superdiagonalShift_mul_apply]
    by_cases h : (i : ℕ) + 1 < k
    · rw [dite_eq_left h, ih, Fin.val_mk, show (i : ℕ) + 1 + m = i + (m + 1) by omega]
    · have := j.isLt
      rw [dite_eq_right h, ite_eq_right (by omega)]

/-- The `k`-th power of the superdiagonal shift of size `k` vanishes. -/
@[simp]
theorem superdiagonalShift_pow_self (k : ℕ) :
    (superdiagonalShift k : Matrix (Fin k) (Fin k) A) ^ k = 0 := by
  ext i j
  rw [superdiagonalShift_pow_apply, Matrix.zero_apply, ite_eq_right_iff]
  intro h
  have := j.isLt
  omega

/-- The superdiagonal shift is nilpotent. -/
theorem isNilpotent_superdiagonalShift (k : ℕ) :
    IsNilpotent (superdiagonalShift k : Matrix (Fin k) (Fin k) A) :=
  ⟨k, superdiagonalShift_pow_self k⟩

/-- Over a nontrivial semiring, the powers of the superdiagonal shift of size `k` below the `k`-th
are nonzero. -/
theorem superdiagonalShift_pow_ne_zero [Nontrivial A] {k m : ℕ} (hm : m < k) :
    (superdiagonalShift k : Matrix (Fin k) (Fin k) A) ^ m ≠ 0 := by
  intro h
  have h₁ := congrFun (congrFun h ⟨0, by omega⟩) ⟨m, hm⟩
  simp at h₁

end Semiring

/-- The size-two superdiagonal shift (the nilpotent Jordan block) has no square root over
a nontrivial commutative semiring. -/
@[simp]
theorem not_isSquare_superdiagonalShift_two [CommSemiring A] [Nontrivial A] :
    ¬ IsSquare (superdiagonalShift 2 : Matrix (Fin 2) (Fin 2) A) := by
  have hshift : (superdiagonalShift 2 : Matrix (Fin 2) (Fin 2) A) = single 0 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [superdiagonalShift_apply]
  rw [hshift]
  rintro ⟨M, hM⟩
  have hcomm : Commute (single 0 1 1) M := by
    rw [hM]
    exact (Commute.refl M).mul_left (Commute.refl M)
  have h10 : M 1 0 = 0 := row_eq_zero_of_commute_single hcomm (by decide)
  have hdiag : M 0 0 = M 1 1 := diag_eq_of_commute_single hcomm
  have h00 : M 0 0 * M 0 0 = 0 := by
    have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) A ↦ N 0 0) hM.symm
    rw [single_apply_of_col_ne 0 0 (by decide : (1 : Fin 2) ≠ 0) 1] at h
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero] using h
  have h01 : M 0 0 * (M 0 1 + M 0 1) = 1 := by
    have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) A ↦ N 0 1) hM.symm
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, ← hdiag, mul_comm (M 0 1) (M 0 0),
      single_apply_same, mul_add] using h
  have h0 : M 0 0 = 0 := by
    calc
      M 0 0 = M 0 0 * 1 := (mul_one _).symm
      _ = (M 0 0 * M 0 0) * (M 0 1 + M 0 1) := by rw [mul_assoc, h01]
      _ = 0 := by rw [h00, zero_mul]
  simp [h0] at h01

section Ring

variable [Ring A]

/-- Subtracting a multiple of the superdiagonal shift from the identity gives an upper
unitriangular matrix. -/
theorem isUpperUnitriangular_one_sub_smul_superdiagonalShift (n : ℕ) (s : A) :
    Matrix.IsUpperUnitriangular (1 - s • superdiagonalShift n : Matrix (Fin n) (Fin n) A) := by
  refine (isUpperUnitriangular_def _).2 ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hne : i ≠ j := fun h ↦ (lt_irrefl _ (h ▸ hij))
    have hij' : (j : ℕ) < i := hij
    simp [superdiagonalShift_apply, hne, show (j : ℕ) ≠ i + 1 by omega]
  · simp [superdiagonalShift_apply]

/-- Subtracting a multiple of the superdiagonal shift from the identity gives a unit. -/
theorem isUnit_one_sub_smul_superdiagonalShift (n : ℕ) (s : A) :
    IsUnit (1 - s • superdiagonalShift n : Matrix (Fin n) (Fin n) A) := by
  have h := (isUpperUnitriangular_one_sub_smul_superdiagonalShift n s).isNilpotent_sub_one
  rw [← sub_add_cancel (1 - s • superdiagonalShift n) 1]
  exact h.isUnit_add_one

end Ring

end TauCeti
