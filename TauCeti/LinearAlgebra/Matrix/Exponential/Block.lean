/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Finite exponential and logarithm of block-diagonal matrices

The finite exponential of a block-diagonal nilpotent matrix and the finite logarithm of a
block-diagonal unipotent matrix are computed blockwise.

## Main results

* `IsNilpotent.exp_fromBlocks`: `exp (fromBlocks A 0 0 B) = fromBlocks (exp A) 0 0 (exp B)` for
  nilpotent `A` and `B`.
* `IsNilpotent.log_fromBlocks`: `log (fromBlocks A 0 0 B) = fromBlocks (log A) 0 0 (log B)` for
  unipotent `A` and `B`.
-/

public section

namespace IsNilpotent

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Ring R] [Module ℚ R]

/-- The finite exponential of a block-diagonal nilpotent matrix is computed blockwise. -/
theorem exp_fromBlocks {A : Matrix ι ι R} {B : Matrix κ κ R}
    (hA : IsNilpotent A) (hB : IsNilpotent B) :
    exp (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (exp A) 0 0 (exp B) := by
  obtain ⟨m, hm⟩ := hA
  obtain ⟨n, hn⟩ := hB
  have hAmn : A ^ (m + n) = 0 := pow_eq_zero_of_le (Nat.le_add_right m n) hm
  have hBmn : B ^ (m + n) = 0 := pow_eq_zero_of_le (Nat.le_add_left n m) hn
  have hAB : (Matrix.fromBlocks A 0 0 B) ^ (m + n) = 0 := by
    rw [Matrix.fromBlocks_diagonal_pow, hAmn, hBmn, Matrix.fromBlocks_zero]
  rw [exp_eq_sum hAB, exp_eq_sum hAmn, exp_eq_sum hBmn]
  simp_rw [Matrix.fromBlocks_diagonal_pow, Matrix.fromBlocks_smul, smul_zero]
  ext (i | j) (k | l) <;> simp [Matrix.sum_apply]

/-- The finite logarithm of a block-diagonal unipotent matrix is computed blockwise. -/
theorem log_fromBlocks {A : Matrix ι ι R} {B : Matrix κ κ R}
    (hA : IsNilpotent (A - 1)) (hB : IsNilpotent (B - 1)) :
    log (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (log A) 0 0 (log B) := by
  obtain ⟨m, hm⟩ := hA
  obtain ⟨n, hn⟩ := hB
  have hAmn : (A - 1) ^ (m + n) = 0 := pow_eq_zero_of_le (Nat.le_add_right m n) hm
  have hBmn : (B - 1) ^ (m + n) = 0 := pow_eq_zero_of_le (Nat.le_add_left n m) hn
  have hsub : Matrix.fromBlocks A 0 0 B - 1 = Matrix.fromBlocks (A - 1) 0 0 (B - 1) := by
    ext (i | j) (k | l) <;> simp [Matrix.one_apply]
  have hAB : (Matrix.fromBlocks A 0 0 B - 1) ^ (m + n) = 0 := by
    rw [hsub, Matrix.fromBlocks_diagonal_pow, hAmn, hBmn, Matrix.fromBlocks_zero]
  rw [log_eq_sum hAB, log_eq_sum hAmn, log_eq_sum hBmn, hsub]
  simp_rw [Matrix.fromBlocks_diagonal_pow, Matrix.fromBlocks_smul, smul_zero]
  ext (i | j) (k | l) <;> simp [Matrix.sum_apply]

end IsNilpotent
