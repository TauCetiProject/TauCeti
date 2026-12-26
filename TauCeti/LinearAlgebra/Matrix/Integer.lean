/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Clearing the denominators of a rational matrix

Mathlib writes a rational matrix `A` as the quotient `A.num / A.den` of an integer matrix by a
positive integer (`Matrix.num_div_den`). This file records the cleared form `A.num = A.den • A`,
cast into any division ring of characteristic zero: a single scalar makes a rational matrix
integral. It also transfers an identity `M = c • A` between an integer matrix and a rational one
to the casts into any division ring of characteristic zero, and to symmetry.

## Main results

* `Matrix.num_apply_eq_den_mul`: entrywise, `A.num i j = A.den * A i j` in `ℚ`.
* `Matrix.map_num_eq_den_smul_map`: `A.num = A.den • A` in a division ring of characteristic
  zero.
* `Matrix.intCast_det_num`: `det A.num = A.den ^ n * det A` for a rational matrix `A` of size `n`,
  so `det A.num` vanishes exactly when `det A` does (`Matrix.det_num_eq_zero_iff`).
* `Matrix.map_intCast_eq_smul_map_of_map_intCast_eq_smul`: `M = c • A` over `ℚ` gives
  `M = c • A` in a division ring of characteristic zero.
* `Matrix.isSymm_of_map_intCast_eq_smul`: an integer matrix that is a scalar multiple of a
  symmetric matrix is symmetric.
-/

public section

namespace Matrix

variable {m n : Type*}

/-- An identity `M = c • A` between an integer matrix and a rational one holds after casting into
any division ring of characteristic zero. -/
theorem map_intCast_eq_smul_map_of_map_intCast_eq_smul {R : Type*} [DivisionRing R] [CharZero R]
    {M : Matrix m n ℤ} {A : Matrix m n ℚ} {c : ℚ} (h : M.map ((↑) : ℤ → ℚ) = c • A) :
    M.map ((↑) : ℤ → R) = (c : R) • A.map ((↑) : ℚ → R) := by
  ext i j
  simpa using congrArg ((↑) : ℚ → R) (congrFun₂ h i j)

/-- An integer matrix `M` with `M = c • A` for a symmetric matrix `A` over a ring of
characteristic zero is symmetric. -/
theorem isSymm_of_map_intCast_eq_smul {R : Type*} [NonAssocRing R] [CharZero R] {M : Matrix n n ℤ}
    {A : Matrix n n R} {c : R} (hA : A.IsSymm) (h : M.map ((↑) : ℤ → R) = c • A) : M.IsSymm :=
  (isSymm_map_iff Int.cast_injective).1 (h ▸ hA.smul c)

variable [Fintype m] [Fintype n]

/-- Entrywise, the numerator of a rational matrix is its denominator times the matrix:
`A.num i j = A.den * A i j`. -/
theorem num_apply_eq_den_mul (A : Matrix m n ℚ) (i : m) (j : n) :
    (A.num i j : ℚ) = A.den * A i j := by
  rw [← A.num_div_den i j, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 A.den_ne_zero)]

/-- **Clearing the denominators of a rational matrix.** The integer matrix `A.num` is
`A.den • A`, cast into any division ring of characteristic zero. -/
theorem map_num_eq_den_smul_map {R : Type*} [DivisionRing R] [CharZero R] (A : Matrix m n ℚ) :
    A.num.map ((↑) : ℤ → R) = (A.den : R) • A.map ((↑) : ℚ → R) := by
  ext i j
  simpa using congrArg ((↑) : ℚ → R) (A.num_apply_eq_den_mul i j)

/-- The determinant of the numerator of a rational square matrix `A` of size `n` is
`A.den ^ n * det A`. -/
theorem intCast_det_num [DecidableEq n] (A : Matrix n n ℚ) :
    (A.num.det : ℚ) = A.den ^ Fintype.card n * A.det := by
  rw [Int.cast_det, map_num_eq_den_smul_map, det_smul]
  simp

/-- The numerator of a rational square matrix is singular exactly when the matrix is. -/
@[simp]
theorem det_num_eq_zero_iff [DecidableEq n] {A : Matrix n n ℚ} : A.num.det = 0 ↔ A.det = 0 := by
  rw [← Int.cast_eq_zero (α := ℚ), intCast_det_num, mul_eq_zero_iff_left
    (pow_ne_zero _ (Nat.cast_ne_zero.2 A.den_ne_zero))]

end Matrix
