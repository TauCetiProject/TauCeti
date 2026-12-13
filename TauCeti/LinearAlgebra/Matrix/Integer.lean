/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Clearing the denominators of a rational matrix

Mathlib writes a rational matrix `A` as the quotient `A.num / A.den` of an integer matrix by a
positive integer (`Matrix.num_div_den`). This file records the cleared form `A.num = A.den • A`,
cast into any division ring of characteristic zero: a single scalar makes a rational matrix
integral.

## Main results

* `Matrix.num_apply_eq_den_mul`: entrywise, `A.num i j = A.den * A i j` in `ℚ`.
* `Matrix.map_num_eq_den_smul_map`: `A.num = A.den • A` in a division ring of characteristic
  zero.
-/

public section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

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

end Matrix
