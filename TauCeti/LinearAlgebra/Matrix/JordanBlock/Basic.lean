/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

/-!
# Jordan blocks

`TauCeti.jordanBlock` puts a constant on the diagonal of `TauCeti.superdiagonalShift`.
Jordan blocks are the building blocks of Jordan canonical form, through which primary matrix
functions are defined block by block.
The entry lemmas describe individual entries, and
`TauCeti.jordanBlock_eq_diagonal_add_superdiagonalShift` and
`TauCeti.jordanBlock_eq_algebraMap_add_superdiagonalShift` separate the constant diagonal
from the shift.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*}

section ZeroOne

variable [Zero R] [One R]

/-- The order-`k` Jordan block with `μ` on the diagonal, `1` on the first superdiagonal,
and `0` elsewhere. See Higham, *Functions of Matrices: Theory and Computation*, Def. 1.2. -/
def jordanBlock (k : ℕ) (μ : R) : Matrix (Fin k) (Fin k) R :=
  of fun i j => if i = j then μ else superdiagonalShift k i j

/-- An entry of `jordanBlock k μ` is `μ` on the diagonal, `1` on the first superdiagonal,
and `0` elsewhere. -/
@[simp low]
theorem jordanBlock_apply {k : ℕ} (μ : R) (i j : Fin k) :
    jordanBlock k μ i j = if i = j then μ else if (j : ℕ) = i + 1 then 1 else 0 := by
  rw [jordanBlock, of_apply, superdiagonalShift_apply]

/-- Every diagonal entry of `jordanBlock k μ` is `μ`. -/
@[simp]
theorem jordanBlock_apply_eq {k : ℕ} (μ : R) (i : Fin k) : jordanBlock k μ i i = μ := by
  rw [jordanBlock_apply, ite_eq_left rfl]

/-- Every first-superdiagonal entry of `jordanBlock (k + 1) μ` is `1`. -/
@[simp]
theorem jordanBlock_apply_castSucc_succ {k : ℕ} (μ : R) (i : Fin k) :
    jordanBlock (k + 1) μ i.castSucc i.succ = 1 := by
  have h : i.castSucc < i.succ := Fin.castSucc_lt_succ_iff.mpr le_rfl
  simp only [jordanBlock_apply, h.ne, ite_false, Fin.val_succ, Fin.val_castSucc, ite_true]

/-- A Jordan block with zero diagonal is the superdiagonal shift. -/
@[simp]
theorem jordanBlock_zero (k : ℕ) : jordanBlock k (0 : R) = superdiagonalShift k := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [jordanBlock_apply_eq, superdiagonalShift_apply, Nat.ne_of_lt (Nat.lt_succ_self _),
      ite_false]
  · simp only [jordanBlock_apply, superdiagonalShift_apply, h, ite_false]

end ZeroOne

/-- A Jordan block is the sum of its constant diagonal and the superdiagonal shift. -/
theorem jordanBlock_eq_diagonal_add_superdiagonalShift [AddZeroClass R] [One R] (k : ℕ) (μ : R) :
    jordanBlock k μ = diagonal (fun _ => μ) + superdiagonalShift k := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [jordanBlock_apply_eq, Matrix.add_apply, diagonal_apply_eq, superdiagonalShift_apply,
      Nat.ne_of_lt (Nat.lt_succ_self _), ite_false, add_zero]
  · simp only [jordanBlock_apply, Matrix.add_apply, diagonal_apply_ne _ h, superdiagonalShift_apply,
      h, ite_false, zero_add]

/-- Over a semiring, a Jordan block is the sum of a scalar matrix and the superdiagonal shift. -/
theorem jordanBlock_eq_scalar_add_superdiagonalShift [Semiring R] (k : ℕ) (μ : R) :
    jordanBlock k μ = scalar (Fin k) μ + superdiagonalShift k := by
  rw [scalar_apply, jordanBlock_eq_diagonal_add_superdiagonalShift]

/-- Over a commutative semiring, a Jordan block is the image of its eigenvalue under the
algebra map plus the superdiagonal shift. -/
theorem jordanBlock_eq_algebraMap_add_superdiagonalShift [CommSemiring R] (k : ℕ) (μ : R) :
    jordanBlock k μ = algebraMap R (Matrix (Fin k) (Fin k) R) μ + superdiagonalShift k := by
  rw [jordanBlock_eq_diagonal_add_superdiagonalShift, algebraMap_eq_diagonal, Pi.algebraMap_def,
    Algebra.algebraMap_self, RingHom.id_apply]

end TauCeti
