/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Ring.CharZero
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Reversing orientations of the generators of a matrix

A square matrix `D : Matrix ι ι α`, read by rows, is the differential of a complex with the
generators `ι`. Reversing the orientations of the generators `i` with `ε i = -1`, for signs
`ε : ι → ℤˣ`, multiplies the entry `D i k` by `ε i * ε k`. This is `Matrix.orientationChange`. It
is the conjugation of `D` by the diagonal matrix of signs
(`Matrix.orientationChange_eq_diagonal_mul_mul_diagonal`), so it is an involution and keeps the
square of `D` zero.

For a rectangular matrix and signs `σ` of its rows and `τ` of its columns, a matrix obtained by
negating the entries `(i, k)` with `σ i ≠ τ k` is `diagonal σ * M * diagonal τ`
(`Matrix.eq_diagonal_mul_mul_diagonal_of_apply_eq_ite`).

## Main definitions

* `Matrix.orientationChange D ε`: the matrix with entries `(ε i * ε k) • D i k`.

## Main results

* `Matrix.orientationChange_one`, `Matrix.orientationChange_orientationChange`: the trivial signs
  change nothing, and reversing the same orientations twice gives back `D`.
* `Matrix.orientationChange_eq_diagonal_mul_mul_diagonal`: the orientation change is the product
  `diagonal ε * D * diagonal ε`.
* `Matrix.orientationChange_mul_self_eq_zero`: reversing orientations keeps the square of `D`
  zero.
* `Matrix.eq_diagonal_mul_mul_diagonal_of_apply_eq_ite`: negating the entries `(i, k)` of a
  rectangular matrix with `σ i ≠ τ k` gives `diagonal σ * M * diagonal τ`.
-/

public section

namespace Matrix

variable {ι α : Type*}

section AddGroup

variable [AddGroup α]

/-- Reversing the orientations of the generators `i` with `ε i = -1` multiplies the entry `D i k`
of a matrix read by rows by the sign `ε i * ε k`. -/
def orientationChange (D : Matrix ι ι α) (ε : ι → ℤˣ) : Matrix ι ι α :=
  of fun i k ↦ ((ε i * ε k : ℤˣ) : ℤ) • D i k

@[simp]
theorem orientationChange_apply (D : Matrix ι ι α) (ε : ι → ℤˣ) (i k : ι) :
    D.orientationChange ε i k = ((ε i * ε k : ℤˣ) : ℤ) • D i k :=
  (rfl)

/-- The trivial signs change no orientation. -/
@[simp]
theorem orientationChange_one (D : Matrix ι ι α) : D.orientationChange 1 = D := by
  ext i k
  simp

/-- Reversing the same orientations twice gives back the matrix. -/
@[simp]
theorem orientationChange_orientationChange (D : Matrix ι ι α) (ε : ι → ℤˣ) :
    (D.orientationChange ε).orientationChange ε = D := by
  ext i k
  simp [smul_smul, mul_mul_mul_comm, Int.isUnit_mul_self]

end AddGroup

/-- Reversing orientations is the conjugation by the diagonal matrix of the signs. -/
theorem orientationChange_eq_diagonal_mul_mul_diagonal [Ring α] [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι α) (ε : ι → ℤˣ) :
    D.orientationChange ε =
      diagonal (fun i ↦ ((ε i : ℤ) : α)) * D * diagonal fun k ↦ ((ε k : ℤ) : α) := by
  ext i k
  simp only [orientationChange_apply, diagonal_mul, mul_diagonal, Units.val_mul, Int.cast_mul,
    zsmul_eq_mul, mul_assoc]
  -- The integer sign `ε k` commutes with `D i k`.
  rw [(Int.cast_commute _ (D i k)).eq]

/-- **Negating the entries where two sign functions differ.** For signs `σ` of the rows and `τ` of
the columns of `M`, the matrix `M'` obtained by negating the entries `(i, k)` with `σ i ≠ τ k` is
`diagonal σ * M * diagonal τ`. -/
theorem eq_diagonal_mul_mul_diagonal_of_apply_eq_ite {m n : Type*} [NonAssocRing α] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {M M' : Matrix m n α} (σ : m → ℤˣ) (τ : n → ℤˣ)
    (h : ∀ i k, M' i k = if σ i = τ k then M i k else -M i k) :
    M' = diagonal (fun i ↦ ((σ i : ℤ) : α)) * M * diagonal fun k ↦ ((τ k : ℤ) : α) := by
  ext i k
  rw [mul_diagonal, diagonal_mul, h]
  rcases Int.units_eq_one_or (σ i) with hσ | hσ <;>
    rcases Int.units_eq_one_or (τ k) with hτ | hτ <;> simp [hσ, hτ]

/-- Reversing orientations keeps the square of `D` zero. -/
theorem orientationChange_mul_self_eq_zero [NonUnitalNonAssocRing α] [Fintype ι]
    {D : Matrix ι ι α} (hDD : D * D = 0) (ε : ι → ℤˣ) :
    D.orientationChange ε * D.orientationChange ε = 0 := by
  refine Matrix.ext fun i k ↦ ?_
  -- Each summand of the product carries the sign `ε i * ε k`, since `ε l * ε l = 1`.
  have h (l : ι) : D.orientationChange ε i l * D.orientationChange ε l k =
      ((ε i * ε k : ℤˣ) : ℤ) • (D i l * D l k) := by
    rw [orientationChange_apply, orientationChange_apply, smul_mul_smul_comm]
    congr 1
    push_cast
    linear_combination ((ε i : ℤ) * ε k) * Int.isUnit_mul_self (ε l).isUnit
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun l _ ↦ h l, ← Finset.smul_sum, ← Matrix.mul_apply,
    hDD]
  simp

end Matrix
