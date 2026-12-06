/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.Intertwining

/-!
# Detailed balance of matrices

Weighted detailed balance identifies the off-diagonal entries after switching the two
indices and their weights. The corresponding diagonal matrix intertwines the matrix
and its transpose. When the rows sum to zero, the weights form a stationary row vector.
-/

public section

open Finset
open scoped Matrix

namespace Matrix

variable {n R : Type*}

/-- A weight satisfies detailed balance when each weighted matrix entry equals
the corresponding weighted transposed entry. -/
def HasDetailedBalance [Mul R] (Q : Matrix n n R) (π : n → R) : Prop :=
  ∀ i j, π i * Q i j = π j * Q j i

/-- The entrywise equations defining detailed balance. -/
theorem hasDetailedBalance_iff [Mul R] {Q : Matrix n n R} {π : n → R} :
    Q.HasDetailedBalance π ↔ ∀ i j, π i * Q i j = π j * Q j i :=
  Iff.rfl

/-- Scaling a matrix preserves its detailed-balance weights. -/
theorem HasDetailedBalance.smul {S : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    {Q : Matrix n n R} {π : n → R} (h : Q.HasDetailedBalance π) (t : S) :
    (t • Q).HasDetailedBalance π := by
  rw [hasDetailedBalance_iff]
  intro i j
  simp only [Matrix.smul_apply]
  rw [mul_smul_comm, mul_smul_comm, hasDetailedBalance_iff.mp h i j]

/-- Detailed balance says that the diagonal matrix of the weights intertwines the
matrix and its transpose. The weights may vanish. -/
theorem hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocCommSemiring R] {Q : Matrix n n R} {π : n → R} :
    Q.HasDetailedBalance π ↔ diagonal π * Q = Qᵀ * diagonal π := by
  rw [hasDetailedBalance_iff]
  constructor
  · intro h
    ext i j
    rw [diagonal_mul, mul_diagonal, transpose_apply]
    exact (h i j).trans (mul_comm _ _)
  · intro h i j
    have hij := congrArg (fun M : Matrix n n R ↦ M i j) h
    rw [diagonal_mul, mul_diagonal, transpose_apply] at hij
    exact hij.trans (mul_comm _ _)

/-- Detailed balance is equivalent to symmetry of the matrix weighted on the left.
The entries need no commutativity assumption. -/
theorem hasDetailedBalance_iff_isSymm_diagonal_mul [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocSemiring R] {Q : Matrix n n R} {π : n → R} :
    Q.HasDetailedBalance π ↔ (diagonal π * Q).IsSymm := by
  simp only [hasDetailedBalance_iff, IsSymm.ext_iff, diagonal_mul]
  exact ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Natural powers preserve the detailed-balance weights. -/
theorem HasDetailedBalance.pow [Fintype n] [DecidableEq n] [CommSemiring R]
    {Q : Matrix n n R} {π : n → R} (h : Q.HasDetailedBalance π) (k : ℕ) :
    (Q ^ k).HasDetailedBalance π := by
  rw [hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul, transpose_pow]
  exact (pow_mul_eq_mul_pow_of_mul_eq_mul
    (hasDetailedBalance_iff_diagonal_mul_eq_transpose_mul.mp h).symm k).symm

/-- When the row sums vanish, detailed-balance weights form a stationary row vector. -/
theorem HasDetailedBalance.vecMul_eq_zero_of_mulVec_one_eq_zero [Fintype n] [NonAssocSemiring R]
    {Q : Matrix n n R} {π : n → R} (h : Q.HasDetailedBalance π) (hQ : Q *ᵥ 1 = 0) :
    π ᵥ* Q = 0 := by
  ext j
  have hsum : ∑ i, Q j i = 0 := by
    simpa only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] using congrFun hQ j
  simp only [vecMul, dotProduct, Pi.zero_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ (hasDetailedBalance_iff.mp h i j), ← mul_sum, hsum, mul_zero]

end Matrix
