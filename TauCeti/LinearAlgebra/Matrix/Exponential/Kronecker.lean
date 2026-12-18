/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.TensorProduct
public import TauCeti.RingTheory.Nilpotent.Log

import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Finite matrix logarithms and exponentials

The finite logarithm and the finite exponential commute with transposition. These are the
polynomial expressions used on unipotent and nilpotent matrices, respectively. The logarithm
sends a Kronecker product of unipotent matrices to a sum of logarithms acting on their
respective factors.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The finite logarithm of a transpose is the transpose of the finite logarithm. -/
theorem log_transpose {A : Type*} [CommRing A] [Module ℚ A] (M : Matrix n n A) :
    IsNilpotent.log Mᵀ = (IsNilpotent.log M)ᵀ := by
  have hpow (k : ℕ) : (Mᵀ - 1) ^ k = ((M - 1) ^ k)ᵀ := by
    rw [transpose_pow, transpose_sub, transpose_one]
  have hclass : nilpotencyClass (Mᵀ - 1) = nilpotencyClass (M - 1) := by
    simp only [nilpotencyClass, hpow, transpose_eq_zero]
  rw [IsNilpotent.log_def, IsNilpotent.log_def, hclass, transpose_sum]
  simp only [hpow, transpose_smul]

/-- The finite exponential of a transpose is the transpose of the finite exponential. -/
theorem exp_transpose {A : Type*} [CommRing A] [Module ℚ A]
    (M : Matrix n n A) :
    IsNilpotent.exp Mᵀ = (IsNilpotent.exp M)ᵀ := by
  have hclass : nilpotencyClass Mᵀ = nilpotencyClass M := by
    simp only [nilpotencyClass, ← transpose_pow, transpose_eq_zero]
  simp only [IsNilpotent.exp, hclass, transpose_sum, transpose_smul, transpose_pow]

open scoped Kronecker in
/-- The logarithm of a Kronecker product of unipotent matrices is the sum of the two
logarithms acting on the respective tensor factors. -/
theorem log_kronecker {m A : Type*} [Fintype m] [DecidableEq m] [CommRing A] [Algebra ℚ A]
    {X : Matrix n n A} {Y : Matrix m m A} (hX : IsNilpotent (X - 1)) (hY : IsNilpotent (Y - 1)) :
    IsNilpotent.log (X ⊗ₖ Y) = IsNilpotent.log X ⊗ₖ 1 + 1 ⊗ₖ IsNilpotent.log Y := by
  let L := kroneckerOneAlgHom A m (α := A) (m := n)
  let R := oneKroneckerAlgHom A m (α := A) (m := n)
  have h₁ : IsNilpotent (L X - 1) := by
    rw [← map_one L, ← map_sub]
    exact hX.map L
  have h₂ : IsNilpotent (R Y - 1) := by
    rw [← map_one R, ← map_sub]
    exact hY.map R
  have hc : Commute (L X) (R Y) := by
    simpa [L, R] using commute_kronecker_one_one_kronecker X Y
  have hmul : L X * R Y = X ⊗ₖ Y := by
    simp [L, R, ← mul_kronecker_mul]
  rw [← hmul, IsNilpotent.log_mul_of_commute hc h₁ h₂, ← IsNilpotent.map_log hX L,
    ← IsNilpotent.map_log hY R]
  simp [L, R]

end Matrix
