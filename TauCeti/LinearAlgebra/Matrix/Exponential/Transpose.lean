/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Transposition of finite matrix logarithms and exponentials

Both polynomial expressions commute with transposition over a commutative ring.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Transposition preserves the nilpotency class. -/
theorem nilpotencyClass_transpose {A : Type*} [CommSemiring A] (M : Matrix n n A) :
    nilpotencyClass Mᵀ = nilpotencyClass M := by
  simp only [nilpotencyClass, ← transpose_pow, transpose_eq_zero]

/-- The finite logarithm of a transpose is the transpose of the finite logarithm. -/
theorem isNilpotentLog_transpose {A : Type*} [CommRing A] [Module ℚ A] (M : Matrix n n A) :
    IsNilpotent.log Mᵀ = (IsNilpotent.log M)ᵀ := by
  have hpow (k : ℕ) : (Mᵀ - 1) ^ k = ((M - 1) ^ k)ᵀ := by
    rw [transpose_pow, transpose_sub, transpose_one]
  have hclass : nilpotencyClass (Mᵀ - 1) = nilpotencyClass (M - 1) := by
    rw [← transpose_one (n := n) (α := A), ← transpose_sub,
      nilpotencyClass_transpose, transpose_one]
  rw [IsNilpotent.log_def, IsNilpotent.log_def, hclass, transpose_sum]
  simp only [hpow, transpose_smul]

/-- The finite exponential of a transpose is the transpose of the finite exponential. -/
theorem isNilpotentExp_transpose {A : Type*} [CommRing A] [Module ℚ A]
    (M : Matrix n n A) :
    IsNilpotent.exp Mᵀ = (IsNilpotent.exp M)ᵀ := by
  simp only [IsNilpotent.exp, nilpotencyClass_transpose, transpose_sum,
    transpose_smul, transpose_pow]

end Matrix
