/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Polynomials evaluated at a transpose

Evaluating a polynomial at the transpose of a square matrix gives the transpose of its value
(`Matrix.aeval_transpose`). This is the image of `Polynomial.aeval_algHom_apply` under Mathlib's
`Matrix.transposeAlgEquiv` to the opposite ring. Consequently a square matrix over a field and its
transpose have the same minimal polynomial (`Matrix.minpoly_transpose`). Likewise the finite
logarithm `IsNilpotent.log` of a transpose is the transpose of the logarithm
(`Matrix.log_transpose`).
-/

public section

open Polynomial

namespace Matrix

variable {n R α : Type*} [Fintype n] [DecidableEq n] [CommSemiring R] [CommSemiring α]
  [Algebra R α]

/-- Evaluating a polynomial at the transpose of a matrix gives the transpose of its value. -/
theorem aeval_transpose (M : Matrix n n α) (q : R[X]) : aeval Mᵀ q = (aeval M q)ᵀ :=
  MulOpposite.op_injective <| by
    rw [← aeval_op_apply]
    exact aeval_algHom_apply (transposeAlgEquiv n R α) M q

/-- A square matrix over a field and its transpose have the same minimal polynomial. -/
@[simp]
theorem minpoly_transpose {K : Type*} [Field K] (M : Matrix n n K) :
    minpoly K Mᵀ = minpoly K M :=
  eq_of_monic_of_associated (minpoly.monic (isIntegral Mᵀ)) (minpoly.monic (isIntegral M)) <|
    associated_of_dvd_dvd (minpoly.dvd K _ (by rw [aeval_transpose, minpoly.aeval, transpose_zero]))
      (minpoly.dvd K _ (transpose_eq_zero.1 (by rw [← aeval_transpose, minpoly.aeval])))

/-- The finite logarithm of a transpose is the transpose of the finite logarithm. -/
theorem log_transpose {A : Type*} [CommRing A] [Module ℚ A] (M : Matrix n n A) :
    IsNilpotent.log Mᵀ = (IsNilpotent.log M)ᵀ := by
  have hpow (k : ℕ) : (Mᵀ - 1) ^ k = ((M - 1) ^ k)ᵀ := by
    rw [transpose_pow, transpose_sub, transpose_one]
  have hclass : nilpotencyClass (Mᵀ - 1) = nilpotencyClass (M - 1) := by
    simp only [nilpotencyClass, hpow, transpose_eq_zero]
  rw [IsNilpotent.log_def, IsNilpotent.log_def, hclass, transpose_sum]
  simp only [hpow, transpose_smul]

end Matrix
