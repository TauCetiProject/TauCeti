/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Transposes of square matrices

Evaluating a polynomial at the transpose of a square matrix gives the transpose of its value
(`Matrix.aeval_transpose`). This is the image of `Polynomial.aeval_algHom_apply` under Mathlib's
`Matrix.transposeAlgEquiv` to the opposite ring. Consequently a square matrix over a field and its
transpose have the same minimal polynomial (`Matrix.minpoly_transpose`).
A square matrix over a field acts semisimply on column vectors exactly when its transpose does,
since their minimal polynomials agree.
Transposition also preserves the nilpotency class (`Matrix.nilpotencyClass_transpose`).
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

omit [DecidableEq n] in
/-- A square matrix acts semisimply if and only if its transpose does. -/
theorem isSemisimple_mulVecLin_transpose_iff {K : Type*} [Field K] (M : Matrix n n K) :
    Module.End.IsSemisimple Mᵀ.mulVecLin ↔ Module.End.IsSemisimple M.mulVecLin := by
  classical
  have h (A : Matrix n n K) (ha : Module.End.IsSemisimple A.mulVecLin) :
      Module.End.IsSemisimple Aᵀ.mulVecLin := by
    have hsq := ha.minpoly_squarefree
    rw [Matrix.minpoly_mulVecLin, ← Matrix.minpoly_transpose, ← Matrix.minpoly_mulVecLin] at hsq
    exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq (minpoly.aeval _ _)
  exact ⟨fun ht ↦ by simpa only [transpose_transpose] using h _ ht, h M⟩

/-- Transposition preserves the nilpotency class. -/
@[simp] theorem nilpotencyClass_transpose {A : Type*} [CommSemiring A] (M : Matrix n n A) :
    nilpotencyClass Mᵀ = nilpotencyClass M := by
  simp only [nilpotencyClass, ← transpose_pow, transpose_eq_zero]

end Matrix
