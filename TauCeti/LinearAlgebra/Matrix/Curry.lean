/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Matrices and functions on pairs

Currying a function on pairs gives a matrix whose rows are indexed by the first factor.
-/

public section

namespace TauCeti

variable (S : Type*) [Semiring S] {V : Type*} [AddCommMonoid V] [Module S V]
  (ι κ : Type*)

/-- Linear equivalence between arrays indexed by pairs and matrices, with row index first.
The column-major convention is used by `Matrix.vecLinearEquiv`. -/
def curryMatrixLinearEquiv : (ι × κ → V) ≃ₗ[S] Matrix ι κ V :=
  (LinearEquiv.curry S _ _ _).trans (Matrix.ofLinearEquiv S)

/-- The forward map curries the array. -/
@[simp] theorem curryMatrixLinearEquiv_apply (x : ι × κ → V) :
    curryMatrixLinearEquiv S ι κ x = Matrix.of (Function.curry x) := by
  ext i j
  simp [curryMatrixLinearEquiv]

/-- The inverse map uncurries the entries. -/
@[simp] theorem curryMatrixLinearEquiv_symm_apply (X : Matrix ι κ V) :
    (curryMatrixLinearEquiv S ι κ).symm X = Function.uncurry X := by
  funext ⟨i, j⟩
  simp [curryMatrixLinearEquiv, Function.uncurry]

end TauCeti
