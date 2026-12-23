/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Matrices as functions on pairs

Currying a function on pairs gives a matrix, linearly over any semiring of scalars.
-/

public section

namespace Matrix

variable (S : Type*) [Semiring S] {V : Type*} [AddCommMonoid V] [Module S V]
  (ι κ : Type*)

/-- Linear equivalence between arrays indexed by pairs and matrices. -/
def arrayEquiv : (ι × κ → V) ≃ₗ[S] Matrix ι κ V :=
  (LinearEquiv.curry S _ _ _).trans (Matrix.ofLinearEquiv S)

/-- The forward map curries the array. -/
@[simp] theorem arrayEquiv_apply (x : ι × κ → V) :
    arrayEquiv S ι κ x = Matrix.of (Function.curry x) := by
  ext i j
  simp [arrayEquiv]

/-- The inverse map uncurries the entries. -/
@[simp] theorem arrayEquiv_symm_apply (X : Matrix ι κ V) :
    (arrayEquiv S ι κ).symm X = Function.uncurry X := by
  funext ⟨i, j⟩
  simp [arrayEquiv, Function.uncurry]

end Matrix
