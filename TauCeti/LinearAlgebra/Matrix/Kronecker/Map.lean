/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Entrywise maps of Kronecker products

A multiplicative map of the coefficients commutes with forming a Kronecker product.
-/

public section

open scoped Kronecker

namespace Matrix

/-- Applying a multiplicative map entrywise to a Kronecker product maps each factor. -/
@[simp] theorem map_kronecker {F R S l m n p : Type*} [Mul R] [Mul S]
    [FunLike F R S] [MulHomClass F R S] (A : Matrix l m R) (B : Matrix n p R) (f : F) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [map_apply, kronecker_apply, map_mul]

end Matrix
