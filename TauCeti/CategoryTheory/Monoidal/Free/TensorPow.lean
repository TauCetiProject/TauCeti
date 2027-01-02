/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Free.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Tensor powers of tensor words

Mathlib's `FreeMonoidalCategory.projectObj f` interprets a formal tensor word in a monoidal
category. It sends the tensor powers of a word to the tensor powers of its interpretation
(`CategoryTheory.FreeMonoidalCategory.projectObj_tensorPow`). So the tensor powers of an object `V`
are interpretations of words in one letter with value `V`.
-/

public section

universe w v u

namespace CategoryTheory.FreeMonoidalCategory

open MonoidalCategory TauCeti

variable {A : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Interpreting a tensor power of a word gives the tensor power of its interpretation. -/
@[simp]
theorem projectObj_tensorPow (f : A → C) (X : FreeMonoidalCategory A) (n : ℕ) :
    projectObj f (tensorPow X n) = tensorPow (projectObj f X) n := by
  induction n with
  | zero => rw [tensorPow_zero, tensorPow_zero, ← unit_eq_unit, projectObj]
  | succ n ih => rw [tensorPow_succ, tensorPow_succ, ← tensor_eq_tensor, projectObj, ih]

end CategoryTheory.FreeMonoidalCategory
