/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.GradedObject

/-!
# The tensor product of graded objects is bilinear on morphisms

Let `C` be a preadditive monoidal category whose tensor product is additive in each variable, and
`I` an additive monoid. Mathlib's tensor product of `I`-graded objects of `C`,
`(X ⊗ Y) n = ∐_{i + j = n} X i ⊗ Y j`, is then additive in each variable, because it acts factorwise
on the summands. If the tensor product of `C` is linear over a semiring `S`, so is that of graded
objects. The lemmas are stated for Mathlib's `GradedObject.Monoidal.whiskerLeft` and
`GradedObject.Monoidal.whiskerRight` and assume only that the tensor products that occur exist, so
they do not need a monoidal category of graded objects.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.GradedObject.Monoidal

variable {I : Type*} [AddMonoid I] {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C]

/-- Tensoring graded objects with a zero morphism on the right is zero. -/
@[simp]
lemma whiskerLeft_zero (X Y₁ Y₂ : GradedObject I C) [HasTensor X Y₁] [HasTensor X Y₂] :
    whiskerLeft X (0 : Y₁ ⟶ Y₂) = 0 := by
  ext n i j h
  simp [whiskerLeft, ι_tensorHom]

/-- Tensoring graded objects with a zero morphism on the left is zero. -/
@[simp]
lemma zero_whiskerRight (X₁ X₂ Y : GradedObject I C) [HasTensor X₁ Y] [HasTensor X₂ Y] :
    whiskerRight (0 : X₁ ⟶ X₂) Y = 0 := by
  ext n i j h
  simp [whiskerRight, ι_tensorHom]

/-- The tensor product of graded objects is additive in the right variable. -/
@[simp]
lemma whiskerLeft_add (X : GradedObject I C) {Y₁ Y₂ : GradedObject I C} [HasTensor X Y₁]
    [HasTensor X Y₂] (f g : Y₁ ⟶ Y₂) :
    whiskerLeft X (f + g) = whiskerLeft X f + whiskerLeft X g := by
  ext n i j h
  simp [whiskerLeft, ι_tensorHom, Preadditive.comp_add, Preadditive.add_comp]

/-- The tensor product of graded objects is additive in the left variable. -/
@[simp]
lemma add_whiskerRight {X₁ X₂ : GradedObject I C} (f g : X₁ ⟶ X₂) (Y : GradedObject I C)
    [HasTensor X₁ Y] [HasTensor X₂ Y] :
    whiskerRight (f + g) Y = whiskerRight f Y + whiskerRight g Y := by
  ext n i j h
  simp [whiskerRight, ι_tensorHom, Preadditive.comp_add, Preadditive.add_comp]

variable {S : Type*} [Semiring S] [Linear S C] [MonoidalLinear S C]

/-- The tensor product of graded objects is linear in the right variable. -/
@[simp]
lemma whiskerLeft_smul (X : GradedObject I C) {Y₁ Y₂ : GradedObject I C} [HasTensor X Y₁]
    [HasTensor X Y₂] (r : S) (f : Y₁ ⟶ Y₂) : whiskerLeft X (r • f) = r • whiskerLeft X f := by
  ext n i j h
  simp [whiskerLeft, ι_tensorHom]

/-- The tensor product of graded objects is linear in the left variable. -/
@[simp]
lemma smul_whiskerRight {X₁ X₂ : GradedObject I C} (r : S) (f : X₁ ⟶ X₂) (Y : GradedObject I C)
    [HasTensor X₁ Y] [HasTensor X₂ Y] : whiskerRight (r • f) Y = r • whiskerRight f Y := by
  ext n i j h
  simp [whiskerRight, ι_tensorHom]

end CategoryTheory.GradedObject.Monoidal
