/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Zero morphisms in a comma category

If both functors preserve zero morphisms, a pair of zero morphisms makes a
commutative square. No additive structure is required.
-/

public section

namespace CategoryTheory.Comma

open Limits

variable {A B T : Type*} [Category* A] [Category* B] [Category* T]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms T]
    {L : A ⥤ T} {R : B ⥤ T} [L.PreservesZeroMorphisms] [R.PreservesZeroMorphisms]

/-- The zero morphism of a comma category is componentwise zero. -/
scoped instance (priority := 50) hasZeroMorphisms : HasZeroMorphisms (Comma L R) where
  zero _ _ := ⟨⟨0, 0, by simp⟩⟩
  comp_zero f Z := hom_ext _ _ (HasZeroMorphisms.comp_zero f.left Z.left)
    (HasZeroMorphisms.comp_zero f.right Z.right)
  zero_comp X {_ _} f := hom_ext _ _ (HasZeroMorphisms.zero_comp X.left f.left)
    (HasZeroMorphisms.zero_comp X.right f.right)

variable {X Y : Comma L R}

/-- The left component of a zero morphism is zero. -/
@[simp] theorem zero_left : (0 : X ⟶ Y).left = 0 := rfl

/-- The right component of a zero morphism is zero. -/
@[simp] theorem zero_right : (0 : X ⟶ Y).right = 0 := rfl

end CategoryTheory.Comma
