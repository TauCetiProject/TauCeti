/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Application lemmas for bundled composition in preadditive categories

Mathlib bundles composition in a preadditive category as the additive maps
`Preadditive.leftComp`, `Preadditive.rightComp` and the biadditive map `Preadditive.compHom`,
but states no lemmas evaluating them. The simp lemmas `leftComp_apply`, `rightComp_apply` and
`compHom_apply` rewrite each application to the composite `f ≫ g`, so that results about these
bundled maps reduce to ordinary composition.
-/

public section

namespace CategoryTheory.Preadditive

variable {C : Type*} [Category* C] [Preadditive C]

/-- Composition with a fixed left factor, applied to a morphism, is the composite. -/
@[simp]
theorem leftComp_apply {X Y : C} (Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) :
    leftComp Z f g = f ≫ g := (rfl)

/-- Composition with a fixed right factor, applied to a morphism, is the composite. -/
@[simp]
theorem rightComp_apply (X : C) {Y Z : C} (g : Y ⟶ Z) (f : X ⟶ Y) :
    rightComp X g f = f ≫ g := (rfl)

/-- Bundled biadditive composition, applied to two morphisms, is the composite. -/
@[simp]
theorem compHom_apply {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    compHom f g = f ≫ g := (rfl)

end CategoryTheory.Preadditive
