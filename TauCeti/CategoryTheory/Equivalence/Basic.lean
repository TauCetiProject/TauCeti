/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence

/-!
# Component formulas for adjointifying equivalences
-/

public section

namespace CategoryTheory.Equivalence

/-- The forward component of the adjointified unit is the composite of the original unit, the
image of the inverse counit, and the image of the inverse unit. -/
lemma adjointifyη_hom_app {A B : Type*} [Category* A] [Category* B]
    {F : A ⥤ B} {G : B ⥤ A} (η : 𝟭 A ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 B) (a : A) :
    (CategoryTheory.Equivalence.adjointifyη η ε).hom.app a =
      η.hom.app a ≫ G.map (ε.inv.app (F.obj a)) ≫ G.map (F.map (η.inv.app a)) := by
  dsimp [CategoryTheory.Equivalence.adjointifyη, Trans.trans]
  simp only [Category.comp_id, Category.assoc]

/-- The inverse component of the adjointified unit reverses the three comparisons. -/
lemma adjointifyη_inv_app {A B : Type*} [Category* A] [Category* B]
    {F : A ⥤ B} {G : B ⥤ A} (η : 𝟭 A ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 B) (a : A) :
    (adjointifyη η ε).inv.app a =
      G.map (F.map (η.hom.app a)) ≫ G.map (ε.hom.app (F.obj a)) ≫ η.inv.app a := by
  dsimp [adjointifyη, Trans.trans]
  simp only [Category.id_comp]

end CategoryTheory.Equivalence
