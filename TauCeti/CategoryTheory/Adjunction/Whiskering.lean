/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Whiskering the unit of an adjunction

The unit of an adjunction gives a natural transformation from a functor out of the
source category to its precomposition with the left and right adjoints.
-/

public section

open CategoryTheory Functor

namespace CategoryTheory.Adjunction

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (F : C ⥤ H)

/-- The natural transformation `F ⟶ L ⋙ R ⋙ F` induced by the unit of an adjunction `L ⊣ R`. -/
def whiskerRightUnit : F ⟶ L ⋙ R ⋙ F :=
  F.leftUnitor.inv ≫ whiskerRight adj.unit F ≫ (associator L R F).hom

@[simp]
lemma whiskerRightUnit_app (X : C) : (adj.whiskerRightUnit F).app X = F.map (adj.unit.app X) := by
  simp [whiskerRightUnit]

end CategoryTheory.Adjunction
