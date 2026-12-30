/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Whiskering the unit and the counit of an adjunction

The unit of an adjunction gives a natural transformation from a functor out of the
source category to its precomposition with the left and right adjoints. Dually, the counit gives a
natural transformation to a functor out of the target category from its precomposition with the
right and left adjoints.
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

/-- The natural transformation `R ⋙ L ⋙ G ⟶ G` induced by the counit of an adjunction `L ⊣ R`. -/
def whiskerRightCounit (G : D ⥤ H) : R ⋙ L ⋙ G ⟶ G :=
  (associator R L G).inv ≫ whiskerRight adj.counit G ≫ G.leftUnitor.hom

@[simp]
lemma whiskerRightCounit_app (G : D ⥤ H) (Y : D) :
    (adj.whiskerRightCounit G).app Y = G.map (adj.counit.app Y) := by
  simp [whiskerRightCounit]

end CategoryTheory.Adjunction
