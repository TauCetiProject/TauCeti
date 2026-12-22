/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Stability under retracts of induced morphism properties

If a class of morphisms of a category is stable under retracts, then so are the classes which it
induces on the categories `Over X` and `Under X`. The classes induced on a product of two
categories, or of a family of categories, by classes which are stable under retracts are stable
under retracts.
-/

public section

universe w v v' u u'

namespace CategoryTheory.MorphismProperty

section Comma

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsStableUnderRetracts] (X : C)

/-- If `W` is stable under retracts, then so is the class it induces on `Over X`. -/
instance IsStableUnderRetracts.over : (W.over (X := X)).IsStableUnderRetracts :=
  inferInstanceAs (W.inverseImage (CategoryTheory.Over.forget X)).IsStableUnderRetracts

/-- If `W` is stable under retracts, then so is the class it induces on `Under X`. -/
instance IsStableUnderRetracts.under : (W.under (X := X)).IsStableUnderRetracts :=
  inferInstanceAs (W.inverseImage (CategoryTheory.Under.forget X)).IsStableUnderRetracts

end Comma

/-- The product of two classes of morphisms which are stable under retracts is stable under
retracts. -/
instance IsStableUnderRetracts.prod {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (W : MorphismProperty C) (W' : MorphismProperty D) [W.IsStableUnderRetracts]
    [W'.IsStableUnderRetracts] : (W.prod W').IsStableUnderRetracts where
  of_retract h hg :=
    ⟨of_retract (h.map (Prod.fst C D)) hg.1, of_retract (h.map (Prod.snd C D)) hg.2⟩

/-- The product of a family of classes of morphisms which are stable under retracts is stable under
retracts. -/
instance IsStableUnderRetracts.pi {J : Type w} {C : J → Type u} [∀ j, Category.{v} (C j)]
    (W : ∀ j, MorphismProperty (C j)) [∀ j, (W j).IsStableUnderRetracts] :
    (MorphismProperty.pi W).IsStableUnderRetracts where
  of_retract h hg j := of_retract (h.map (Pi.eval C j)) (hg j)

end CategoryTheory.MorphismProperty
