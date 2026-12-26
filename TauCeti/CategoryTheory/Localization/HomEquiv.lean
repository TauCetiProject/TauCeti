/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.HomEquiv

/-!
# Hom equivalences for localized objects

These equivalences transport morphisms out of and into an object coming from the source category
along the canonical equivalence between two localizations.
-/

public section

noncomputable section

namespace CategoryTheory.Localization

open CategoryTheory Category

universe vC uC vD₁ uD₁ vD₂ uD₂

variable {C : Type uC} [Category.{vC} C]
variable {D₁ : Type uD₁} [Category.{vD₁} D₁]
variable {D₂ : Type uD₂} [Category.{vD₂} D₂]
variable (W : MorphismProperty C)
variable (L₁ : C ⥤ D₁) [L₁.IsLocalization W]
variable (L₂ : C ⥤ D₂) [L₂.IsLocalization W]

/-- Transport morphisms out of a localized object along canonical localization equivalences. -/
def homotopyColimitObjHomEquiv {X : C} (Y : D₂) :
    (L₁.obj X ⟶ (Localization.uniq L₁ L₂ W).inverse.obj Y) ≃ (L₂.obj X ⟶ Y) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq L₁ L₂ W).functor).homEquiv.trans
    (Iso.homCongr ((Localization.compUniqFunctor L₁ L₂ W).app X)
      ((Localization.uniq L₁ L₂ W).counitIso.app Y))

/-- The defining equation for transporting morphisms out of a localized object. -/
lemma homotopyColimitObjHomEquiv_eq {X : C} (Y : D₂) :
    homotopyColimitObjHomEquiv W L₁ L₂ Y =
      (Functor.FullyFaithful.ofFullyFaithful
        (Localization.uniq L₁ L₂ W).functor).homEquiv.trans
        (Iso.homCongr ((Localization.compUniqFunctor L₁ L₂ W).app X)
          ((Localization.uniq L₁ L₂ W).counitIso.app Y)) :=
  (rfl)

/-- Transport morphisms into a localized object along canonical localization equivalences. -/
def homotopyLimitObjHomEquiv {X : C} (Y : D₂) :
    ((Localization.uniq L₁ L₂ W).inverse.obj Y ⟶ L₁.obj X) ≃ (Y ⟶ L₂.obj X) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq L₁ L₂ W).functor).homEquiv.trans
    (Iso.homCongr ((Localization.uniq L₁ L₂ W).counitIso.app Y)
      ((Localization.compUniqFunctor L₁ L₂ W).app X))

/-- The defining equation for transporting morphisms into a localized object. -/
lemma homotopyLimitObjHomEquiv_eq {X : C} (Y : D₂) :
    homotopyLimitObjHomEquiv W L₁ L₂ Y =
      (Functor.FullyFaithful.ofFullyFaithful
        (Localization.uniq L₁ L₂ W).functor).homEquiv.trans
        (Iso.homCongr ((Localization.uniq L₁ L₂ W).counitIso.app Y)
          ((Localization.compUniqFunctor L₁ L₂ W).app X)) :=
  (rfl)

end CategoryTheory.Localization
