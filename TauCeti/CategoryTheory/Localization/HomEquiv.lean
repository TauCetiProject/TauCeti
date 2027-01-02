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

/-- The bijection between maps out of a localized object, for two localization functors `L₁` and
`L₂` for the same class of morphisms: a map `L₁.obj X ⟶ uniq.inverse.obj Y` corresponds to a map
`L₂.obj X ⟶ Y`. -/
def uniqObjHomEquiv {X : C} (Y : D₂) :
    (L₁.obj X ⟶ (Localization.uniq L₁ L₂ W).inverse.obj Y) ≃ (L₂.obj X ⟶ Y) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq L₁ L₂ W).functor).homEquiv.trans
    (Iso.homCongr ((Localization.compUniqFunctor L₁ L₂ W).app X)
      ((Localization.uniq L₁ L₂ W).counitIso.app Y))

/-- The bijection between maps out of a localized object, applied to a map. -/
lemma uniqObjHomEquiv_apply {X : C} (Y : D₂)
    (f : L₁.obj X ⟶ (Localization.uniq L₁ L₂ W).inverse.obj Y) :
    uniqObjHomEquiv W L₁ L₂ Y f =
      (Localization.compUniqFunctor L₁ L₂ W).inv.app X ≫
        (Localization.uniq L₁ L₂ W).functor.map f ≫
        (Localization.uniq L₁ L₂ W).counitIso.hom.app Y := by
  simp [uniqObjHomEquiv, Functor.FullyFaithful.homEquiv_apply]

/-- The inverse of the bijection between maps out of a localized object, after the equivalence
between the two localizations. -/
lemma map_uniqObjHomEquiv_symm_apply {X : C} (Y : D₂) (g : L₂.obj X ⟶ Y) :
    (Localization.uniq L₁ L₂ W).functor.map ((uniqObjHomEquiv W L₁ L₂ Y).symm g) =
      (Localization.compUniqFunctor L₁ L₂ W).hom.app X ≫ g ≫
        (Localization.uniq L₁ L₂ W).counitIso.inv.app Y := by
  obtain ⟨f, rfl⟩ := (uniqObjHomEquiv W L₁ L₂ Y).surjective g
  rw [Equiv.symm_apply_apply, uniqObjHomEquiv_apply]
  simp

/-- The bijection between maps into a localized object, for two localization functors `L₁` and `L₂`
for the same class of morphisms: a map `uniq.inverse.obj Y ⟶ L₁.obj X` corresponds to a map
`Y ⟶ L₂.obj X`. -/
def uniqHomObjEquiv {X : C} (Y : D₂) :
    ((Localization.uniq L₁ L₂ W).inverse.obj Y ⟶ L₁.obj X) ≃ (Y ⟶ L₂.obj X) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq L₁ L₂ W).functor).homEquiv.trans
    (Iso.homCongr ((Localization.uniq L₁ L₂ W).counitIso.app Y)
      ((Localization.compUniqFunctor L₁ L₂ W).app X))

/-- The bijection between maps into a localized object, applied to a map. -/
lemma uniqHomObjEquiv_apply {X : C} (Y : D₂)
    (f : (Localization.uniq L₁ L₂ W).inverse.obj Y ⟶ L₁.obj X) :
    uniqHomObjEquiv W L₁ L₂ Y f =
      (Localization.uniq L₁ L₂ W).counitIso.inv.app Y ≫
        (Localization.uniq L₁ L₂ W).functor.map f ≫
        (Localization.compUniqFunctor L₁ L₂ W).hom.app X := by
  simp [uniqHomObjEquiv, Functor.FullyFaithful.homEquiv_apply]

/-- The inverse of the bijection between maps into a localized object, after the equivalence
between the two localizations. -/
lemma map_uniqHomObjEquiv_symm_apply {X : C} (Y : D₂) (g : Y ⟶ L₂.obj X) :
    (Localization.uniq L₁ L₂ W).functor.map ((uniqHomObjEquiv W L₁ L₂ Y).symm g) =
      (Localization.uniq L₁ L₂ W).counitIso.hom.app Y ≫ g ≫
        (Localization.compUniqFunctor L₁ L₂ W).inv.app X := by
  obtain ⟨f, rfl⟩ := (uniqHomObjEquiv W L₁ L₂ Y).surjective g
  rw [Equiv.symm_apply_apply, uniqHomObjEquiv_apply]
  simp

end CategoryTheory.Localization
