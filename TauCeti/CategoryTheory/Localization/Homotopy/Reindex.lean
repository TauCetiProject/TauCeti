/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.Homotopy.Colimits

/-!
# Homotopy colimit cocones along an equivalence of index categories

Let `e : J' ≌ J` be an equivalence of categories. A cocone over a diagram `F : J ⥤ C` exhibits a
homotopy colimit if and only if its restriction to `J'` does, and dually for cones.

Restriction along `e` is an equivalence `(J ⥤ C) ⥤ (J' ⥤ C)` which preserves and reflects levelwise
weak equivalences. So its composite with a localization of `J' ⥤ C` is a localization of `J ⥤ C`,
and the statement follows from the independence of the choice of localization.
-/

public section

namespace CategoryTheory.Localization

open Category Limits

universe vJ uJ vJ' uJ' vC uC vD uD vDJ uDJ vDJ' uDJ'

variable {J : Type uJ} [Category.{vJ} J] {J' : Type uJ'} [Category.{vJ'} J']
variable {C : Type uC} [Category.{vC} C] (W : MorphismProperty C)
variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
variable {DJ' : Type uDJ'} [Category.{vDJ'} DJ']
variable (L : C ⥤ D) [L.IsLocalization W]
variable (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]
variable (LJ' : (J' ⥤ C) ⥤ DJ') [LJ'.IsLocalization (W.functorCategory J')]
variable (e : J' ≌ J)

/-- Restriction of diagrams along an equivalence of index categories, followed by a localization at
the levelwise weak equivalences, is such a localization. -/
instance isLocalization_whiskeringLeft_comp :
    ((Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ').IsLocalization (W.functorCategory J) :=
  Functor.IsLocalization.of_equivalence_source LJ' (W.functorCategory J') _ _ e.congrLeft
    (fun _ _ _ hτ ↦ MorphismProperty.le_isoClosure _ _ fun j ↦ hτ (e.inverse.obj j))
    (fun _ _ _ hτ ↦ Localization.inverts LJ' (W.functorCategory J') _ fun j ↦ hτ (e.functor.obj j))
    (Functor.isoWhiskerRight e.congrLeft.unitIso.symm LJ')

/-- The localized constant-diagram functors for a localization `LJ'` of `J' ⥤ C` and for its
composite with restriction along `e` are isomorphic. -/
private noncomputable def homotopyConstReindexIso :
    homotopyConst W L ((Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ') ≅
      homotopyConst W L LJ' :=
  letI : Lifting L W (Functor.const J ⋙ (Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ')
    (homotopyConst W L ((Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ')) :=
    ⟨homotopyConstFac W L _⟩
  letI : Lifting L W (Functor.const J' ⋙ LJ') (homotopyConst W L LJ') := ⟨homotopyConstFac W L LJ'⟩
  -- The restriction of a constant diagram is by definition the constant diagram.
  liftNatIso L W (Functor.const J ⋙ (Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ')
    (Functor.const J' ⋙ LJ') _ _ (Iso.refl _)

private lemma homotopyConstReindexIso_hom_app (X : C) :
    (homotopyConstReindexIso W L LJ' e).hom.app (L.obj X) =
      (homotopyConstFac W L ((Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ')).hom.app X ≫
        (homotopyConstFac W L LJ').inv.app X := by
  simp [homotopyConstReindexIso, Lifting.iso]

private lemma homotopyConstReindexIso_inv_app (X : C) :
    (homotopyConstReindexIso W L LJ' e).inv.app (L.obj X) =
      (homotopyConstFac W L LJ').hom.app X ≫
        (homotopyConstFac W L ((Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ')).inv.app X := by
  simp only [homotopyConstReindexIso, liftNatIso_inv, liftNatTrans_app, Lifting.iso, Iso.refl_inv]
  exact congrArg _ (Category.id_comp _)

private lemma homotopyColimitMap_whisker {F : J ⥤ C} (c : Cocone F) {Y : D} (f : L.obj c.pt ⟶ Y) :
    homotopyColimitMap W L LJ' (c.whisker e.functor) f =
      homotopyColimitMap W L ((Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ') c f ≫
        (homotopyConstReindexIso W L LJ' e).hom.app Y := by
  simp only [homotopyColimitMap_eq, homotopyColimitCoconeι_eq, Category.assoc, NatTrans.naturality,
    homotopyConstReindexIso_hom_app, Iso.inv_hom_id_app_assoc]
  -- The restriction functor sends the legs of `c` to those of the restricted cocone by definition.
  rfl

private lemma homotopyLimitMap_whisker {F : J ⥤ C} (c : Cone F) {Y : D} (f : Y ⟶ L.obj c.pt) :
    homotopyLimitMap W L LJ' (c.whisker e.functor) f =
      (homotopyConstReindexIso W L LJ' e).inv.app Y ≫
        homotopyLimitMap W L ((Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ') c f := by
  simp only [homotopyLimitMap_eq, homotopyLimitConeπ_eq, ← NatTrans.naturality_assoc,
    homotopyConstReindexIso_inv_app, Category.assoc, Iso.inv_hom_id_app_assoc]
  -- The restriction functor sends the legs of `c` to those of the restricted cone by definition.
  rfl

/-- **Reindexing homotopy colimit cocones.** For an equivalence `e : J' ≌ J` of index categories, a
cocone over `F : J ⥤ C` exhibits a homotopy colimit if and only if its restriction along `e`
does. -/
theorem isHomotopyColimitCocone_whisker_iff {F : J ⥤ C} (c : Cocone F) :
    IsHomotopyColimitCocone W L LJ' (c.whisker e.functor) ↔ IsHomotopyColimitCocone W L LJ c := by
  rw [isHomotopyColimitCocone_iff W L L LJ
    ((Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ') c]
  have h (Y : D) : Function.Bijective (homotopyColimitMap W L LJ' (c.whisker e.functor) (Y := Y)) ↔
      Function.Bijective (homotopyColimitMap W L
        ((Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ') c (Y := Y)) := by
    rw [show homotopyColimitMap W L LJ' (c.whisker e.functor) (Y := Y) =
        ((homotopyConstReindexIso W L LJ' e).app Y).homToEquiv ∘ homotopyColimitMap W L _ c from
      funext (homotopyColimitMap_whisker W L LJ' e c)]
    exact Equiv.comp_bijective _ _
  exact ⟨fun hc ↦ .of_bijective W L _ fun Y ↦ (h Y).1 (hc.bijective W L LJ' Y),
    fun hc ↦ .of_bijective W L LJ' fun Y ↦ (h Y).2 (hc.bijective W L _ Y)⟩

/-- **Reindexing homotopy limit cones.** For an equivalence `e : J' ≌ J` of index categories, a cone
over `F : J ⥤ C` exhibits a homotopy limit if and only if its restriction along `e` does. -/
theorem isHomotopyLimitCone_whisker_iff {F : J ⥤ C} (c : Cone F) :
    IsHomotopyLimitCone W L LJ' (c.whisker e.functor) ↔ IsHomotopyLimitCone W L LJ c := by
  rw [isHomotopyLimitCone_iff W L L LJ ((Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ') c]
  have h (Y : D) : Function.Bijective (homotopyLimitMap W L LJ' (c.whisker e.functor) (Y := Y)) ↔
      Function.Bijective (homotopyLimitMap W L
        ((Functor.whiskeringLeft J' J C).obj e.functor ⋙ LJ') c (Y := Y)) := by
    rw [show homotopyLimitMap W L LJ' (c.whisker e.functor) (Y := Y) =
        ((homotopyConstReindexIso W L LJ' e).app Y).homFromEquiv ∘ homotopyLimitMap W L _ c from
      funext (homotopyLimitMap_whisker W L LJ' e c)]
    exact Equiv.comp_bijective _ _
  exact ⟨fun hc ↦ .of_bijective W L _ fun Y ↦ (h Y).1 (hc.bijective W L LJ' Y),
    fun hc ↦ .of_bijective W L LJ' fun Y ↦ (h Y).2 (hc.bijective W L _ Y)⟩

end CategoryTheory.Localization
