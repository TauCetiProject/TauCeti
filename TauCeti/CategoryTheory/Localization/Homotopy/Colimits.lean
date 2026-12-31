/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Localization.HomEquiv
public import TauCeti.CategoryTheory.Localization.LocalizerMorphism
public import TauCeti.CategoryTheory.Yoneda
public import TauCeti.Logic.Equiv.Basic

/-!
# Homotopy colimit cocones and homotopy limit cones

Let `W` be a morphism property on a category `C`, let `J` be a category, and localize the
functor category `J ⥤ C` at the objectwise morphisms in `W`. This file defines the universal
property of a homotopy colimit cocone and, dually, of a homotopy limit cone. The definition uses
morphisms in the localized diagram category itself, rather than an ordinary colimit or a
postcomposition localization of `J ⥤ C`.

These universal properties do not depend on the choices of localization of `C` and of `J ⥤ C`, and
they are invariant under maps of diagrams and of cone points that become invertible in the
localizations. Two homotopy colimit cocones, or homotopy limit cones, over the same diagram have
canonically isomorphic points in the localization of `C`.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge Studies in Advanced
  Mathematics 180, Cambridge University Press, 2019, Definition 2.3.20.
-/

public section

noncomputable section

namespace CategoryTheory.Localization

open CategoryTheory Category Limits

universe vJ uJ vC uC vD uD vDJ uDJ

variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type uC} [Category.{vC} C] (W : MorphismProperty C)
variable {D : Type uD} [Category.{vD} D] {DJ : Type uDJ} [Category.{vDJ} DJ]
variable (L : C ⥤ D) [L.IsLocalization W]
variable (LJ : (J ⥤ C) ⥤ DJ) [LJ.IsLocalization (W.functorCategory J)]

/-- The constant-diagram functor between the localized categories. -/
def homotopyConst : D ⥤ DJ :=
  (constLocalizerMorphism J W).localizedFunctor L LJ

/-- The factorization identifying the localized constant-diagram functor on objects from `C`. -/
def homotopyConstFac : L ⋙ homotopyConst W L LJ ≅ Functor.const J ⋙ LJ :=
  Localization.Lifting.iso L W ((constLocalizerMorphism J W).functor ⋙ LJ)
    ((constLocalizerMorphism J W).localizedFunctor L LJ)

/-- The legs in the localized diagram category of a candidate homotopy colimit cocone. -/
def homotopyColimitCoconeι {F : J ⥤ C} (c : Cocone F) :
    LJ.obj F ⟶ (homotopyConst W L LJ).obj (L.obj c.pt) :=
  LJ.map c.ι ≫ (homotopyConstFac W L LJ).inv.app c.pt

/-- The defining equation for the localized legs of a cocone. -/
lemma homotopyColimitCoconeι_eq {F : J ⥤ C} (c : Cocone F) :
    homotopyColimitCoconeι W L LJ c =
      LJ.map c.ι ≫ (homotopyConstFac W L LJ).inv.app c.pt :=
  (rfl)

/-- Precomposition with the localized legs of a cocone: a map `f` out of the localized point goes to
the legs followed by the image of `f`. -/
def homotopyColimitMap {F : J ⥤ C} (c : Cocone F) {Y : D}
    (f : L.obj c.pt ⟶ Y) : LJ.obj F ⟶ (homotopyConst W L LJ).obj Y :=
  homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map f

/-- The defining equation for precomposition with the localized legs of a cocone. -/
lemma homotopyColimitMap_eq {F : J ⥤ C} (c : Cocone F) {Y : D}
    (f : L.obj c.pt ⟶ Y) :
    homotopyColimitMap W L LJ c f =
      homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map f :=
  (rfl)

/-- A cocone exhibits a homotopy colimit when precomposition with its localized legs is a bijection
from the maps out of the localized point to the maps into the localized constant diagram, for every
target. -/
def IsHomotopyColimitCocone {F : J ⥤ C} (c : Cocone F) : Prop :=
  ∀ Y : D, Function.Bijective (homotopyColimitMap W L LJ c (Y := Y))

/-- Eliminate a homotopy-colimit universal property into its Hom bijections. -/
lemma IsHomotopyColimitCocone.bijective {F : J ⥤ C} {c : Cocone F}
    (h : IsHomotopyColimitCocone W L LJ c) (Y : D) :
    Function.Bijective (homotopyColimitMap W L LJ c (Y := Y)) :=
  h Y

/-- Construct a homotopy-colimit universal property from its Hom bijections. -/
lemma IsHomotopyColimitCocone.of_bijective {F : J ⥤ C} {c : Cocone F}
    (h : ∀ Y : D, Function.Bijective (homotopyColimitMap W L LJ c (Y := Y))) :
    IsHomotopyColimitCocone W L LJ c :=
  h

/-- The legs in the localized diagram category of a candidate homotopy limit cone. -/
def homotopyLimitConeπ {F : J ⥤ C} (c : Cone F) :
    (homotopyConst W L LJ).obj (L.obj c.pt) ⟶ LJ.obj F :=
  (homotopyConstFac W L LJ).hom.app c.pt ≫ LJ.map c.π

/-- The defining equation for the localized legs of a cone. -/
lemma homotopyLimitConeπ_eq {F : J ⥤ C} (c : Cone F) :
    homotopyLimitConeπ W L LJ c =
      (homotopyConstFac W L LJ).hom.app c.pt ≫ LJ.map c.π :=
  (rfl)

/-- Postcomposition with the localized legs of a cone: a map `f` into the localized point goes to
the image of `f` followed by the legs. -/
def homotopyLimitMap {F : J ⥤ C} (c : Cone F) {Y : D}
    (f : Y ⟶ L.obj c.pt) : (homotopyConst W L LJ).obj Y ⟶ LJ.obj F :=
  (homotopyConst W L LJ).map f ≫ homotopyLimitConeπ W L LJ c

/-- The defining equation for postcomposition with the localized legs of a cone. -/
lemma homotopyLimitMap_eq {F : J ⥤ C} (c : Cone F) {Y : D}
    (f : Y ⟶ L.obj c.pt) :
    homotopyLimitMap W L LJ c f =
      (homotopyConst W L LJ).map f ≫ homotopyLimitConeπ W L LJ c :=
  (rfl)

/-- A cone exhibits a homotopy limit when postcomposition with its localized legs is a bijection
from the maps into the localized point to the maps out of the localized constant diagram, for every
source. -/
def IsHomotopyLimitCone {F : J ⥤ C} (c : Cone F) : Prop :=
  ∀ Y : D, Function.Bijective (homotopyLimitMap W L LJ c (Y := Y))

/-- Eliminate a homotopy-limit universal property into its Hom bijections. -/
lemma IsHomotopyLimitCone.bijective {F : J ⥤ C} {c : Cone F}
    (h : IsHomotopyLimitCone W L LJ c) (Y : D) :
    Function.Bijective (homotopyLimitMap W L LJ c (Y := Y)) :=
  h Y

/-- Construct a homotopy-limit universal property from its Hom bijections. -/
lemma IsHomotopyLimitCone.of_bijective {F : J ⥤ C} {c : Cone F}
    (h : ∀ Y : D, Function.Bijective (homotopyLimitMap W L LJ c (Y := Y))) :
    IsHomotopyLimitCone W L LJ c :=
  h

/-- Two maps out of the localized point of a homotopy colimit cocone are equal if their images agree
after the localized legs. -/
lemma IsHomotopyColimitCocone.hom_ext {F : J ⥤ C} {c : Cocone F}
    (h : IsHomotopyColimitCocone W L LJ c) {Y : D} {f g : L.obj c.pt ⟶ Y}
    (hfg : homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map f =
      homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map g) : f = g :=
  (h Y).injective (by rw [homotopyColimitMap_eq, homotopyColimitMap_eq, hfg])

/-- The map induced by a diagram morphism using the homotopy-colimit universal property. -/
def IsHomotopyColimitCocone.desc {F : J ⥤ C} {c : Cocone F}
    (h : IsHomotopyColimitCocone W L LJ c) {Y : D}
    (τ : LJ.obj F ⟶ (homotopyConst W L LJ).obj Y) : L.obj c.pt ⟶ Y :=
  ((h Y).2 τ).choose

/-- The induced homotopy-colimit map has the prescribed image in the localized diagram category. -/
@[simp]
lemma IsHomotopyColimitCocone.desc_spec {F : J ⥤ C} {c : Cocone F}
    (h : IsHomotopyColimitCocone W L LJ c) {Y : D}
    (τ : LJ.obj F ⟶ (homotopyConst W L LJ).obj Y) :
    homotopyColimitMap W L LJ c (IsHomotopyColimitCocone.desc W L LJ h τ) = τ :=
  ((h Y).2 τ).choose_spec

/-- The localized legs of a homotopy colimit cocone followed by the image of the map induced by `τ`
are `τ`. -/
@[reassoc (attr := simp)]
lemma IsHomotopyColimitCocone.homotopyColimitCoconeι_comp_map_desc {F : J ⥤ C} {c : Cocone F}
    (h : IsHomotopyColimitCocone W L LJ c) {Y : D}
    (τ : LJ.obj F ⟶ (homotopyConst W L LJ).obj Y) :
    homotopyColimitCoconeι W L LJ c ≫
        (homotopyConst W L LJ).map (IsHomotopyColimitCocone.desc W L LJ h τ) = τ := by
  rw [← homotopyColimitMap_eq, desc_spec]

/-- The map induced by the image of `f` in the localized diagram category is `f`. -/
-- also top-down (`↓`): bottom-up, `simp` first rewrites the Hom map of an identity or a composite
@[simp, simp↓]
lemma IsHomotopyColimitCocone.desc_homotopyColimitMap {F : J ⥤ C} {c : Cocone F}
    (h : IsHomotopyColimitCocone W L LJ c) {Y : D} (f : L.obj c.pt ⟶ Y) :
    IsHomotopyColimitCocone.desc W L LJ h (homotopyColimitMap W L LJ c f) = f :=
  (h Y).injective (desc_spec W L LJ h _)

/-- Two maps into the localized point of a homotopy limit cone are equal if their images agree
before the localized legs. -/
lemma IsHomotopyLimitCone.hom_ext {F : J ⥤ C} {c : Cone F}
    (h : IsHomotopyLimitCone W L LJ c) {Y : D} {f g : Y ⟶ L.obj c.pt}
    (hfg : (homotopyConst W L LJ).map f ≫ homotopyLimitConeπ W L LJ c =
      (homotopyConst W L LJ).map g ≫ homotopyLimitConeπ W L LJ c) : f = g :=
  (h Y).injective (by rw [homotopyLimitMap_eq, homotopyLimitMap_eq, hfg])

/-- The map induced by a diagram morphism using the homotopy-limit universal property. -/
def IsHomotopyLimitCone.lift {F : J ⥤ C} {c : Cone F}
    (h : IsHomotopyLimitCone W L LJ c) {Y : D}
    (τ : (homotopyConst W L LJ).obj Y ⟶ LJ.obj F) : Y ⟶ L.obj c.pt :=
  ((h Y).2 τ).choose

/-- The induced homotopy-limit map has the prescribed image in the localized diagram category. -/
@[simp]
lemma IsHomotopyLimitCone.lift_spec {F : J ⥤ C} {c : Cone F}
    (h : IsHomotopyLimitCone W L LJ c) {Y : D}
    (τ : (homotopyConst W L LJ).obj Y ⟶ LJ.obj F) :
    homotopyLimitMap W L LJ c (IsHomotopyLimitCone.lift W L LJ h τ) = τ :=
  ((h Y).2 τ).choose_spec

/-- The image of the map induced by `τ` followed by the localized legs of a homotopy limit cone is
`τ`. -/
@[reassoc (attr := simp)]
lemma IsHomotopyLimitCone.map_lift_comp_homotopyLimitConeπ {F : J ⥤ C} {c : Cone F}
    (h : IsHomotopyLimitCone W L LJ c) {Y : D}
    (τ : (homotopyConst W L LJ).obj Y ⟶ LJ.obj F) :
    (homotopyConst W L LJ).map (IsHomotopyLimitCone.lift W L LJ h τ) ≫
        homotopyLimitConeπ W L LJ c = τ := by
  rw [← homotopyLimitMap_eq, lift_spec]

/-- The map induced by the image of `f` in the localized diagram category is `f`. -/
-- also top-down (`↓`): bottom-up, `simp` first rewrites the Hom map of an identity or a composite
@[simp, simp↓]
lemma IsHomotopyLimitCone.lift_homotopyLimitMap {F : J ⥤ C} {c : Cone F}
    (h : IsHomotopyLimitCone W L LJ c) {Y : D} (f : Y ⟶ L.obj c.pt) :
    IsHomotopyLimitCone.lift W L LJ h (homotopyLimitMap W L LJ c f) = f :=
  (h Y).injective (lift_spec W L LJ h _)

universe vD₁ uD₁ vD₂ uD₂ vDJ₁ uDJ₁ vDJ₂ uDJ₂

variable {D₁ : Type uD₁} [Category.{vD₁} D₁] {D₂ : Type uD₂} [Category.{vD₂} D₂]
variable {DJ₁ : Type uDJ₁} [Category.{vDJ₁} DJ₁]
variable {DJ₂ : Type uDJ₂} [Category.{vDJ₂} DJ₂]
variable (L₁ : C ⥤ D₁) [L₁.IsLocalization W] (L₂ : C ⥤ D₂) [L₂.IsLocalization W]
variable (LJ₁ : (J ⥤ C) ⥤ DJ₁) [LJ₁.IsLocalization (W.functorCategory J)]
variable (LJ₂ : (J ⥤ C) ⥤ DJ₂) [LJ₂.IsLocalization (W.functorCategory J)]

/-- Compatibility of the localized constant-diagram functors with the canonical equivalences
between two choices of localization. -/
def homotopyConstTransportIso :
    homotopyConst W L₁ LJ₁ ⋙ (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor ≅
      (Localization.uniq L₁ L₂ W).functor ⋙ homotopyConst W L₂ LJ₂ :=
  (constLocalizerMorphism J W).localizedFunctorUniqIso L₁ L₂ LJ₁ LJ₂

/-- Transport the target of a homotopy-colimit Hom bijection. -/
def homotopyColimitDiagramHomEquiv {F : J ⥤ C} (Y : D₂) :
    (LJ₁.obj F ⟶ (homotopyConst W L₁ LJ₁).obj
      ((Localization.uniq L₁ L₂ W).inverse.obj Y)) ≃
    (LJ₂.obj F ⟶ (homotopyConst W L₂ LJ₂).obj Y) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor).homEquiv.trans
    (Iso.homCongr ((Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).app F)
      ((homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).app
          ((Localization.uniq L₁ L₂ W).inverse.obj Y) ≪≫
        (homotopyConst W L₂ LJ₂).mapIso
          ((Localization.uniq L₁ L₂ W).counitIso.app Y)))

/-- Transport the target of a homotopy-limit Hom bijection. -/
def homotopyLimitDiagramHomEquiv {F : J ⥤ C} (Y : D₂) :
    ((homotopyConst W L₁ LJ₁).obj ((Localization.uniq L₁ L₂ W).inverse.obj Y) ⟶
      LJ₁.obj F) ≃ ((homotopyConst W L₂ LJ₂).obj Y ⟶ LJ₂.obj F) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor).homEquiv.trans
    (Iso.homCongr
      ((homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).app
          ((Localization.uniq L₁ L₂ W).inverse.obj Y) ≪≫
        (homotopyConst W L₂ LJ₂).mapIso
          ((Localization.uniq L₁ L₂ W).counitIso.app Y))
      ((Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).app F))

/-- The transport equivalence for homotopy-colimit Hom types, applied to a map. -/
lemma homotopyColimitDiagramHomEquiv_apply {F : J ⥤ C} (Y : D₂)
    (f : LJ₁.obj F ⟶ (homotopyConst W L₁ LJ₁).obj
      ((Localization.uniq L₁ L₂ W).inverse.obj Y)) :
    homotopyColimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y f =
      (Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).inv.app F ≫
        (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map f ≫
        (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).hom.app
          ((Localization.uniq L₁ L₂ W).inverse.obj Y) ≫
        (homotopyConst W L₂ LJ₂).map ((Localization.uniq L₁ L₂ W).counitIso.hom.app Y) := by
  simp [homotopyColimitDiagramHomEquiv, Functor.FullyFaithful.homEquiv_apply]

/-- The inverse of the transport equivalence for homotopy-colimit Hom types, after the equivalence
between the localized diagram categories. -/
lemma map_homotopyColimitDiagramHomEquiv_symm_apply {F : J ⥤ C} (Y : D₂)
    (g : LJ₂.obj F ⟶ (homotopyConst W L₂ LJ₂).obj Y) :
    (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
        ((homotopyColimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y).symm g) =
      (Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).hom.app F ≫ g ≫
        (homotopyConst W L₂ LJ₂).map ((Localization.uniq L₁ L₂ W).counitIso.inv.app Y) ≫
        (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).inv.app
          ((Localization.uniq L₁ L₂ W).inverse.obj Y) := by
  obtain ⟨f, rfl⟩ := (homotopyColimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y).surjective g
  rw [Equiv.symm_apply_apply, homotopyColimitDiagramHomEquiv_apply]
  simp [← Functor.map_comp_assoc]

/-- The transport equivalence for homotopy-limit Hom types, applied to a map. -/
lemma homotopyLimitDiagramHomEquiv_apply {F : J ⥤ C} (Y : D₂)
    (f : (homotopyConst W L₁ LJ₁).obj ((Localization.uniq L₁ L₂ W).inverse.obj Y) ⟶
      LJ₁.obj F) :
    homotopyLimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y f =
      (homotopyConst W L₂ LJ₂).map ((Localization.uniq L₁ L₂ W).counitIso.inv.app Y) ≫
        (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).inv.app
          ((Localization.uniq L₁ L₂ W).inverse.obj Y) ≫
        (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map f ≫
        (Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).hom.app F := by
  simp [homotopyLimitDiagramHomEquiv, Functor.FullyFaithful.homEquiv_apply]

/-- The inverse of the transport equivalence for homotopy-limit Hom types, after the equivalence
between the localized diagram categories. -/
lemma map_homotopyLimitDiagramHomEquiv_symm_apply {F : J ⥤ C} (Y : D₂)
    (g : (homotopyConst W L₂ LJ₂).obj Y ⟶ LJ₂.obj F) :
    (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
        ((homotopyLimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y).symm g) =
      (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).hom.app
          ((Localization.uniq L₁ L₂ W).inverse.obj Y) ≫
        (homotopyConst W L₂ LJ₂).map ((Localization.uniq L₁ L₂ W).counitIso.hom.app Y) ≫ g ≫
        (Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).inv.app F := by
  obtain ⟨f, rfl⟩ := (homotopyLimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y).surjective g
  rw [Equiv.symm_apply_apply, homotopyLimitDiagramHomEquiv_apply]
  simp [← Functor.map_comp_assoc]

/-- The component of the constant-functor comparison at an object coming from `C`. -/
lemma homotopyConstTransportIso_hom_app (X : C) :
    (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).hom.app (L₁.obj X) =
      (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
          ((homotopyConstFac W L₁ LJ₁).hom.app X) ≫
        (Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).hom.app
          ((Functor.const J).obj X) ≫
        (homotopyConstFac W L₂ LJ₂).inv.app X ≫
        (homotopyConst W L₂ LJ₂).map
          ((Localization.compUniqFunctor L₁ L₂ W).inv.app X) :=
  (constLocalizerMorphism J W).localizedFunctorUniqIso_hom_app L₁ L₂ LJ₁ LJ₂ X

/-- The inverse component of the constant-functor comparison at an object coming from `C`. -/
lemma homotopyConstTransportIso_inv_app (X : C) :
    (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).inv.app (L₁.obj X) =
      (homotopyConst W L₂ LJ₂).map
          ((Localization.compUniqFunctor L₁ L₂ W).hom.app X) ≫
        (homotopyConstFac W L₂ LJ₂).hom.app X ≫
        (Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).inv.app
          ((Functor.const J).obj X) ≫
        (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
          ((homotopyConstFac W L₁ LJ₁).inv.app X) :=
  (constLocalizerMorphism J W).localizedFunctorUniqIso_inv_app L₁ L₂ LJ₁ LJ₂ X

/-- The explicit square transporting a homotopy-colimit Hom map to another localization. -/
lemma homotopyColimitMap_transport {F : J ⥤ C} (c : Cocone F) (Y : D₂)
    (f : L₁.obj c.pt ⟶ (Localization.uniq L₁ L₂ W).inverse.obj Y) :
    homotopyColimitMap W L₂ LJ₂ c (uniqObjHomEquiv W L₁ L₂ Y f) =
      homotopyColimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y
        (homotopyColimitMap W L₁ LJ₁ c f) := by
  simp only [uniqObjHomEquiv_apply, homotopyColimitDiagramHomEquiv_apply, homotopyColimitMap,
    homotopyColimitCoconeι, Functor.map_comp, Category.assoc]
  have hf := (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).hom.naturality f
  simp only [Functor.comp_map] at hf
  rw [reassoc_of% hf, homotopyConstTransportIso_hom_app]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_app_map_assoc]
  rw [reassoc_of% (Localization.compUniqFunctor LJ₁ LJ₂
    (W.functorCategory J)).hom.naturality c.ι]
  simp

/-- The homotopy-colimit universal property transports to any other choices of localization. -/
theorem IsHomotopyColimitCocone.transport {F : J ⥤ C} (c : Cocone F)
    (h : IsHomotopyColimitCocone W L₁ LJ₁ c) :
    IsHomotopyColimitCocone W L₂ LJ₂ c :=
  fun Y ↦ (Equiv.bijective_iff_of_intertwine (uniqObjHomEquiv W L₁ L₂ Y)
    (homotopyColimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y)
    (homotopyColimitMap_transport W L₁ L₂ LJ₁ LJ₂ c Y)).2 (h _)

/-- The homotopy-colimit universal property is independent of both localization choices. -/
theorem isHomotopyColimitCocone_iff {F : J ⥤ C} (c : Cocone F) :
    IsHomotopyColimitCocone W L₁ LJ₁ c ↔ IsHomotopyColimitCocone W L₂ LJ₂ c :=
  ⟨fun h ↦ h.transport W L₁ L₂ LJ₁ LJ₂ c,
    fun h ↦ h.transport W L₂ L₁ LJ₂ LJ₁ c⟩

/-- The explicit square transporting a homotopy-limit Hom map to another localization. -/
lemma homotopyLimitMap_transport {F : J ⥤ C} (c : Cone F) (Y : D₂)
    (f : (Localization.uniq L₁ L₂ W).inverse.obj Y ⟶ L₁.obj c.pt) :
    homotopyLimitMap W L₂ LJ₂ c (uniqHomObjEquiv W L₁ L₂ Y f) =
      homotopyLimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y
        (homotopyLimitMap W L₁ LJ₁ c f) := by
  simp only [uniqHomObjEquiv_apply, homotopyLimitDiagramHomEquiv_apply, homotopyLimitMap,
    homotopyLimitConeπ, Functor.map_comp, Category.assoc]
  have hf := (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).inv.naturality f
  simp only [Functor.comp_map] at hf
  rw [← reassoc_of% hf, homotopyConstTransportIso_inv_app]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_app_map_assoc]
  have hπ := (Localization.compUniqFunctor LJ₁ LJ₂
    (W.functorCategory J)).hom.naturality c.π
  simp only [Functor.comp_map] at hπ
  rw [hπ]
  simp

/-- The homotopy-limit Hom bijection transports a homotopy-limit universal property. -/
theorem IsHomotopyLimitCone.transport {F : J ⥤ C} (c : Cone F)
    (h : IsHomotopyLimitCone W L₁ LJ₁ c) : IsHomotopyLimitCone W L₂ LJ₂ c :=
  fun Y ↦ (Equiv.bijective_iff_of_intertwine (uniqHomObjEquiv W L₁ L₂ Y)
    (homotopyLimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y)
    (homotopyLimitMap_transport W L₁ L₂ LJ₁ LJ₂ c Y)).2 (h _)

/-- The homotopy-limit universal property is independent of both localization choices. -/
theorem isHomotopyLimitCone_iff {F : J ⥤ C} (c : Cone F) :
    IsHomotopyLimitCone W L₁ LJ₁ c ↔ IsHomotopyLimitCone W L₂ LJ₂ c :=
  ⟨fun h ↦ h.transport W L₁ L₂ LJ₁ LJ₂ c,
    fun h ↦ h.transport W L₂ L₁ LJ₂ LJ₁ c⟩

/-- The localized legs of a cocone precomposed by a diagram morphism. -/
@[simp]
lemma homotopyColimitCoconeι_precompose {F G : J ⥤ C} (τ : G ⟶ F) (c : Cocone F) :
    homotopyColimitCoconeι W L LJ ((Cocone.precompose τ).obj c) =
      LJ.map τ ≫ homotopyColimitCoconeι W L LJ c := by
  simp [homotopyColimitCoconeι, Category.assoc]

/-- The Hom map of a cocone precomposed by a diagram morphism. -/
@[simp]
lemma homotopyColimitMap_precompose {F G : J ⥤ C} (τ : G ⟶ F) (c : Cocone F)
    {Y : D} (f : L.obj c.pt ⟶ Y) :
    homotopyColimitMap W L LJ ((Cocone.precompose τ).obj c) f =
      LJ.map τ ≫ homotopyColimitMap W L LJ c f := by
  unfold homotopyColimitMap
  rw [homotopyColimitCoconeι_precompose]
  simp only [Category.assoc]

/-- The homotopy-colimit property is invariant under maps of diagrams that become invertible in the
localized diagram category. -/
theorem isHomotopyColimitCocone_precompose_iff_of_isIso {F G : J ⥤ C} (τ : G ⟶ F)
    [IsIso (LJ.map τ)] (c : Cocone F) :
    IsHomotopyColimitCocone W L LJ ((Cocone.precompose τ).obj c) ↔
      IsHomotopyColimitCocone W L LJ c := by
  refine forall_congr' fun Y ↦ ?_
  rw [show homotopyColimitMap W L LJ ((Cocone.precompose τ).obj c) (Y := Y) =
      (asIso (LJ.map τ)).symm.homFromEquiv ∘ homotopyColimitMap W L LJ c from
    funext fun f ↦ by simp]
  exact Equiv.comp_bijective _ _

/-- The homotopy-colimit property is invariant under levelwise weak equivalences of diagrams. -/
theorem isHomotopyColimitCocone_precompose_iff {F G : J ⥤ C} (τ : G ⟶ F)
    (hτ : ∀ j, W (τ.app j)) (c : Cocone F) :
    IsHomotopyColimitCocone W L LJ ((Cocone.precompose τ).obj c) ↔
      IsHomotopyColimitCocone W L LJ c :=
  have := Localization.inverts LJ (W.functorCategory J) τ hτ
  isHomotopyColimitCocone_precompose_iff_of_isIso W L LJ τ c

/-- The localized legs of a cocone extended by a map out of its point. -/
@[simp]
lemma homotopyColimitCoconeι_extend {F : J ⥤ C} (c : Cocone F) {X : C}
    (w : c.pt ⟶ X) :
    homotopyColimitCoconeι W L LJ (c.extend w) =
      homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map (L.map w) := by
  have h := ((homotopyConstFac W L LJ).inv.naturality w).symm
  simp only [Functor.comp_map] at h
  simp [homotopyColimitCoconeι, Category.assoc, h]

/-- The Hom map of a cocone extended by a map out of its point. -/
@[simp]
lemma homotopyColimitMap_extend {F : J ⥤ C} (c : Cocone F) {X : C}
    (w : c.pt ⟶ X) {Y : D} (f : L.obj X ⟶ Y) :
    homotopyColimitMap W L LJ (c.extend w) f =
      homotopyColimitMap W L LJ c (L.map w ≫ f) := by
  unfold homotopyColimitMap
  rw [homotopyColimitCoconeι_extend]
  simp [Functor.map_comp, Category.assoc]

/-- The homotopy-colimit property is invariant under maps out of the cocone point that become
invertible in the localization. -/
theorem isHomotopyColimitCocone_extend_iff_of_isIso {F : J ⥤ C} (c : Cocone F) {X : C}
    (w : c.pt ⟶ X) [IsIso (L.map w)] :
    IsHomotopyColimitCocone W L LJ (c.extend w) ↔ IsHomotopyColimitCocone W L LJ c := by
  refine forall_congr' fun Y ↦ ?_
  rw [show homotopyColimitMap W L LJ (c.extend w) (Y := Y) =
      homotopyColimitMap W L LJ c ∘ (asIso (L.map w)).symm.homFromEquiv from
    funext fun f ↦ by simp]
  exact Equiv.bijective_comp _ _

/-- The homotopy-colimit property is invariant under weak equivalences out of the cocone point. -/
theorem isHomotopyColimitCocone_extend_iff {F : J ⥤ C} (c : Cocone F) {X : C}
    (w : c.pt ⟶ X) (hw : W w) :
    IsHomotopyColimitCocone W L LJ (c.extend w) ↔ IsHomotopyColimitCocone W L LJ c :=
  have := Localization.inverts L W w hw
  isHomotopyColimitCocone_extend_iff_of_isIso W L LJ c w

/-- The Hom map of a cocone sends a composite `f ≫ g` to the value at `f` followed by the image of
`g`. -/
@[simp]
lemma homotopyColimitMap_comp {F : J ⥤ C} (c : Cocone F) {Y Z : D}
    (f : L.obj c.pt ⟶ Y) (g : Y ⟶ Z) :
    homotopyColimitMap W L LJ c (f ≫ g) =
      homotopyColimitMap W L LJ c f ≫ (homotopyConst W L LJ).map g := by
  simp [homotopyColimitMap, Category.assoc]

/-- The Hom map of a cocone sends the identity to the localized legs. -/
@[simp]
lemma homotopyColimitMap_id {F : J ⥤ C} (c : Cocone F) :
    homotopyColimitMap W L LJ c (𝟙 (L.obj c.pt)) = homotopyColimitCoconeι W L LJ c := by
  simp [homotopyColimitMap]

namespace IsHomotopyColimitCocone

variable {F : J ⥤ C} {c c' : Cocone F}

/-- The map induced by the localized legs of the cocone itself is the identity. -/
@[simp]
lemma desc_homotopyColimitCoconeι (h : IsHomotopyColimitCocone W L LJ c) :
    desc W L LJ h (homotopyColimitCoconeι W L LJ c) = 𝟙 (L.obj c.pt) := by
  rw [← homotopyColimitMap_id, desc_homotopyColimitMap]

/-- The map induced by a composite with the image of `g` is the induced map followed by `g`. -/
@[simp]
lemma desc_comp_homotopyConst_map (h : IsHomotopyColimitCocone W L LJ c) {Y Z : D}
    (τ : LJ.obj F ⟶ (homotopyConst W L LJ).obj Y) (g : Y ⟶ Z) :
    desc W L LJ h (τ ≫ (homotopyConst W L LJ).map g) = desc W L LJ h τ ≫ g :=
  (h Z).injective (by rw [desc_spec, homotopyColimitMap_comp, desc_spec])

/-- The canonical map to another cocone, induced by a homotopy-colimit universal property. -/
def compare (h : IsHomotopyColimitCocone W L LJ c) (d : Cocone F) :
    L.obj c.pt ⟶ L.obj d.pt :=
  desc W L LJ h (homotopyColimitCoconeι W L LJ d)

/-- The canonical comparison of a cocone with itself is the identity. -/
@[simp]
lemma compare_self (h : IsHomotopyColimitCocone W L LJ c) :
    compare W L LJ h c = 𝟙 (L.obj c.pt) :=
  desc_homotopyColimitCoconeι W L LJ h

/-- The canonical comparison is compatible with the localized cocone legs. -/
@[reassoc (attr := simp)]
lemma homotopyColimitCoconeι_comp_map_compare (h : IsHomotopyColimitCocone W L LJ c)
    (d : Cocone F) :
    homotopyColimitCoconeι W L LJ c ≫
        (homotopyConst W L LJ).map (compare W L LJ h d) =
      homotopyColimitCoconeι W L LJ d :=
  desc_spec W L LJ h _

/-- A homotopy colimit cocone corepresents the functor sending `Y` to the maps from the localized
diagram to the localized constant diagram on `Y`. -/
def corepresentableBy (h : IsHomotopyColimitCocone W L LJ c) :
    (homotopyConst W L LJ ⋙ coyoneda.obj (Opposite.op (LJ.obj F))).CorepresentableBy
      (L.obj c.pt) where
  homEquiv := Equiv.ofBijective _ (h _)
  homEquiv_comp g f := homotopyColimitMap_comp W L LJ c f g

/-- The bijection of the corepresentation is the Hom map of the cocone. -/
-- top-down (`↓`): bottom-up, `simp` first unfolds the values of the functor in the type of the
-- equivalence, after which this lemma no longer matches
@[simp↓]
lemma corepresentableBy_homEquiv_apply (h : IsHomotopyColimitCocone W L LJ c) {Y : D}
    (f : L.obj c.pt ⟶ Y) :
    (corepresentableBy W L LJ h).homEquiv f = homotopyColimitMap W L LJ c f :=
  (rfl)

/-- The inverse of the bijection of the corepresentation is the map induced by the universal
property. -/
-- top-down (`↓`): bottom-up, `simp` first unfolds the values of the functor in the type of the
-- equivalence, after which this lemma no longer matches
@[simp↓]
lemma corepresentableBy_homEquiv_symm_apply (h : IsHomotopyColimitCocone W L LJ c) {Y : D}
    (τ : LJ.obj F ⟶ (homotopyConst W L LJ).obj Y) :
    (corepresentableBy W L LJ h).homEquiv.symm τ = desc W L LJ h τ := by
  rw [Equiv.symm_apply_eq, corepresentableBy_homEquiv_apply, desc_spec]

/-- The map induced by the value of the corepresentation at `f` is `f`. -/
-- top-down (`↓`): bottom-up, `simp` first rewrites the value at an identity or a composite
@[simp↓]
lemma desc_corepresentableBy_homEquiv (h : IsHomotopyColimitCocone W L LJ c) {Y : D}
    (f : L.obj c.pt ⟶ Y) :
    desc W L LJ h ((corepresentableBy W L LJ h).homEquiv f) = f := by
  rw [corepresentableBy_homEquiv_apply, desc_homotopyColimitMap]

/-- The canonical isomorphism between the localized points of two homotopy-colimit cocones. -/
def comparisonIso (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') : L.obj c.pt ≅ L.obj c'.pt :=
  (corepresentableBy W L LJ h).uniqueUpToIso (corepresentableBy W L LJ h')

/-- The comparison isomorphism is the canonical comparison. -/
lemma comparisonIso_hom (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') :
    (comparisonIso W L LJ h h').hom = compare W L LJ h c' := by
  apply (corepresentableBy W L LJ h).homEquiv.injective
  rw [comparisonIso, Functor.CorepresentableBy.homEquiv_uniqueUpToIso_hom]
  rw [corepresentableBy_homEquiv_apply, corepresentableBy_homEquiv_apply, homotopyColimitMap_id,
    compare, desc_spec]

/-- The inverse of the comparison isomorphism is the canonical comparison in the other
direction. -/
lemma comparisonIso_inv (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') :
    (comparisonIso W L LJ h h').inv = compare W L LJ h' c := by
  apply (corepresentableBy W L LJ h').homEquiv.injective
  rw [comparisonIso, ← Category.comp_id (Iso.inv _),
    Functor.CorepresentableBy.homEquiv_uniqueUpToIso_inv_comp]
  rw [corepresentableBy_homEquiv_apply, corepresentableBy_homEquiv_apply, homotopyColimitMap_id,
    compare, desc_spec]

/-- The canonical comparisons between two exhibited homotopy colimits compose to the identity. -/
@[reassoc (attr := simp)]
lemma compare_comp_compare (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') :
    compare W L LJ h c' ≫ compare W L LJ h' c = 𝟙 (L.obj c.pt) := by
  rw [← comparisonIso_hom W L LJ h h', ← comparisonIso_inv W L LJ h h', Iso.hom_inv_id]

/-- The forward comparison isomorphism is compatible with the localized cocone legs. -/
@[reassoc (attr := simp)]
lemma homotopyColimitCoconeι_comp_map_comparisonIso_hom (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') :
    homotopyColimitCoconeι W L LJ c ≫
        (homotopyConst W L LJ).map (comparisonIso W L LJ h h').hom =
      homotopyColimitCoconeι W L LJ c' := by
  rw [comparisonIso_hom, homotopyColimitCoconeι_comp_map_compare]

/-- The inverse comparison isomorphism is compatible with the localized cocone legs. -/
@[reassoc (attr := simp)]
lemma homotopyColimitCoconeι_comp_map_comparisonIso_inv (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') :
    homotopyColimitCoconeι W L LJ c' ≫
        (homotopyConst W L LJ).map (comparisonIso W L LJ h h').inv =
      homotopyColimitCoconeι W L LJ c := by
  rw [comparisonIso_inv, homotopyColimitCoconeι_comp_map_compare]

/-- A map compatible with both cocones is the canonical comparison. -/
lemma eq_compare_of_homotopyColimitCoconeι_comp (h : IsHomotopyColimitCocone W L LJ c)
    (d : Cocone F)
    (f : L.obj c.pt ⟶ L.obj d.pt)
    (hf : homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map f =
      homotopyColimitCoconeι W L LJ d) :
    f = compare W L LJ h d :=
  hom_ext W L LJ h
    (hf.trans (homotopyColimitCoconeι_comp_map_compare W L LJ h d).symm)

/-- The comparison isomorphism is the unique isomorphism compatible with both cocones. -/
lemma comparisonIso_unique (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') (e : L.obj c.pt ≅ L.obj c'.pt)
    (he : homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map e.hom =
      homotopyColimitCoconeι W L LJ c') :
    e = comparisonIso W L LJ h h' := by
  apply Iso.ext
  rw [comparisonIso_hom]
  exact eq_compare_of_homotopyColimitCoconeι_comp W L LJ h c' e.hom he

/-- Let `c` and `d` be homotopy colimit cocones over `F` and `G`, and let `τ : G ⟶ F` become
invertible in the localized diagram category, for instance because it is objectwise in `W`. A map
`q` of cocone points which identifies the precomposed cocone with `d.extend q` becomes an
isomorphism after localization. -/
lemma isIso_map_of_precompose_eq_extend {F G : J ⥤ C} (τ : G ⟶ F) [IsIso (LJ.map τ)]
    (c : Cocone F) (hc : IsHomotopyColimitCocone W L LJ c)
    (d : Cocone G) (hd : IsHomotopyColimitCocone W L LJ d) (q : d.pt ⟶ c.pt)
    (hq : (Cocone.precompose τ).obj c = d.extend q) : IsIso (L.map q) := by
  have hpre := (isHomotopyColimitCocone_precompose_iff_of_isIso W L LJ τ c).2 hc
  rw [hq] at hpre
  rw [eq_compare_of_homotopyColimitCoconeι_comp W L LJ hd (d.extend q) (L.map q)
    (homotopyColimitCoconeι_extend W L LJ d q).symm, ← comparisonIso_hom W L LJ hd hpre]
  infer_instance

end IsHomotopyColimitCocone

/-- The localized legs of a cone postcomposed by a diagram morphism. -/
@[simp]
lemma homotopyLimitConeπ_postcompose {F G : J ⥤ C} (τ : F ⟶ G) (c : Cone F) :
    homotopyLimitConeπ W L LJ ((Cone.postcompose τ).obj c) =
      homotopyLimitConeπ W L LJ c ≫ LJ.map τ := by
  simp [homotopyLimitConeπ, Category.assoc]

/-- The Hom map of a cone postcomposed by a diagram morphism. -/
@[simp]
lemma homotopyLimitMap_postcompose {F G : J ⥤ C} (τ : F ⟶ G) (c : Cone F)
    {Y : D} (f : Y ⟶ L.obj c.pt) :
    homotopyLimitMap W L LJ ((Cone.postcompose τ).obj c) f =
      homotopyLimitMap W L LJ c f ≫ LJ.map τ := by
  unfold homotopyLimitMap
  rw [homotopyLimitConeπ_postcompose]
  simp only [Category.assoc]

/-- The homotopy-limit property is invariant under maps of diagrams that become invertible in the
localized diagram category. -/
theorem isHomotopyLimitCone_postcompose_iff_of_isIso {F G : J ⥤ C} (τ : F ⟶ G)
    [IsIso (LJ.map τ)] (c : Cone F) :
    IsHomotopyLimitCone W L LJ ((Cone.postcompose τ).obj c) ↔
      IsHomotopyLimitCone W L LJ c := by
  refine forall_congr' fun Y ↦ ?_
  rw [show homotopyLimitMap W L LJ ((Cone.postcompose τ).obj c) (Y := Y) =
      (asIso (LJ.map τ)).homToEquiv ∘ homotopyLimitMap W L LJ c from
    funext fun f ↦ by simp]
  exact Equiv.comp_bijective _ _

/-- The homotopy-limit property is invariant under levelwise weak equivalences of diagrams. -/
theorem isHomotopyLimitCone_postcompose_iff {F G : J ⥤ C} (τ : F ⟶ G)
    (hτ : ∀ j, W (τ.app j)) (c : Cone F) :
    IsHomotopyLimitCone W L LJ ((Cone.postcompose τ).obj c) ↔
      IsHomotopyLimitCone W L LJ c :=
  have := Localization.inverts LJ (W.functorCategory J) τ hτ
  isHomotopyLimitCone_postcompose_iff_of_isIso W L LJ τ c

/-- The localized legs of a cone extended by a map into its point. -/
@[simp]
lemma homotopyLimitConeπ_extend {F : J ⥤ C} (c : Cone F) {X : C}
    (w : X ⟶ c.pt) :
    homotopyLimitConeπ W L LJ (c.extend w) =
      (homotopyConst W L LJ).map (L.map w) ≫ homotopyLimitConeπ W L LJ c := by
  have h := (homotopyConstFac W L LJ).hom.naturality w
  simp only [Functor.comp_map] at h
  simp only [homotopyLimitConeπ, Cone.extend, Functor.map_comp, ← Category.assoc, h]

/-- The Hom map of a cone extended by a map into its point. -/
@[simp]
lemma homotopyLimitMap_extend {F : J ⥤ C} (c : Cone F) {X : C}
    (w : X ⟶ c.pt) {Y : D} (f : Y ⟶ L.obj X) :
    homotopyLimitMap W L LJ (c.extend w) f =
      homotopyLimitMap W L LJ c (f ≫ L.map w) := by
  unfold homotopyLimitMap
  rw [homotopyLimitConeπ_extend]
  simp [Functor.map_comp, Category.assoc]

/-- The homotopy-limit property is invariant under maps into the cone point that become invertible
in the localization. -/
theorem isHomotopyLimitCone_extend_iff_of_isIso {F : J ⥤ C} (c : Cone F) {X : C}
    (w : X ⟶ c.pt) [IsIso (L.map w)] :
    IsHomotopyLimitCone W L LJ (c.extend w) ↔ IsHomotopyLimitCone W L LJ c := by
  refine forall_congr' fun Y ↦ ?_
  rw [show homotopyLimitMap W L LJ (c.extend w) (Y := Y) =
      homotopyLimitMap W L LJ c ∘ (asIso (L.map w)).homToEquiv from
    funext fun f ↦ by simp]
  exact Equiv.bijective_comp _ _

/-- The homotopy-limit property is invariant under weak equivalences into the cone point. -/
theorem isHomotopyLimitCone_extend_iff {F : J ⥤ C} (c : Cone F) {X : C}
    (w : X ⟶ c.pt) (hw : W w) :
    IsHomotopyLimitCone W L LJ (c.extend w) ↔ IsHomotopyLimitCone W L LJ c :=
  have := Localization.inverts L W w hw
  isHomotopyLimitCone_extend_iff_of_isIso W L LJ c w

/-- The Hom map of a cone sends a composite `g ≫ f` to the image of `g` followed by the value at
`f`. -/
@[simp]
lemma homotopyLimitMap_comp {F : J ⥤ C} (c : Cone F) {Y Z : D}
    (g : Z ⟶ Y) (f : Y ⟶ L.obj c.pt) :
    homotopyLimitMap W L LJ c (g ≫ f) =
      (homotopyConst W L LJ).map g ≫ homotopyLimitMap W L LJ c f := by
  simp [homotopyLimitMap, Category.assoc]

/-- The Hom map of a cone sends the identity to the localized legs. -/
@[simp]
lemma homotopyLimitMap_id {F : J ⥤ C} (c : Cone F) :
    homotopyLimitMap W L LJ c (𝟙 (L.obj c.pt)) = homotopyLimitConeπ W L LJ c := by
  simp [homotopyLimitMap]

namespace IsHomotopyLimitCone

variable {F : J ⥤ C} {c c' : Cone F}

/-- The map induced by the localized legs of the cone itself is the identity. -/
@[simp]
lemma lift_homotopyLimitConeπ (h : IsHomotopyLimitCone W L LJ c) :
    lift W L LJ h (homotopyLimitConeπ W L LJ c) = 𝟙 (L.obj c.pt) := by
  rw [← homotopyLimitMap_id, lift_homotopyLimitMap]

/-- The map induced by a composite with the image of `g` is `g` followed by the induced map. -/
@[simp]
lemma lift_homotopyConst_map_comp (h : IsHomotopyLimitCone W L LJ c) {Y Z : D}
    (g : Z ⟶ Y) (τ : (homotopyConst W L LJ).obj Y ⟶ LJ.obj F) :
    lift W L LJ h ((homotopyConst W L LJ).map g ≫ τ) = g ≫ lift W L LJ h τ :=
  (h Z).injective (by rw [lift_spec, homotopyLimitMap_comp, lift_spec])

/-- The canonical map from another cone, induced by a homotopy-limit universal property. -/
def compare (h : IsHomotopyLimitCone W L LJ c) (d : Cone F) :
    L.obj d.pt ⟶ L.obj c.pt :=
  lift W L LJ h (homotopyLimitConeπ W L LJ d)

/-- The canonical comparison of a cone with itself is the identity. -/
@[simp]
lemma compare_self (h : IsHomotopyLimitCone W L LJ c) :
    compare W L LJ h c = 𝟙 (L.obj c.pt) :=
  lift_homotopyLimitConeπ W L LJ h

/-- The canonical comparison is compatible with the localized cone legs. -/
@[reassoc (attr := simp)]
lemma map_compare_comp_homotopyLimitConeπ (h : IsHomotopyLimitCone W L LJ c) (d : Cone F) :
    (homotopyConst W L LJ).map (compare W L LJ h d) ≫
      homotopyLimitConeπ W L LJ c = homotopyLimitConeπ W L LJ d :=
  lift_spec W L LJ h _

/-- A homotopy limit cone represents the functor sending `Y` to the maps from the localized constant
diagram on `Y` to the localized diagram. -/
def representableBy (h : IsHomotopyLimitCone W L LJ c) :
    ((homotopyConst W L LJ).op ⋙ yoneda.obj (LJ.obj F)).RepresentableBy (L.obj c.pt) :=
  Functor.IsRepresentedBy.representableBy (x := homotopyLimitConeπ W L LJ c) ⟨fun {Y} ↦ h Y⟩

/-- The bijection of the representation is the Hom map of the cone. -/
-- top-down (`↓`): bottom-up, `simp` first unfolds the values of the functor in the type of the
-- equivalence, after which this lemma no longer matches
@[simp↓]
lemma representableBy_homEquiv_apply (h : IsHomotopyLimitCone W L LJ c) {Y : D}
    (f : Y ⟶ L.obj c.pt) :
    (representableBy W L LJ h).homEquiv f = homotopyLimitMap W L LJ c f := by
  rw [representableBy, Functor.IsRepresentedBy.representableBy_homEquiv_apply, homotopyLimitMap_eq]
  simp

/-- The inverse of the bijection of the representation is the map induced by the universal
property. -/
-- top-down (`↓`): bottom-up, `simp` first unfolds the values of the functor in the type of the
-- equivalence, after which this lemma no longer matches
@[simp↓]
lemma representableBy_homEquiv_symm_apply (h : IsHomotopyLimitCone W L LJ c) {Y : D}
    (τ : (homotopyConst W L LJ).obj Y ⟶ LJ.obj F) :
    (representableBy W L LJ h).homEquiv.symm τ = lift W L LJ h τ := by
  rw [Equiv.symm_apply_eq, representableBy_homEquiv_apply, lift_spec]

/-- The map induced by the value of the representation at `f` is `f`. -/
-- top-down (`↓`): bottom-up, `simp` first rewrites the value at an identity or a composite
@[simp↓]
lemma lift_representableBy_homEquiv (h : IsHomotopyLimitCone W L LJ c) {Y : D}
    (f : Y ⟶ L.obj c.pt) :
    lift W L LJ h ((representableBy W L LJ h).homEquiv f) = f := by
  rw [representableBy_homEquiv_apply, lift_homotopyLimitMap]

/-- The canonical isomorphism between the localized points of two homotopy-limit cones. -/
def comparisonIso (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') : L.obj c.pt ≅ L.obj c'.pt :=
  (representableBy W L LJ h).uniqueUpToIso (representableBy W L LJ h')

/-- The comparison isomorphism is the canonical comparison. -/
lemma comparisonIso_hom (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') :
    (comparisonIso W L LJ h h').hom = compare W L LJ h' c := by
  apply (representableBy W L LJ h').homEquiv.injective
  rw [comparisonIso, Functor.RepresentableBy.homEquiv_uniqueUpToIso_hom]
  rw [representableBy_homEquiv_apply, representableBy_homEquiv_apply, homotopyLimitMap_id,
    compare, lift_spec]

/-- The inverse of the comparison isomorphism is the canonical comparison in the other
direction. -/
lemma comparisonIso_inv (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') :
    (comparisonIso W L LJ h h').inv = compare W L LJ h c' := by
  apply (representableBy W L LJ h).homEquiv.injective
  rw [comparisonIso, ← Category.id_comp (Iso.inv _),
    Functor.RepresentableBy.homEquiv_comp_uniqueUpToIso_inv]
  rw [representableBy_homEquiv_apply, representableBy_homEquiv_apply, homotopyLimitMap_id,
    compare, lift_spec]

/-- The canonical comparisons between two exhibited homotopy limits compose to the identity. -/
@[reassoc (attr := simp)]
lemma compare_comp_compare (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') :
    compare W L LJ h' c ≫ compare W L LJ h c' = 𝟙 (L.obj c.pt) := by
  rw [← comparisonIso_hom W L LJ h h', ← comparisonIso_inv W L LJ h h', Iso.hom_inv_id]

/-- The forward comparison isomorphism is compatible with the localized cone legs. -/
@[reassoc (attr := simp)]
lemma map_comparisonIso_hom_comp_homotopyLimitConeπ (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') :
    (homotopyConst W L LJ).map (comparisonIso W L LJ h h').hom ≫
      homotopyLimitConeπ W L LJ c' = homotopyLimitConeπ W L LJ c := by
  rw [comparisonIso_hom, map_compare_comp_homotopyLimitConeπ]

/-- The inverse comparison isomorphism is compatible with the localized cone legs. -/
@[reassoc (attr := simp)]
lemma map_comparisonIso_inv_comp_homotopyLimitConeπ (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') :
    (homotopyConst W L LJ).map (comparisonIso W L LJ h h').inv ≫
      homotopyLimitConeπ W L LJ c = homotopyLimitConeπ W L LJ c' := by
  rw [comparisonIso_inv, map_compare_comp_homotopyLimitConeπ]

/-- A map compatible with both cones is the canonical comparison. -/
lemma eq_compare_of_map_comp_homotopyLimitConeπ (h : IsHomotopyLimitCone W L LJ c) (d : Cone F)
    (f : L.obj d.pt ⟶ L.obj c.pt)
    (hf : (homotopyConst W L LJ).map f ≫ homotopyLimitConeπ W L LJ c =
      homotopyLimitConeπ W L LJ d) :
    f = compare W L LJ h d :=
  hom_ext W L LJ h
    (hf.trans (map_compare_comp_homotopyLimitConeπ W L LJ h d).symm)

/-- The comparison isomorphism is the unique isomorphism compatible with both cones. -/
lemma comparisonIso_unique (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') (e : L.obj c.pt ≅ L.obj c'.pt)
    (he : (homotopyConst W L LJ).map e.hom ≫ homotopyLimitConeπ W L LJ c' =
      homotopyLimitConeπ W L LJ c) :
    e = comparisonIso W L LJ h h' := by
  apply Iso.ext
  rw [comparisonIso_hom]
  exact eq_compare_of_map_comp_homotopyLimitConeπ W L LJ h' c e.hom he

/-- Let `c` and `d` be homotopy limit cones over `F` and `G`, and let `τ : F ⟶ G` become
invertible in the localized diagram category, for instance because it is objectwise in `W`. A map
`q` of cone points which identifies the postcomposed cone with `d.extend q` becomes an isomorphism
after localization. -/
lemma isIso_map_of_postcompose_eq_extend {F G : J ⥤ C} (τ : F ⟶ G) [IsIso (LJ.map τ)]
    (c : Cone F) (hc : IsHomotopyLimitCone W L LJ c)
    (d : Cone G) (hd : IsHomotopyLimitCone W L LJ d) (q : c.pt ⟶ d.pt)
    (hq : (Cone.postcompose τ).obj c = d.extend q) : IsIso (L.map q) := by
  have hpost := (isHomotopyLimitCone_postcompose_iff_of_isIso W L LJ τ c).2 hc
  rw [hq] at hpost
  rw [eq_compare_of_map_comp_homotopyLimitConeπ W L LJ hd (d.extend q) (L.map q)
    (homotopyLimitConeπ_extend W L LJ d q).symm, ← comparisonIso_hom W L LJ hpost hd]
  infer_instance

end IsHomotopyLimitCone

end CategoryTheory.Localization
