/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.IsLimit
public import TauCeti.CategoryTheory.Localization.HomEquiv

/-!
# Homotopy colimit cocones and homotopy limit cones

Let `W` be a morphism property on a category `C`, let `J` be a category, and localize the
functor category `J ⥤ C` at the objectwise morphisms in `W`. This file defines the universal
property of a homotopy colimit cocone and, dually, of a homotopy limit cone. The definition uses
morphisms in the localized diagram category itself, rather than an ordinary colimit or a
postcomposition localization of `J ⥤ C`.

The main results say that these universal properties do not depend on the choices of localization
of `C` and of `J ⥤ C`.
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

/-- The constant-diagram functor followed by localization inverts objectwise weak equivalences. -/
lemma isInvertedBy_const_comp :
    W.IsInvertedBy (Functor.const J ⋙ LJ) := by
  intro X Y f hf
  exact Localization.inverts LJ (W.functorCategory J) _ (fun _ ↦ hf)

/-- The constant-diagram functor between the localized categories. -/
def homotopyConst : D ⥤ DJ :=
  Localization.lift (Functor.const J ⋙ LJ) (isInvertedBy_const_comp W LJ) L

/-- The factorization identifying the localized constant-diagram functor on objects from `C`. -/
def homotopyConstFac : L ⋙ homotopyConst W L LJ ≅ Functor.const J ⋙ LJ :=
  Localization.fac _ _ _

/-- The legs in the localized diagram category of a candidate homotopy colimit cocone. -/
def homotopyColimitCoconeι {F : J ⥤ C} (c : Cocone F) :
    LJ.obj F ⟶ (homotopyConst W L LJ).obj (L.obj c.pt) :=
  LJ.map c.ι ≫ (homotopyConstFac W L LJ).inv.app c.pt

/-- The defining equation for the localized legs of a cocone. -/
lemma homotopyColimitCoconeι_eq {F : J ⥤ C} (c : Cocone F) :
    homotopyColimitCoconeι W L LJ c =
      LJ.map c.ι ≫ (homotopyConstFac W L LJ).inv.app c.pt :=
  (rfl)

/-- Postcomposition with the image of a cocone in the localized diagram category. -/
def homotopyColimitMap {F : J ⥤ C} (c : Cocone F) {Y : D}
    (f : L.obj c.pt ⟶ Y) : LJ.obj F ⟶ (homotopyConst W L LJ).obj Y :=
  homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map f

/-- The defining equation for postcomposition with a localized cocone. -/
lemma homotopyColimitMap_eq {F : J ⥤ C} (c : Cocone F) {Y : D}
    (f : L.obj c.pt ⟶ Y) :
    homotopyColimitMap W L LJ c f =
      homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map f :=
  (rfl)

/-- A cocone exhibits a homotopy colimit when postcomposition with its localized legs induces all
of the stated bijections on morphism types. -/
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

/-- Precomposition with the image of a cone in the localized diagram category. -/
def homotopyLimitMap {F : J ⥤ C} (c : Cone F) {Y : D}
    (f : Y ⟶ L.obj c.pt) : (homotopyConst W L LJ).obj Y ⟶ LJ.obj F :=
  (homotopyConst W L LJ).map f ≫ homotopyLimitConeπ W L LJ c

/-- The defining equation for precomposition with a localized cone. -/
lemma homotopyLimitMap_eq {F : J ⥤ C} (c : Cone F) {Y : D}
    (f : Y ⟶ L.obj c.pt) :
    homotopyLimitMap W L LJ c f =
      (homotopyConst W L LJ).map f ≫ homotopyLimitConeπ W L LJ c :=
  (rfl)

/-- A cone exhibits a homotopy limit when precomposition with its localized legs induces all of
the stated bijections on morphism types. -/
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
      (Localization.uniq L₁ L₂ W).functor ⋙ homotopyConst W L₂ LJ₂ := by
  let e := Localization.compUniqFunctor L₁ L₂ W
  let eJ := Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)
  let H₁ := homotopyConst W L₁ LJ₁
  let H₂ := homotopyConst W L₂ LJ₂
  let E := (Localization.uniq L₁ L₂ W).functor
  let EJ := (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor
  let a₁ : L₁ ⋙ (H₁ ⋙ EJ) ≅ Functor.const J ⋙ LJ₂ :=
    (Functor.associator L₁ H₁ EJ).symm ≪≫
      Functor.isoWhiskerRight (homotopyConstFac W L₁ LJ₁) EJ ≪≫
      Functor.associator (Functor.const J) LJ₁ EJ ≪≫
      Functor.isoWhiskerLeft (Functor.const J) eJ
  let a₂ : L₁ ⋙ (E ⋙ H₂) ≅ Functor.const J ⋙ LJ₂ :=
    (Functor.associator L₁ E H₂).symm ≪≫
      Functor.isoWhiskerRight e H₂ ≪≫ homotopyConstFac W L₂ LJ₂
  letI : Localization.Lifting L₁ W (Functor.const J ⋙ LJ₂) (H₁ ⋙ EJ) := ⟨a₁⟩
  letI : Localization.Lifting L₁ W (Functor.const J ⋙ LJ₂) (E ⋙ H₂) := ⟨a₂⟩
  -- Expose the local abbreviations before applying the lifting API.
  change H₁ ⋙ EJ ≅ E ⋙ H₂
  exact Localization.liftNatIso L₁ W (Functor.const J ⋙ LJ₂) (Functor.const J ⋙ LJ₂)
    (H₁ ⋙ EJ) (E ⋙ H₂) (Iso.refl _)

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

/-- Transport the source of a homotopy-limit Hom bijection. -/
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


/-- The component of the constant-functor comparison at an object coming from `C`. -/
lemma homotopyConstTransportIso_hom_app (X : C) :
    (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).hom.app (L₁.obj X) =
      (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
          ((homotopyConstFac W L₁ LJ₁).hom.app X) ≫
        (Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).hom.app
          ((Functor.const J).obj X) ≫
        (homotopyConstFac W L₂ LJ₂).inv.app X ≫
        (homotopyConst W L₂ LJ₂).map
          ((Localization.compUniqFunctor L₁ L₂ W).inv.app X) := by
  simp [homotopyConstTransportIso, Localization.liftNatIso_hom,
    Localization.liftNatTrans_app, Localization.Lifting.iso, Category.assoc]

/-- The inverse component of the constant-functor comparison at an object coming from `C`. -/
lemma homotopyConstTransportIso_inv_app (X : C) :
    (homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).inv.app (L₁.obj X) =
      (homotopyConst W L₂ LJ₂).map
          ((Localization.compUniqFunctor L₁ L₂ W).hom.app X) ≫
        (homotopyConstFac W L₂ LJ₂).hom.app X ≫
        (Localization.compUniqFunctor LJ₁ LJ₂ (W.functorCategory J)).inv.app
          ((Functor.const J).obj X) ≫
        (Localization.uniq LJ₁ LJ₂ (W.functorCategory J)).functor.map
          ((homotopyConstFac W L₁ LJ₁).inv.app X) := by
  rw [← cancel_mono ((homotopyConstTransportIso W L₁ L₂ LJ₁ LJ₂).hom.app (L₁.obj X)),
    Iso.inv_hom_id_app, homotopyConstTransportIso_hom_app]
  cat_disch

/-- The explicit square transporting a homotopy-colimit Hom map to another localization. -/
lemma homotopyColimitMap_transport {F : J ⥤ C} (c : Cocone F) (Y : D₂)
    (f : L₁.obj c.pt ⟶ (Localization.uniq L₁ L₂ W).inverse.obj Y) :
    homotopyColimitMap W L₂ LJ₂ c (homotopyColimitObjHomEquiv W L₁ L₂ Y f) =
      homotopyColimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y
        (homotopyColimitMap W L₁ LJ₁ c f) := by
  simp only [homotopyColimitObjHomEquiv_eq, homotopyColimitDiagramHomEquiv,
    Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply, Iso.homCongr_apply,
    homotopyColimitMap, homotopyColimitCoconeι, Iso.trans_hom, Functor.map_comp,
    Iso.app_hom, Functor.mapIso_hom, Category.assoc]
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
    IsHomotopyColimitCocone W L₂ LJ₂ c := by
  intro Y
  let e := homotopyColimitObjHomEquiv W L₁ L₂ (X := c.pt) Y
  let eJ := homotopyColimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ (F := F) Y
  refine (Equiv.bijective_comp e (homotopyColimitMap W L₂ LJ₂ c)).mp ?_
  have heq : homotopyColimitMap W L₂ LJ₂ c ∘ e =
      eJ ∘ homotopyColimitMap W L₁ LJ₁ c (Y :=
        (Localization.uniq L₁ L₂ W).inverse.obj Y) := by
    funext f
    exact homotopyColimitMap_transport W L₁ L₂ LJ₁ LJ₂ c Y f
  rw [heq]
  exact eJ.bijective.comp (h _)

/-- The homotopy-colimit universal property is independent of both localization choices. -/
theorem isHomotopyColimitCocone_iff {F : J ⥤ C} (c : Cocone F) :
    IsHomotopyColimitCocone W L₁ LJ₁ c ↔ IsHomotopyColimitCocone W L₂ LJ₂ c :=
  ⟨fun h ↦ h.transport W L₁ L₂ LJ₁ LJ₂ c,
    fun h ↦ h.transport W L₂ L₁ LJ₂ LJ₁ c⟩


/-- The explicit square transporting a homotopy-limit Hom map to another localization. -/
lemma homotopyLimitMap_transport {F : J ⥤ C} (c : Cone F) (Y : D₂)
    (f : (Localization.uniq L₁ L₂ W).inverse.obj Y ⟶ L₁.obj c.pt) :
    homotopyLimitMap W L₂ LJ₂ c (homotopyLimitObjHomEquiv W L₁ L₂ Y f) =
      homotopyLimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ Y
        (homotopyLimitMap W L₁ LJ₁ c f) := by
  simp only [homotopyLimitObjHomEquiv_eq, homotopyLimitDiagramHomEquiv,
    Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply, Iso.homCongr_apply,
    homotopyLimitMap, homotopyLimitConeπ, Iso.trans_inv, Functor.map_comp,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_inv, Category.assoc]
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
    (h : IsHomotopyLimitCone W L₁ LJ₁ c) : IsHomotopyLimitCone W L₂ LJ₂ c := by
  intro Y
  let e := homotopyLimitObjHomEquiv W L₁ L₂ (X := c.pt) Y
  let eJ := homotopyLimitDiagramHomEquiv W L₁ L₂ LJ₁ LJ₂ (F := F) Y
  refine (Equiv.bijective_comp e (homotopyLimitMap W L₂ LJ₂ c)).mp ?_
  have heq : homotopyLimitMap W L₂ LJ₂ c ∘ e =
      eJ ∘ homotopyLimitMap W L₁ LJ₁ c (Y :=
        (Localization.uniq L₁ L₂ W).inverse.obj Y) := by
    funext f
    exact homotopyLimitMap_transport W L₁ L₂ LJ₁ LJ₂ c Y f
  rw [heq]
  exact eJ.bijective.comp (h _)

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

/-- The homotopy-colimit property is invariant under levelwise weak equivalences of diagrams. -/
theorem isHomotopyColimitCocone_precompose_iff {F G : J ⥤ C} (τ : G ⟶ F)
    (hτ : ∀ j, W (τ.app j)) (c : Cocone F) :
    IsHomotopyColimitCocone W L LJ ((Cocone.precompose τ).obj c) ↔
      IsHomotopyColimitCocone W L LJ c := by
  let e := Localization.isoOfHom LJ (W.functorCategory J) τ hτ
  constructor
  · intro h Y
    let E := Iso.homCongr e.symm (Iso.refl ((homotopyConst W L LJ).obj Y))
    apply (Equiv.comp_bijective (homotopyColimitMap W L LJ c) E).mp
    have heq : E ∘ homotopyColimitMap W L LJ c =
        homotopyColimitMap W L LJ ((Cocone.precompose τ).obj c) := by
      funext f
      simp only [Function.comp_apply, E, e, Iso.homCongr_apply, Iso.symm_inv,
        Iso.refl_hom, Category.comp_id]
      exact (homotopyColimitMap_precompose W L LJ τ c f).symm
    rw [heq]
    exact h Y
  · intro h Y
    let E := Iso.homCongr e.symm (Iso.refl ((homotopyConst W L LJ).obj Y))
    have heq : E ∘ homotopyColimitMap W L LJ c =
        homotopyColimitMap W L LJ ((Cocone.precompose τ).obj c) := by
      funext f
      simp only [Function.comp_apply, E, e, Iso.homCongr_apply, Iso.symm_inv,
        Iso.refl_hom, Category.comp_id]
      exact (homotopyColimitMap_precompose W L LJ τ c f).symm
    rw [← heq]
    exact (Equiv.comp_bijective (homotopyColimitMap W L LJ c) E).mpr (h Y)

/-- The localized legs of a cocone extended by a map out of its point. -/
@[simp]
lemma homotopyColimitCoconeι_extend {F : J ⥤ C} (c : Cocone F) {X : C}
    (w : c.pt ⟶ X) :
    homotopyColimitCoconeι W L LJ (c.extend w) =
      homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map (L.map w) := by
  have h := (homotopyConstFac W L LJ).hom.naturality w
  simp only [Functor.comp_map] at h
  have h' : (homotopyConstFac W L LJ).inv.app c.pt ≫
      (homotopyConst W L LJ).map (L.map w) =
      LJ.map ((Functor.const J).map w) ≫ (homotopyConstFac W L LJ).inv.app X := by
    apply (Iso.eq_comp_inv ((homotopyConstFac W L LJ).app X)).2
    simp [Category.assoc, h]
  simp [homotopyColimitCoconeι, Category.assoc, h']

/-- The Hom map of a cocone extended by a map out of its point. -/
@[simp]
lemma homotopyColimitMap_extend {F : J ⥤ C} (c : Cocone F) {X : C}
    (w : c.pt ⟶ X) {Y : D} (f : L.obj X ⟶ Y) :
    homotopyColimitMap W L LJ (c.extend w) f =
      homotopyColimitMap W L LJ c (L.map w ≫ f) := by
  unfold homotopyColimitMap
  rw [homotopyColimitCoconeι_extend]
  simp [Functor.map_comp, Category.assoc]

/-- The homotopy-colimit property is invariant under weak equivalences out of the cocone point. -/
theorem isHomotopyColimitCocone_extend_iff {F : J ⥤ C} (c : Cocone F) {X : C}
    (w : c.pt ⟶ X) (hw : W w) :
    IsHomotopyColimitCocone W L LJ (c.extend w) ↔ IsHomotopyColimitCocone W L LJ c := by
  let e := Localization.isoOfHom L W w hw
  constructor
  · intro h Y
    let E := Iso.homCongr e (Iso.refl Y)
    have heq : homotopyColimitMap W L LJ (c.extend w) ∘ E =
        homotopyColimitMap W L LJ c := by
      funext f
      simp [E, e, homotopyColimitMap_extend, ← Category.assoc]
    rw [← heq]
    exact (Equiv.bijective_comp E (homotopyColimitMap W L LJ (c.extend w))).mpr (h Y)
  · intro h Y
    let E := Iso.homCongr e (Iso.refl Y)
    apply (Equiv.bijective_comp E (homotopyColimitMap W L LJ (c.extend w))).mp
    have heq : homotopyColimitMap W L LJ (c.extend w) ∘ E =
        homotopyColimitMap W L LJ c := by
      funext f
      simp [E, e, homotopyColimitMap_extend, ← Category.assoc]
    rw [heq]
    exact h Y

/-- Postcomposition respects composition of maps out of a homotopy-colimit point. -/
@[simp]
lemma homotopyColimitMap_comp {F : J ⥤ C} (c : Cocone F) {Y Z : D}
    (f : L.obj c.pt ⟶ Y) (g : Y ⟶ Z) :
    homotopyColimitMap W L LJ c (f ≫ g) =
      homotopyColimitMap W L LJ c f ≫ (homotopyConst W L LJ).map g := by
  simp [homotopyColimitMap, Category.assoc]

/-- Postcomposition with the identity returns the localized cocone legs. -/
@[simp]
lemma homotopyColimitMap_id {F : J ⥤ C} (c : Cocone F) :
    homotopyColimitMap W L LJ c (𝟙 (L.obj c.pt)) = homotopyColimitCoconeι W L LJ c := by
  simp [homotopyColimitMap]

namespace IsHomotopyColimitCocone

variable {F : J ⥤ C} {c c' : Cocone F}

/-- The canonical map to another cocone, induced by a homotopy-colimit universal property. -/
def compare (h : IsHomotopyColimitCocone W L LJ c) (d : Cocone F) :
    L.obj c.pt ⟶ L.obj d.pt :=
  desc W L LJ h (homotopyColimitCoconeι W L LJ d)

/-- The canonical comparison is compatible with the localized cocone legs. -/
@[simp]
lemma homotopyColimitCoconeι_comp_map_compare (h : IsHomotopyColimitCocone W L LJ c)
    (d : Cocone F) :
    homotopyColimitCoconeι W L LJ c ≫
        (homotopyConst W L LJ).map (compare W L LJ h d) =
      homotopyColimitCoconeι W L LJ d :=
  desc_spec W L LJ h _

/-- The canonical comparisons between two exhibited homotopy colimits compose to the identity. -/
@[simp]
lemma compare_comp_compare (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') :
    compare W L LJ h c' ≫ compare W L LJ h' c = 𝟙 (L.obj c.pt) := by
  apply (h _).injective
  rw [homotopyColimitMap_comp, homotopyColimitMap_id, homotopyColimitMap,
    homotopyColimitCoconeι_comp_map_compare, homotopyColimitCoconeι_comp_map_compare]

/-- The canonical isomorphism between the localized points of two homotopy-colimit cocones. -/
def comparisonIso (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') : L.obj c.pt ≅ L.obj c'.pt where
  hom := compare W L LJ h c'
  inv := compare W L LJ h' c
  hom_inv_id := compare_comp_compare W L LJ h h'
  inv_hom_id := compare_comp_compare W L LJ h' h

/-- The forward comparison isomorphism is compatible with the localized cocone legs. -/
@[simp]
lemma homotopyColimitCoconeι_comp_map_comparisonIso_hom (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') :
    homotopyColimitCoconeι W L LJ c ≫
        (homotopyConst W L LJ).map (comparisonIso W L LJ h h').hom =
      homotopyColimitCoconeι W L LJ c' :=
  homotopyColimitCoconeι_comp_map_compare W L LJ h c'

/-- The inverse comparison isomorphism is compatible with the localized cocone legs. -/
@[simp]
lemma homotopyColimitCoconeι_comp_map_comparisonIso_inv (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') :
    homotopyColimitCoconeι W L LJ c' ≫
        (homotopyConst W L LJ).map (comparisonIso W L LJ h h').inv =
      homotopyColimitCoconeι W L LJ c :=
  homotopyColimitCoconeι_comp_map_compare W L LJ h' c

/-- A map compatible with both cocones is the canonical comparison. -/
lemma eq_compare_of_homotopyColimitCoconeι_comp (h : IsHomotopyColimitCocone W L LJ c)
    (d : Cocone F)
    (f : L.obj c.pt ⟶ L.obj d.pt)
    (hf : homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map f =
      homotopyColimitCoconeι W L LJ d) :
    f = compare W L LJ h d := by
  apply (h _).injective
  exact hf.trans (homotopyColimitCoconeι_comp_map_compare W L LJ h d).symm

/-- The comparison isomorphism is the unique isomorphism compatible with both cocones. -/
lemma comparisonIso_unique (h : IsHomotopyColimitCocone W L LJ c)
    (h' : IsHomotopyColimitCocone W L LJ c') (e : L.obj c.pt ≅ L.obj c'.pt)
    (he : homotopyColimitCoconeι W L LJ c ≫ (homotopyConst W L LJ).map e.hom =
      homotopyColimitCoconeι W L LJ c') :
    e = comparisonIso W L LJ h h' := by
  apply Iso.ext
  exact eq_compare_of_homotopyColimitCoconeι_comp W L LJ h c' e.hom he

/-- A map compatible with two exhibited homotopy colimits under an objectwise weak
equivalence becomes an isomorphism after localization. Here `τ` is objectwise in `W`, `c` and
`d` are exhibited homotopy colimits, and `q` identifies the precomposed cocone with
`d.extend q`. -/
lemma isIso_map_precompose {F G : J ⥤ C} (τ : G ⟶ F) (hτ : ∀ j, W (τ.app j))
    (c : Cocone F) (hc : IsHomotopyColimitCocone W L LJ c)
    (d : Cocone G) (hd : IsHomotopyColimitCocone W L LJ d) (q : d.pt ⟶ c.pt)
    (hq : (Cocone.precompose τ).obj c = d.extend q) : IsIso (L.map q) := by
  have hpre : IsHomotopyColimitCocone W L LJ ((Cocone.precompose τ).obj c) :=
    (isHomotopyColimitCocone_precompose_iff W L LJ τ hτ c).2 hc
  rw [hq] at hpre
  have he : L.map q = compare W L LJ hd (d.extend q) :=
    eq_compare_of_homotopyColimitCoconeι_comp W L LJ hd (d.extend q) (L.map q)
      (homotopyColimitCoconeι_extend W L LJ d q).symm
  rw [he]
  exact inferInstanceAs (IsIso (comparisonIso W L LJ hd hpre).hom)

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

/-- The homotopy-limit property is invariant under levelwise weak equivalences of diagrams. -/
theorem isHomotopyLimitCone_postcompose_iff {F G : J ⥤ C} (τ : F ⟶ G)
    (hτ : ∀ j, W (τ.app j)) (c : Cone F) :
    IsHomotopyLimitCone W L LJ ((Cone.postcompose τ).obj c) ↔
      IsHomotopyLimitCone W L LJ c := by
  let e := Localization.isoOfHom LJ (W.functorCategory J) τ hτ
  constructor
  · intro h Y
    let E := Iso.homCongr (Iso.refl ((homotopyConst W L LJ).obj Y)) e
    apply (Equiv.comp_bijective (homotopyLimitMap W L LJ c) E).mp
    have heq : E ∘ homotopyLimitMap W L LJ c =
        homotopyLimitMap W L LJ ((Cone.postcompose τ).obj c) := by
      funext f
      simp only [Function.comp_apply, E, e, Iso.homCongr_apply,
        Iso.refl_inv, Category.id_comp]
      exact (homotopyLimitMap_postcompose W L LJ τ c f).symm
    rw [heq]
    exact h Y
  · intro h Y
    let E := Iso.homCongr (Iso.refl ((homotopyConst W L LJ).obj Y)) e
    have heq : E ∘ homotopyLimitMap W L LJ c =
        homotopyLimitMap W L LJ ((Cone.postcompose τ).obj c) := by
      funext f
      simp only [Function.comp_apply, E, e, Iso.homCongr_apply,
        Iso.refl_inv, Category.id_comp]
      exact (homotopyLimitMap_postcompose W L LJ τ c f).symm
    rw [← heq]
    exact (Equiv.comp_bijective (homotopyLimitMap W L LJ c) E).mpr (h Y)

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

/-- The homotopy-limit property is invariant under weak equivalences into the cone point. -/
theorem isHomotopyLimitCone_extend_iff {F : J ⥤ C} (c : Cone F) {X : C}
    (w : X ⟶ c.pt) (hw : W w) :
    IsHomotopyLimitCone W L LJ (c.extend w) ↔ IsHomotopyLimitCone W L LJ c := by
  let e := Localization.isoOfHom L W w hw
  constructor
  · intro h Y
    let E := Iso.homCongr (Iso.refl Y) e
    apply (Equiv.bijective_comp E (homotopyLimitMap W L LJ c)).mp
    have heq : homotopyLimitMap W L LJ c ∘ E =
        homotopyLimitMap W L LJ (c.extend w) := by
      funext f
      simp [E, e, homotopyLimitMap_extend, ← Category.assoc]
    rw [heq]
    exact h Y
  · intro h Y
    let E := Iso.homCongr (Iso.refl Y) e
    have heq : homotopyLimitMap W L LJ c ∘ E =
        homotopyLimitMap W L LJ (c.extend w) := by
      funext f
      simp [E, e, homotopyLimitMap_extend, ← Category.assoc]
    have hc := (Equiv.bijective_comp E (homotopyLimitMap W L LJ c)).mpr (h Y)
    rw [heq] at hc
    exact hc

/-- Precomposition respects composition of maps into a homotopy-limit point. -/
@[simp]
lemma homotopyLimitMap_comp {F : J ⥤ C} (c : Cone F) {Y Z : D}
    (g : Z ⟶ Y) (f : Y ⟶ L.obj c.pt) :
    homotopyLimitMap W L LJ c (g ≫ f) =
      (homotopyConst W L LJ).map g ≫ homotopyLimitMap W L LJ c f := by
  simp [homotopyLimitMap, Category.assoc]

/-- Precomposition with the identity returns the localized cone legs. -/
@[simp]
lemma homotopyLimitMap_id {F : J ⥤ C} (c : Cone F) :
    homotopyLimitMap W L LJ c (𝟙 (L.obj c.pt)) = homotopyLimitConeπ W L LJ c := by
  simp [homotopyLimitMap]

namespace IsHomotopyLimitCone

variable {F : J ⥤ C} {c c' : Cone F}

/-- The canonical map from another cone, induced by a homotopy-limit universal property. -/
def compare (h : IsHomotopyLimitCone W L LJ c) (d : Cone F) :
    L.obj d.pt ⟶ L.obj c.pt :=
  lift W L LJ h (homotopyLimitConeπ W L LJ d)

/-- The canonical comparison is compatible with the localized cone legs. -/
@[simp]
lemma map_compare_comp_homotopyLimitConeπ (h : IsHomotopyLimitCone W L LJ c) (d : Cone F) :
    (homotopyConst W L LJ).map (compare W L LJ h d) ≫
      homotopyLimitConeπ W L LJ c = homotopyLimitConeπ W L LJ d :=
  lift_spec W L LJ h _

/-- The canonical comparisons between two exhibited homotopy limits compose to the identity. -/
@[simp]
lemma compare_comp_compare (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') :
    compare W L LJ h' c ≫ compare W L LJ h c' = 𝟙 (L.obj c.pt) := by
  apply (h _).injective
  rw [homotopyLimitMap_comp, homotopyLimitMap_id, homotopyLimitMap,
    map_compare_comp_homotopyLimitConeπ, map_compare_comp_homotopyLimitConeπ]

/-- The canonical isomorphism between the localized points of two homotopy-limit cones. -/
def comparisonIso (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') : L.obj c.pt ≅ L.obj c'.pt where
  hom := compare W L LJ h' c
  inv := compare W L LJ h c'
  hom_inv_id := compare_comp_compare W L LJ h h'
  inv_hom_id := compare_comp_compare W L LJ h' h

/-- The forward comparison isomorphism is compatible with the localized cone legs. -/
@[simp]
lemma map_comparisonIso_hom_comp_homotopyLimitConeπ (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') :
    (homotopyConst W L LJ).map (comparisonIso W L LJ h h').hom ≫
      homotopyLimitConeπ W L LJ c' = homotopyLimitConeπ W L LJ c :=
  map_compare_comp_homotopyLimitConeπ W L LJ h' c

/-- The inverse comparison isomorphism is compatible with the localized cone legs. -/
@[simp]
lemma map_comparisonIso_inv_comp_homotopyLimitConeπ (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') :
    (homotopyConst W L LJ).map (comparisonIso W L LJ h h').inv ≫
      homotopyLimitConeπ W L LJ c = homotopyLimitConeπ W L LJ c' :=
  map_compare_comp_homotopyLimitConeπ W L LJ h c'

/-- A map compatible with both cones is the canonical comparison. -/
lemma eq_compare_of_map_comp_homotopyLimitConeπ (h : IsHomotopyLimitCone W L LJ c) (d : Cone F)
    (f : L.obj d.pt ⟶ L.obj c.pt)
    (hf : (homotopyConst W L LJ).map f ≫ homotopyLimitConeπ W L LJ c =
      homotopyLimitConeπ W L LJ d) :
    f = compare W L LJ h d := by
  apply (h _).injective
  exact hf.trans (map_compare_comp_homotopyLimitConeπ W L LJ h d).symm

/-- The comparison isomorphism is the unique isomorphism compatible with both cones. -/
lemma comparisonIso_unique (h : IsHomotopyLimitCone W L LJ c)
    (h' : IsHomotopyLimitCone W L LJ c') (e : L.obj c.pt ≅ L.obj c'.pt)
    (he : (homotopyConst W L LJ).map e.hom ≫ homotopyLimitConeπ W L LJ c' =
      homotopyLimitConeπ W L LJ c) :
    e = comparisonIso W L LJ h h' := by
  apply Iso.ext
  exact eq_compare_of_map_comp_homotopyLimitConeπ W L LJ h' c e.hom he

/-- A map compatible with two exhibited homotopy limits under an objectwise weak equivalence
becomes an isomorphism after localization. Here `τ` is objectwise in `W`, `c` and `d` are
exhibited homotopy limits, and `q` identifies the postcomposed cone with `d.extend q`. -/
lemma isIso_map_postcompose {F G : J ⥤ C} (τ : F ⟶ G) (hτ : ∀ j, W (τ.app j))
    (c : Cone F) (hc : IsHomotopyLimitCone W L LJ c)
    (d : Cone G) (hd : IsHomotopyLimitCone W L LJ d) (q : c.pt ⟶ d.pt)
    (hq : (Cone.postcompose τ).obj c = d.extend q) : IsIso (L.map q) := by
  have hpost : IsHomotopyLimitCone W L LJ ((Cone.postcompose τ).obj c) :=
    (isHomotopyLimitCone_postcompose_iff W L LJ τ hτ c).2 hc
  rw [hq] at hpost
  have he : L.map q = compare W L LJ hd (d.extend q) :=
    eq_compare_of_map_comp_homotopyLimitConeπ W L LJ hd (d.extend q) (L.map q)
      (homotopyLimitConeπ_extend W L LJ d q).symm
  rw [he]
  exact inferInstanceAs (IsIso (comparisonIso W L LJ hpost hd).hom)

end IsHomotopyLimitCone

end CategoryTheory.Localization
