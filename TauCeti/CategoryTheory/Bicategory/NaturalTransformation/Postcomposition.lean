/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-! # Postcomposition of strong transformations and modifications

For arbitrary bicategories and a weak pseudofunctor `H : B ⥤ᵖ C`,
postcomposition sends a strong transformation `F ⟶ G` to a strong
transformation `F.comp H ⟶ G.comp H`. Its components are mapped by `H`,
and its naturality squares retain both composition comparison isomorphisms
of `H`. Naturality, unit and composition coherence hold without strictness.

Mapping modification components gives a functor between the canonical
hom categories. In particular, invertible modifications remain invertible.
The further identity/composition comparisons needed to bundle an entire
postcomposition pseudofunctor are separate from this hom-category functor.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]
  {F G : A ⥤ᵖ B}
/-- The naturality isomorphism after postcomposition by a weak pseudofunctor. -/
def whiskerRightNaturality (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B}
    (η : Pseudofunctor.StrongTrans F G)
    {a b : A} (f : a ⟶ b) :
    H.map (F.map f) ≫ H.map (η.app b) ≅ H.map (η.app a) ≫ H.map (G.map f) :=
  (H.mapComp (F.map f) (η.app b)).symm ≪≫ H.map₂Iso (η.naturality f) ≪≫
    H.mapComp (η.app a) (G.map f)

/-- The forward naturality map keeps both weak composition comparisons. -/
@[simp]
theorem whiskerRightNaturality_hom (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B}
    (η : Pseudofunctor.StrongTrans F G) {a b : A} (f : a ⟶ b) :
    (H.whiskerRightNaturality η f).hom =
      (H.mapComp (F.map f) (η.app b)).inv ≫ H.map₂ (η.naturality f).hom ≫
        (H.mapComp (η.app a) (G.map f)).hom := (rfl)

/-- The inverse naturality map reverses the pasting and all comparison maps. -/
@[simp]
theorem whiskerRightNaturality_inv (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B}
    (η : Pseudofunctor.StrongTrans F G) {a b : A} (f : a ⟶ b) :
    (H.whiskerRightNaturality η f).inv =
      (H.mapComp (η.app a) (G.map f)).inv ≫ H.map₂ (η.naturality f).inv ≫
        (H.mapComp (F.map f) (η.app b)).hom := by
  -- Inverting the transitive isomorphism reverses its factors and leaves a left bracket.
  change ((H.mapComp (η.app a) (G.map f)).inv ≫ H.map₂ (η.naturality f).inv) ≫
    (H.mapComp (F.map f) (η.app b)).hom = _
  exact Category.assoc _ _ _

/-- The actual postcomposition pasting is natural in every source two-cell. -/
theorem whiskerRightNaturality_naturality (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B}
    (η : Pseudofunctor.StrongTrans F G)
    {a b : A} {f g : a ⟶ b} (θ : f ⟶ g) :
    H.map₂ (F.map₂ θ) ▷ H.map (η.app b) ≫ (whiskerRightNaturality H η g).hom =
      (whiskerRightNaturality H η f).hom ≫ H.map (η.app a) ◁ H.map₂ (G.map₂ θ) := by
  have h := congrArg (fun m =>
    (H.mapComp (F.map f) (η.app b)).inv ≫ H.map₂ m ≫
      (H.mapComp (η.app a) (G.map g)).hom) (η.naturality_naturality θ)
  simpa only [H.map₂_comp, H.map₂_whisker_right, H.map₂_whisker_left,
    whiskerRightNaturality, Iso.trans_hom, Iso.symm_hom, H.map₂Iso_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- Applying a weak pseudofunctor to modification components preserves their square. -/
theorem whiskerRightNaturality_modification (H : B ⥤ᵖ C)
    {F G : A ⥤ᵖ B}
    {η θ : Pseudofunctor.StrongTrans F G} (m : Pseudofunctor.StrongTrans.Modification η θ)
    {a b : A} (f : a ⟶ b) :
    H.map (F.map f) ◁ H.map₂ (m.app b) ≫ (whiskerRightNaturality H θ f).hom =
      (whiskerRightNaturality H η f).hom ≫ H.map₂ (m.app a) ▷ H.map (G.map f) := by
  have h := congrArg (fun n =>
    (H.mapComp (F.map f) (η.app b)).inv ≫ H.map₂ n ≫
      (H.mapComp (θ.app a) (G.map f)).hom) (m.naturality f)
  simpa only [H.map₂_comp, H.map₂_whisker_right, H.map₂_whisker_left,
    whiskerRightNaturality, Iso.trans_hom, Iso.symm_hom, H.map₂Iso_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- Unit coherence uses the actual unit comparisons of the composite pseudofunctors. -/
theorem whiskerRightNaturality_id (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B}
    (η : Pseudofunctor.StrongTrans F G) (a : A) :
    (whiskerRightNaturality H η (𝟙 a)).hom ≫ H.map (η.app a) ◁ ((G.comp H).mapId a).hom =
      ((F.comp H).mapId a).hom ▷ H.map (η.app a) ≫
        (λ_ (H.map (η.app a))).hom ≫ (ρ_ (H.map (η.app a))).inv := by
  have h := congrArg (fun n =>
    (H.mapComp (F.map (𝟙 a)) (η.app a)).inv ≫ H.map₂ n ≫
      (H.mapComp (η.app a) (𝟙 (G.obj a))).hom ≫
        H.map (η.app a) ◁ (H.mapId (G.obj a)).hom) (η.naturality_id a)
  have hrho : H.map₂ (ρ_ (η.app a)).inv = (ρ_ (H.map (η.app a))).inv ≫
      H.map (η.app a) ◁ (H.mapId (G.obj a)).inv ≫
        (H.mapComp (η.app a) (𝟙 (G.obj a))).inv := by
    simpa only [Pseudofunctor.toLax_toPrelaxFunctor, Pseudofunctor.toLax_mapId,
      Pseudofunctor.toLax_mapComp] using H.toLax.map₂_rightUnitor (η.app a)
  -- Expand the composite pseudofunctor's unit comparison, retaining H.mapId.
  change (whiskerRightNaturality H η (𝟙 a)).hom ≫
      H.map (η.app a) ◁ (H.map₂ (G.mapId a).hom ≫ (H.mapId (G.obj a)).hom) =
    (H.map₂ (F.mapId a).hom ≫ (H.mapId (F.obj a)).hom) ▷ H.map (η.app a) ≫
      (λ_ (H.map (η.app a))).hom ≫ (ρ_ (H.map (η.app a))).inv
  simpa only [H.map₂_comp, H.map₂_whisker_right, H.map₂_whisker_left,
    H.map₂_left_unitor, hrho, whiskerRightNaturality,
    Iso.trans_hom, Iso.symm_hom, H.map₂Iso_hom, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    whiskerLeft_inv_hom] using h

/-- Composition coherence for the actual composite pseudofunctors. -/
theorem whiskerRightNaturality_comp (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B}
    (η : Pseudofunctor.StrongTrans F G)
    {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (whiskerRightNaturality H η (f ≫ g)).hom ≫
      H.map (η.app a) ◁ ((G.comp H).mapComp f g).hom =
        ((F.comp H).mapComp f g).hom ▷ H.map (η.app c) ≫
          (α_ _ _ _).hom ≫ H.map (F.map f) ◁ (whiskerRightNaturality H η g).hom ≫
            (α_ _ _ _).inv ≫ (whiskerRightNaturality H η f).hom ▷ H.map (G.map g) ≫
              (α_ _ _ _).hom := by
  have h := congrArg (fun n =>
    (H.mapComp (F.map (f ≫ g)) (η.app c)).inv ≫ H.map₂ n ≫
      (H.mapComp (η.app a) (G.map f ≫ G.map g)).hom ≫
        H.map (η.app a) ◁ (H.mapComp (G.map f) (G.map g)).hom)
      (η.naturality_comp f g)
  -- Expand only the two composite mapComp fields into mapped inner and outer comparisons.
  change (whiskerRightNaturality H η (f ≫ g)).hom ≫ H.map (η.app a) ◁
      (H.map₂ (G.mapComp f g).hom ≫ (H.mapComp (G.map f) (G.map g)).hom) =
    (H.map₂ (F.mapComp f g).hom ≫ (H.mapComp (F.map f) (F.map g)).hom) ▷
      H.map (η.app c) ≫ (α_ _ _ _).hom ≫
        H.map (F.map f) ◁ (whiskerRightNaturality H η g).hom ≫
          (α_ _ _ _).inv ≫ (whiskerRightNaturality H η f).hom ▷ H.map (G.map g) ≫
            (α_ _ _ _).hom
  simpa only [H.map₂_comp, H.map₂_whisker_right, H.map₂_whisker_left,
    H.map₂_associator, map₂_associator_inv, whiskerRightNaturality,
    Iso.trans_hom, Iso.symm_hom, H.map₂Iso_hom, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    whiskerLeft_inv_hom] using h

/-- Postcompose a canonical strong transformation by an arbitrary weak pseudofunctor. -/
@[expose]
def whiskerRight (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B} (η : Pseudofunctor.StrongTrans F G) :
    F.comp H ⟶ G.comp H where
  app a := H.map (η.app a)
  naturality f := whiskerRightNaturality H η f
  naturality_naturality θ := whiskerRightNaturality_naturality H η θ
  naturality_id a := whiskerRightNaturality_id H η a
  naturality_comp f g := whiskerRightNaturality_comp H η f g

/-- The postcomposed transformation has the mapped original components. -/
@[simp]
theorem whiskerRight_app (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B} (η : F ⟶ G) (a : A) :
    (H.whiskerRight η).app a = H.map (η.app a) :=
  (rfl)

/-- Its naturality isomorphism is the actual weak comparison pasting. -/
@[simp]
theorem whiskerRight_naturality (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B}
    (η : F ⟶ G) {a b : A} (f : a ⟶ b) :
    (H.whiskerRight η).naturality f = H.whiskerRightNaturality η f :=
  (rfl)

/-- Postcompose an actual modification using the canonical strong transformation bundles. -/
def whiskerRightModification (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B}
    {η θ : Pseudofunctor.StrongTrans F G}
    (m : Pseudofunctor.StrongTrans.Modification η θ) :
    Pseudofunctor.StrongTrans.Modification (whiskerRight H η) (whiskerRight H θ) where
  app a := H.map₂ (m.app a)
  naturality f := whiskerRightNaturality_modification H m f

/-- A postcomposed modification has the mapped original components. -/
@[simp]
theorem whiskerRightModification_app (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B}
    {η θ : Pseudofunctor.StrongTrans F G}
    (m : Pseudofunctor.StrongTrans.Modification η θ) (a : A) :
    (H.whiskerRightModification m).app a = H.map₂ (m.app a) := (rfl)

/-- The mapped modification as a morphism in the canonical hom category. -/
def whiskerRight₂ (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B} {η θ : F ⟶ G} (m : η ⟶ θ) :
    whiskerRight H η ⟶ whiskerRight H θ :=
  ⟨whiskerRightModification H m.as⟩

/-- The mapped modification has the mapped original two-cell components. -/
@[simp]
theorem whiskerRight₂_as_app (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B}
    {η θ : F ⟶ G} (m : η ⟶ θ) (a : A) :
    (H.whiskerRight₂ m).as.app a = H.map₂ (m.as.app a) :=
  (rfl)

/-- Mapping modification components preserves identities strictly. -/
@[simp]
theorem whiskerRight₂_id (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    whiskerRight₂ H (𝟙 η) = 𝟙 (whiskerRight H η) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  exact H.map₂_id (η.app a)

/-- Mapping modification components preserves vertical composition strictly. -/
@[simp]
theorem whiskerRight₂_comp (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B} {η θ ι : F ⟶ G}
    (m : η ⟶ θ) (n : θ ⟶ ι) : whiskerRight₂ H (m ≫ n) = whiskerRight₂ H m ≫ whiskerRight₂ H n := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  exact H.map₂_comp (m.as.app a) (n.as.app a)

/-- Weak postcomposition gives an actual functor on each canonical hom category. -/
@[expose]
def whiskerRightHomFunctor (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B} :
    (F ⟶ G) ⥤ (F.comp H ⟶ G.comp H) where
  obj := whiskerRight H
  map := whiskerRight₂ H
  map_id := whiskerRight₂_id H
  map_comp := whiskerRight₂_comp H

/-- The hom functor acts on objects by postcomposing the strong transformation. -/
@[simp]
theorem whiskerRightHomFunctor_obj (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (H.whiskerRightHomFunctor (F := F) (G := G)).obj η = H.whiskerRight η := (rfl)

/-- The hom functor acts on morphisms by the canonical mapped modification. -/
@[simp]
theorem whiskerRightHomFunctor_map (H : B ⥤ᵖ C) {F G : A ⥤ᵖ B}
    {η θ : F ⟶ G} (m : η ⟶ θ) :
    (H.whiskerRightHomFunctor (F := F) (G := G)).map m = H.whiskerRight₂ m := (rfl)

end CategoryTheory.Pseudofunctor
