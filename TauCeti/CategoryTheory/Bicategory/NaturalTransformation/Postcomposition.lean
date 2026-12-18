/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import TauCeti.CategoryTheory.Iso.HEq

/-! # Postcomposition of strong transformations and modifications

For arbitrary bicategories and a weak pseudofunctor `H : B ⥤ᵖ C`,
postcomposition sends a strong transformation `F ⟶ G` to a strong
transformation `F.comp H ⟶ G.comp H`. Its components are mapped by `H`,
and its naturality squares retain both composition comparison isomorphisms
of `H`. Naturality, unit and composition coherence hold without strictness.

Mapping modification components gives a functor between the canonical
hom categories. In particular, invertible modifications remain invertible.
The identity and composition comparisons `whiskerRightId` and `whiskerRightComp` have
components `H.mapId` and `H.mapComp`. Together with this hom-category functor they support
the bundled construction in `FunctorBicategory.Postcomposition`.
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

section

variable (H : B ⥤ᵖ C)

/-- Postcomposing the identity strong transformation gives the identity, up to the invertible
modification with components `H.mapId`. -/
def whiskerRightId (F : A ⥤ᵖ B) : H.whiskerRight (𝟙 F) ≅ 𝟙 (F.comp H) :=
  StrongTrans.isoMk (fun a ↦ H.mapId (F.obj a)) (fun {a b} f ↦ by
    have hleft : H.map₂ (λ_ (F.map f)).inv = (λ_ (H.map (F.map f))).inv ≫
        (H.mapId (F.obj a)).inv ▷ H.map (F.map f) ≫
          (H.mapComp (𝟙 (F.obj a)) (F.map f)).inv := by
      simpa only [Pseudofunctor.toLax_toPrelaxFunctor, Pseudofunctor.toLax_mapId,
        Pseudofunctor.toLax_mapComp] using H.toLax.map₂_leftUnitor (F.map f)
    rw [whiskerRight_naturality, whiskerRightNaturality_hom]
    -- Expose the underlying `𝟙 (F.obj _)` and `(F.comp H).map` components.
    change H.map (F.map f) ◁ (H.mapId (F.obj b)).hom ≫
        (ρ_ (H.map (F.map f))).hom ≫ (λ_ (H.map (F.map f))).inv =
      ((H.mapComp (F.map f) (𝟙 (F.obj b))).inv ≫
          H.map₂ ((ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv) ≫
          (H.mapComp (𝟙 (F.obj a)) (F.map f)).hom) ≫
        (H.mapId (F.obj a)).hom ▷ H.map (F.map f)
    simp only [H.map₂_comp, H.map₂_right_unitor, hleft, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id, ← comp_whiskerRight, id_whiskerRight])

@[simp]
theorem whiskerRightId_hom_as_app (F : A ⥤ᵖ B) (a : A) :
    (H.whiskerRightId F).hom.as.app a = (H.mapId (F.obj a)).hom :=
  (rfl)

@[simp]
theorem whiskerRightId_inv_as_app (F : A ⥤ᵖ B) (a : A) :
    (H.whiskerRightId F).inv.as.app a = (H.mapId (F.obj a)).inv :=
  (rfl)

/-- Postcomposing a composite of strong transformations gives the composite of the
postcompositions, up to the invertible modification with components `H.mapComp`. -/
def whiskerRightComp {F G K : A ⥤ᵖ B} (η : F ⟶ G) (θ : G ⟶ K) :
    H.whiskerRight (η ≫ θ) ≅ H.whiskerRight η ≫ H.whiskerRight θ :=
  StrongTrans.isoMk (fun a ↦ H.mapComp (η.app a) (θ.app a)) (fun {a b} f ↦ by
    rw [whiskerRight_naturality, whiskerRightNaturality_hom]
    -- Expose `(η ≫ θ).app _`, `H.whiskerRight _`, and `F.comp H` components directly.
    change H.map (F.map f) ◁ (H.mapComp (η.app b) (θ.app b)).hom ≫
        (α_ (H.map (F.map f)) (H.map (η.app b)) (H.map (θ.app b))).inv ≫
        (H.whiskerRightNaturality η f).hom ▷ H.map (θ.app b) ≫
        (α_ (H.map (η.app a)) (H.map (G.map f)) (H.map (θ.app b))).hom ≫
        H.map (η.app a) ◁ (H.whiskerRightNaturality θ f).hom ≫
        (α_ (H.map (η.app a)) (H.map (θ.app a)) (H.map (K.map f))).inv =
      ((H.mapComp (F.map f) (η.app b ≫ θ.app b)).inv ≫
          H.map₂ ((α_ (F.map f) (η.app b) (θ.app b)).inv ≫
            (η.naturality f).hom ▷ θ.app b ≫ (α_ (η.app a) (G.map f) (θ.app b)).hom ≫
            η.app a ◁ (θ.naturality f).hom ≫ (α_ (η.app a) (θ.app a) (K.map f)).inv) ≫
          (H.mapComp (η.app a ≫ θ.app a) (K.map f)).hom) ≫
        (H.mapComp (η.app a) (θ.app a)).hom ▷ H.map (K.map f)
    simp only [whiskerRightNaturality_hom, H.map₂_comp, H.map₂_associator, map₂_associator_inv,
      H.map₂_whisker_right, H.map₂_whisker_left, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← comp_whiskerRight (H.mapComp (η.app a) (θ.app a)).inv, Iso.inv_hom_id, id_whiskerRight,
      Category.comp_id])

@[simp]
theorem whiskerRightComp_hom_as_app {F G K : A ⥤ᵖ B} (η : F ⟶ G) (θ : G ⟶ K) (a : A) :
    (H.whiskerRightComp η θ).hom.as.app a = (H.mapComp (η.app a) (θ.app a)).hom :=
  (rfl)

@[simp]
theorem whiskerRightComp_inv_as_app {F G K : A ⥤ᵖ B} (η : F ⟶ G) (θ : G ⟶ K) (a : A) :
    (H.whiskerRightComp η θ).inv.as.app a = (H.mapComp (η.app a) (θ.app a)).inv :=
  (rfl)

end

/-- The naturality isomorphism of postcomposition includes both composition comparisons. -/
theorem whiskerRight_naturality_def (H : B ⥤ᵖ C) (η : F ⟶ G) {a b : A} (f : a ⟶ b) :
    (H.whiskerRight η).naturality f =
      (H.mapComp (F.map f) (η.app b)).symm ≪≫ H.map₂Iso (η.naturality f) ≪≫
        H.mapComp (η.app a) (G.map f) := (rfl)

/-- Postcomposition by the identity pseudofunctor fixes a strong transformation. -/
theorem id_whiskerRight_heq (η : F ⟶ G) :
    HEq ((Pseudofunctor.id B).whiskerRight η) η := by
  refine StrongTrans.hext (comp_id F) (comp_id G) (fun _ ↦ HEq.rfl) fun {a b} f ↦ ?_
  refine Iso.hext _ _ rfl rfl ?_
  rw [whiskerRight_naturality, whiskerRightNaturality_hom]
  simp only [id_mapComp, Iso.refl_inv, Iso.refl_hom]
  exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- Postcomposition by a composite agrees with successive postcomposition. -/
theorem comp_whiskerRight_heq {D : Type*} [Bicategory D]
    (H : B ⥤ᵖ C) (K : C ⥤ᵖ D) (η : F ⟶ G) :
    HEq ((H.comp K).whiskerRight η) (K.whiskerRight (H.whiskerRight η)) := by
  refine StrongTrans.hext (comp_assoc F H K).symm (comp_assoc G H K).symm
    (fun _ ↦ HEq.rfl) fun {a b} f ↦ ?_
  refine Iso.hext _ _ rfl rfl ?_
  simp only [whiskerRight_naturality, whiskerRightNaturality_hom]
  simp only [comp_mapComp_inv, comp_mapComp_hom, comp_map₂]
  -- The nested whiskering endpoints agree with the displayed hom category by reduction.
  erw [K.map₂_comp, K.map₂_comp]
  apply heq_of_eq
  repeat' erw [Category.assoc]
  rfl

/-- Postcomposition's genuine composition modification is natural in both inputs. -/
theorem whiskerRightComp_hom_naturality₂ (H : B ⥤ᵖ C)
    {F G K : A ⥤ᵖ B} {η η' : F ⟶ G} {θ θ' : G ⟶ K}
    (m : η ⟶ η') (n : θ ⟶ θ') :
    H.whiskerRight₂ (m ▷ θ ≫ η' ◁ n) ≫ (H.whiskerRightComp η' θ').hom =
      (H.whiskerRightComp η θ).hom ≫
        (H.whiskerRight₂ m ▷ H.whiskerRight θ ≫
          H.whiskerRight η' ◁ H.whiskerRight₂ n) := by
  ext a
  change H.map₂ (m.as.app a ▷ θ.app a ≫ η'.app a ◁ n.as.app a) ≫
    (H.mapComp (η'.app a) (θ'.app a)).hom =
    (H.mapComp (η.app a) (θ.app a)).hom ≫
      (H.map₂ (m.as.app a) ▷ H.map (θ.app a) ≫
        H.map (η'.app a) ◁ H.map₂ (n.as.app a))
  have hn := H.toOplax.mapComp_naturality_right (η'.app a) (n.as.app a)
  have hm := H.toOplax.mapComp_naturality_left (m.as.app a) (θ.app a)
  change H.map₂ (η'.app a ◁ n.as.app a) ≫
    (H.mapComp (η'.app a) (θ'.app a)).hom =
    (H.mapComp (η'.app a) (θ.app a)).hom ≫
      H.map (η'.app a) ◁ H.map₂ (n.as.app a) at hn
  change H.map₂ (m.as.app a ▷ θ.app a) ≫
    (H.mapComp (η'.app a) (θ.app a)).hom =
    (H.mapComp (η.app a) (θ.app a)).hom ≫
      H.map₂ (m.as.app a) ▷ H.map (θ.app a) at hm
  rw [H.map₂_comp, Category.assoc, hn, ← Category.assoc, hm]
  simp only [Category.assoc]

/-- The inverse composition comparison retains the two noninvertible modification inputs. -/
theorem whiskerRightComp_inv_naturality₂ (H : B ⥤ᵖ C)
    {F G K : A ⥤ᵖ B} {η η' : F ⟶ G} {θ θ' : G ⟶ K}
    (m : η ⟶ η') (n : θ ⟶ θ') :
    (H.whiskerRight₂ m ▷ H.whiskerRight θ ≫
        H.whiskerRight η' ◁ H.whiskerRight₂ n) ≫ (H.whiskerRightComp η' θ').inv =
      (H.whiskerRightComp η θ).inv ≫ H.whiskerRight₂ (m ▷ θ ≫ η' ◁ n) := by
  apply (cancel_mono (H.whiskerRightComp η' θ').hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [whiskerRightComp_hom_naturality₂ H m n]
  simp only [Iso.inv_hom_id_assoc]


end CategoryTheory.Pseudofunctor

namespace CategoryTheory.StrictlyUnitaryPseudofunctor

open Bicategory Pseudofunctor Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] (H : StrictlyUnitaryPseudofunctor B C)

/-- Postcomposing and precomposing the identity strong transformation along a strictly unitary
pseudofunctor
agree heterogeneously. -/
theorem whiskerRight_id_heq_whiskerLeft_id :
    HEq (H.toPseudofunctor.whiskerRight (𝟙 (Pseudofunctor.id B)))
      (H.toPseudofunctor.whiskerLeft (𝟙 (Pseudofunctor.id C))) := by
  have heq : (Pseudofunctor.id B).comp H.toPseudofunctor =
      H.toPseudofunctor.comp (Pseudofunctor.id C) :=
    (Pseudofunctor.id_comp H.toPseudofunctor).trans (Pseudofunctor.comp_id H.toPseudofunctor).symm
  refine StrongTrans.hext heq heq (fun a ↦ heq_of_eq (H.map_id a)) (fun {a b} f ↦ ?_)
  refine Iso.hext _ _ (congrArg (H.map f ≫ ·) (H.map_id b))
    (congrArg (· ≫ H.map f) (H.map_id a)) ?_
  have h := Iso.hom_heq_of_heq (congrArg (H.map f ≫ ·) (H.map_id b))
    (congrArg (· ≫ H.map f) (H.map_id a))
    (H.mapComp_symm_trans_map₂Iso_trans_mapComp_heq (Iso.refl f))
  rw [whiskerRight_naturality, whiskerRightNaturality_hom, whiskerLeft_naturality,
    StrongTrans.categoryStruct_id_naturality_hom]
  -- Expose composite/identity pseudofunctors as `H.map` and `𝟙` so `h` matches by definition.
  change HEq
      ((H.toPseudofunctor.mapComp f (𝟙 b)).inv ≫ H.map₂ ((ρ_ f).hom ≫ (λ_ f).inv) ≫
        (H.toPseudofunctor.mapComp (𝟙 a) f).hom)
      ((ρ_ (H.map f)).hom ≫ (λ_ (H.map f)).inv)
  simpa only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_id,
    Iso.refl_hom, Category.id_comp] using h

end CategoryTheory.StrictlyUnitaryPseudofunctor
