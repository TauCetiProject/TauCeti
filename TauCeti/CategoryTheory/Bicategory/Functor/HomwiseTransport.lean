/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Transporting pseudofunctor structure along local natural isomorphisms

Keep the object map of a pseudofunctor and replace each hom-category functor by
a naturally isomorphic functor. Its unit and composition comparisons transport
along the components of these local isomorphisms. The construction retains all
weak source and target associators and unitors.

This is the generic transport needed to exchange the two tensor-arrow normal
forms in a cubical tensor pseudofunctor. No monoidal or strictness assumption is
used in the construction itself.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C)
  (M : (a b : B) → (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b))
  (e : ∀ a b, F.mapFunctor a b ≅ M a b)

/-- The transported whole unit comparison. -/
def homwiseMapId (a : B) : (M a a).obj (𝟙 a) ≅ 𝟙 (F.obj a) :=
  ((e a a).app (𝟙 a)).symm ≪≫ F.mapId a

/-- The transported whole composition comparison, with right then left whiskering. -/
def homwiseMapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (M a c).obj (f ≫ g) ≅ (M a b).obj f ≫ (M b c).obj g :=
  ((e a c).app (f ≫ g)).symm ≪≫ F.mapComp f g ≪≫
    whiskerRightIso ((e a b).app f) (F.map g) ≪≫
      whiskerLeftIso ((M a b).obj f) ((e b c).app g)

/-- The morphism of the transported unit, without unfolding local functor bundles. -/
@[simp]
theorem homwiseMapId_hom (a : B) :
    (F.homwiseMapId M e a).hom = (e a a).inv.app (𝟙 a) ≫ (F.mapId a).hom := by
  unfold homwiseMapId
  rfl

/-- The morphism of the transported compositor, retaining both local components. -/
@[simp]
theorem homwiseMapComp_hom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (F.homwiseMapComp M e f g).hom =
      (e a c).inv.app (f ≫ g) ≫ (F.mapComp f g).hom ≫
        (e a b).hom.app f ▷ F.map g ≫ (M a b).obj f ◁ (e b c).hom.app g := by
  unfold homwiseMapComp
  rfl

/-- The inverse unit comparison first applies the native inverse, then the local component. -/
@[simp]
theorem homwiseMapId_inv (a : B) :
    (F.homwiseMapId M e a).inv = (F.mapId a).inv ≫ (e a a).hom.app (𝟙 a) := by
  unfold homwiseMapId
  rfl

/-- The inverse transported compositor reverses its four comparison components. -/
@[simp]
theorem homwiseMapComp_inv {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (F.homwiseMapComp M e f g).inv =
      (M a b).obj f ◁ (e b c).inv.app g ≫
        (e a b).inv.app f ▷ F.map g ≫ (F.mapComp f g).inv ≫
          (e a c).hom.app (f ≫ g) := by
  unfold homwiseMapComp
  dsimp only [PrelaxFunctor.mapFunctor] at e ⊢
  -- The local natural isomorphism is indexed by mapFunctor, while the native
  -- compositor is indexed by map. Expose their definitionally equal endpoints
  -- before the category simplifier reassociates the inverse fourfold composite.
  change (((M a b).obj f ◁ (e b c).inv.app g ≫
    (e a b).inv.app f ▷ F.map g) ≫ (F.mapComp f g).inv) ≫
      (e a c).hom.app (f ≫ g) = _
  simp only [Category.assoc]

/-- Left naturality of the transported compositor. -/
@[reassoc]
theorem homwiseMapComp_naturality_left {a b c : B} {f f' : a ⟶ b}
    (η : f ⟶ f') (g : b ⟶ c) :
    (M a c).map (η ▷ g) ≫ (F.homwiseMapComp M e f' g).hom =
      (F.homwiseMapComp M e f g).hom ≫ (M a b).map η ▷ (M b c).obj g := by
  simp only [homwiseMapComp_hom]
  dsimp only [PrelaxFunctor.mapFunctor] at e ⊢
  -- Move the composite component through the source cell by naturality.
  have hn := (e a c).inv.naturality (η ▷ g)
  have he := (e a b).hom.naturality η
  simp only [← Category.assoc, hn]
  simp only [Category.assoc, F.map₂_whisker_right, Iso.inv_hom_id_assoc]
  simp only [← comp_whiskerRight_assoc, he]
  -- The remaining square exchanges the cell with the second local component.
  simp only [comp_whiskerRight, Category.assoc]
  have hex : (M a b).obj f ◁ (e b c).hom.app g ≫
      (M a b).map η ▷ (M b c).obj g =
      (M a b).map η ▷ F.map g ≫ (M a b).obj f' ◁ (e b c).hom.app g :=
    whisker_exchange _ _
  rw [← hex]

/-- Right naturality of the transported compositor. -/
@[reassoc]
theorem homwiseMapComp_naturality_right {a b c : B} (f : a ⟶ b)
    {g g' : b ⟶ c} (η : g ⟶ g') :
    (M a c).map (f ◁ η) ≫ (F.homwiseMapComp M e f g').hom =
      (F.homwiseMapComp M e f g).hom ≫ (M a b).obj f ◁ (M b c).map η := by
  simp only [homwiseMapComp_hom]
  dsimp only [PrelaxFunctor.mapFunctor] at e ⊢
  -- Naturality moves the source cell past the composite and second components.
  have hn := (e a c).inv.naturality (f ◁ η)
  have he := (e b c).hom.naturality η
  simp only [← Category.assoc, hn]
  simp only [Category.assoc, F.map₂_whisker_left, Iso.inv_hom_id_assoc]
  simp only [whisker_exchange_assoc, ← whiskerLeft_comp, he]

/-- Transport respects the weak left-unitor equation. -/
theorem homwiseMapId_leftUnitor {a b : B} (f : a ⟶ b) :
    (M a b).map (λ_ f).hom =
      (F.homwiseMapComp M e (𝟙 a) f).hom ≫
        (F.homwiseMapId M e a).hom ▷ (M a b).obj f ≫
          (λ_ ((M a b).obj f)).hom := by
  simp only [homwiseMapComp_hom, homwiseMapId_hom]
  dsimp only [PrelaxFunctor.mapFunctor] at e ⊢
  -- Transport the source unitor, then cancel the two unit components.
  have hn := (NatIso.naturality_1 (e a b) (λ_ f).hom).symm
  simp only [hn, F.map₂_left_unitor, Category.assoc, comp_whiskerRight]
  simp only [← whisker_exchange_assoc]
  simp only [← comp_whiskerRight_assoc, Iso.hom_inv_id_app_assoc]
  -- The target unitor is natural in the surviving local component.
  simp only [whisker_exchange_assoc, leftUnitor_naturality]

/-- Transport respects the weak right-unitor equation. -/
theorem homwiseMapId_rightUnitor {a b : B} (f : a ⟶ b) :
    (M a b).map (ρ_ f).hom =
      (F.homwiseMapComp M e f (𝟙 b)).hom ≫
        (M a b).obj f ◁ (F.homwiseMapId M e b).hom ≫
          (ρ_ ((M a b).obj f)).hom := by
  simp only [homwiseMapComp_hom, homwiseMapId_hom]
  dsimp only [PrelaxFunctor.mapFunctor] at e ⊢
  -- Transport the source unitor and cancel the two unit components.
  have hn := (NatIso.naturality_1 (e a b) (ρ_ f).hom).symm
  simp only [hn, F.map₂_right_unitor, Category.assoc]
  simp only [← whisker_exchange_assoc]
  simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id_app_assoc]
  simp only [rightUnitor_naturality]

/-- Transport respects the weak associator equation for three composable arrows. -/
theorem homwiseMapComp_associator {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (M a d).map (α_ f g h).hom ≫ (F.homwiseMapComp M e f (g ≫ h)).hom ≫
        (M a b).obj f ◁ (F.homwiseMapComp M e g h).hom =
      (F.homwiseMapComp M e (f ≫ g) h).hom ≫
        (F.homwiseMapComp M e f g).hom ▷ (M c d).obj h ≫
          (α_ ((M a b).obj f) ((M b c).obj g) ((M c d).obj h)).hom := by
  simp only [homwiseMapComp_hom]
  dsimp only [PrelaxFunctor.mapFunctor] at e ⊢
  -- Move the composite local component through the source associator.
  have hn := (e a d).inv.naturality (α_ f g h).hom
  simp only [← Category.assoc, hn]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  -- Cancel the middle local isomorphism and expose the native compositor.
  simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id_app_assoc]
  simp only [whiskerLeft_comp, Category.assoc]
  simp only [← whisker_exchange_assoc ((e a b).hom.app f) (F.mapComp g h).hom]
  -- Apply the native pseudofunctor associator equation and cancel its comparisons.
  simp only [F.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc]
  -- Exchange disjoint components to cancel the other composite isomorphism.
  simp only [whisker_exchange_assoc ((e a c).inv.app (f ≫ g)) ((e c d).hom.app h)]
  simp only [← comp_whiskerRight_assoc, Iso.hom_inv_id_app, id_whiskerRight,
    Category.id_comp]
  -- Naturality in each slot identifies the remaining target associator.
  simp only [comp_whiskerRight, Category.assoc, whisker_exchange_assoc,
    associator_naturality_left_assoc, associator_naturality_middle_assoc,
    associator_naturality_right]

/-- Replace all local functors by naturally isomorphic ones, retaining weak coherence. -/
@[expose]
def transportOfHomIso : B ⥤ᵖ C :=
  Pseudofunctor.mkOfOplax
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors F.obj M
      mapId := fun a => (F.homwiseMapId M e a).hom
      mapComp := fun f g => (F.homwiseMapComp M e f g).hom
      mapComp_naturality_left := F.homwiseMapComp_naturality_left M e
      mapComp_naturality_right := F.homwiseMapComp_naturality_right M e
      map₂_associator := F.homwiseMapComp_associator M e
      map₂_leftUnitor := F.homwiseMapId_leftUnitor M e
      map₂_rightUnitor := F.homwiseMapId_rightUnitor M e }
    { mapIdIso := F.homwiseMapId M e
      mapCompIso := F.homwiseMapComp M e }

/-- Local transport retains the prescribed object map. -/
@[simp]
theorem transportOfHomIso_obj (a : B) :
    (F.transportOfHomIso M e).obj a = F.obj a := by
  unfold transportOfHomIso
  rfl

/-- The transported arrow map is the prescribed local functor's object map. -/
@[simp]
theorem transportOfHomIso_map {a b : B} (f : a ⟶ b) :
    (F.transportOfHomIso M e).map f = (M a b).obj f := by
  unfold transportOfHomIso
  rfl

/-- The transported two-cell map is the prescribed local functor's morphism map. -/
@[simp]
theorem transportOfHomIso_map₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (F.transportOfHomIso M e).map₂ η = (M a b).map η := by
  unfold transportOfHomIso
  rfl

/-- The complete local hom-functor is the prescribed replacement functor. -/
@[simp]
theorem transportOfHomIso_mapFunctor (a b : B) :
    (F.transportOfHomIso M e).mapFunctor a b = M a b := by
  unfold transportOfHomIso
  rfl

/-- Transport has the complete specified unit comparison, including its inverse. -/
@[simp]
theorem transportOfHomIso_mapId (a : B) :
    (F.transportOfHomIso M e).mapId a = F.homwiseMapId M e a := by
  unfold transportOfHomIso
  rfl

/-- Transport has the complete specified compositor, including all local components. -/
@[simp]
theorem transportOfHomIso_mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (F.transportOfHomIso M e).mapComp f g = F.homwiseMapComp M e f g := by
  unfold transportOfHomIso
  rfl

/-- The transported unit morphism is the inverse local component followed by the unit. -/
@[simp]
theorem transportOfHomIso_mapId_hom (a : B) :
    ((F.transportOfHomIso M e).mapId a).hom =
      (e a a).inv.app (𝟙 a) ≫ (F.mapId a).hom := by
  rw [F.transportOfHomIso_mapId M e a, F.homwiseMapId_hom M e a]

/-- The transported compositor morphism displays all four local comparison components. -/
@[simp]
theorem transportOfHomIso_mapComp_hom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((F.transportOfHomIso M e).mapComp f g).hom =
      (e a c).inv.app (f ≫ g) ≫ (F.mapComp f g).hom ≫
        (e a b).hom.app f ▷ F.map g ≫ (M a b).obj f ◁ (e b c).hom.app g := by
  rw [F.transportOfHomIso_mapComp M e f g, F.homwiseMapComp_hom M e f g]

end CategoryTheory.Pseudofunctor
