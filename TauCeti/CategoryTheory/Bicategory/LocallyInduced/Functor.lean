/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.Bicategory.LocallyInduced.Basic

/-!
# Mapping locally induced bicategories

A pseudofunctor sends chosen units and binary composites, together with their invertible
comparisons, to induction data in its target. The chosen generators and their composition
remain the same. Applying the pseudofunctor to ambient 2-cells therefore gives a strict
pseudofunctor between the two induced bicategories, even when the ambient pseudofunctor
is not strict.

This separates preservation of induced whiskering and coherence from identifying the image
of the chosen comparison data with a second representation. In particular it applies to
singleton inclusion for represented double-category generators.

The construction uses Mathlib's `PrelaxFunctor.map₂Iso`, `mapId`, and `mapComp`. The locally
induced bicategory follows the transport construction described in `LocallyInduced.Basic`.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂ u h

namespace TauCeti.BicategoryInductionData

open CategoryTheory
open scoped Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {O : Type u} {H : Quiver.{h} O}

/-- Map the ambient images and comparisons of chosen composites along a pseudofunctor.
The generators, chosen units, and chosen binary operation are retained. Its body is exposed
so the ambient endpoints compute in the types of induced 2-cells. -/
@[expose]
def pushforward (I : BicategoryInductionData B O H) (F : B ⥤ᵖ C) :
    BicategoryInductionData C O H where
  obj a := F.obj (I.obj a)
  map f := F.map (I.map f)
  unit := I.unit
  mul := I.mul
  mapUnit a := F.map₂Iso (I.mapUnit a) ≪≫ F.mapId (I.obj a)
  mapMul f g := F.map₂Iso (I.mapMul f g) ≪≫ F.mapComp (I.map f) (I.map g)

variable (I : BicategoryInductionData B O H) (F : B ⥤ᵖ C)

@[simp]
theorem pushforward_obj (a : O) : (I.pushforward F).obj a = F.obj (I.obj a) := (rfl)

@[simp]
theorem pushforward_map {a b : O} (f : @Quiver.Hom O H a b) :
    (I.pushforward F).map f = F.map (I.map f) := (rfl)

@[simp]
theorem pushforward_unit (a : O) : (I.pushforward F).unit a = I.unit a := (rfl)

@[simp]
theorem pushforward_mul {a b c : O} (f : @Quiver.Hom O H a b) (g : @Quiver.Hom O H b c) :
    (I.pushforward F).mul f g = I.mul f g := (rfl)

@[simp]
theorem pushforward_mapUnit (a : O) :
    (I.pushforward F).mapUnit a = F.map₂Iso (I.mapUnit a) ≪≫ F.mapId (I.obj a) := (rfl)

@[simp]
theorem pushforward_mapMul {a b c : O} (f : @Quiver.Hom O H a b) (g : @Quiver.Hom O H b c) :
    (I.pushforward F).mapMul f g =
      F.map₂Iso (I.mapMul f g) ≪≫ F.mapComp (I.map f) (I.map g) := (rfl)

private def mapPrelax : PrelaxFunctor I.Obj (I.pushforward F).Obj where
  obj a := ⟨a.obj⟩
  map f := f
  map₂ η := InducedCategory.homMk (F.map₂ η.hom)
  map₂_id _ := congrArg InducedCategory.homMk (F.map₂_id _)
  map₂_comp η θ := congrArg InducedCategory.homMk (F.map₂_comp η.hom θ.hom)

private theorem pushforward_whiskerLeft {a b c : I.Obj} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    (mapPrelax I F).map₂ (f ◁ η) = eqToHom (by rfl) ≫
      (mapPrelax I F).map f ◁ (mapPrelax I F).map₂ η ≫ eqToHom (by rfl) := by
  apply InducedCategory.hom_ext
  dsimp +instances only [mapPrelax]
  erw [Category.id_comp, Category.comp_id]
  erw [whiskerLeft_hom, whiskerLeft_hom]
  dsimp +instances only [pushforward, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, InducedCategory.homMk_hom]
  simp [Category.assoc]

private theorem pushforward_whiskerRight {a b c : I.Obj} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    (mapPrelax I F).map₂ (η ▷ g) = eqToHom (by rfl) ≫
      (mapPrelax I F).map₂ η ▷ (mapPrelax I F).map g ≫ eqToHom (by rfl) := by
  apply InducedCategory.hom_ext
  dsimp +instances only [mapPrelax]
  erw [Category.id_comp, Category.comp_id]
  erw [whiskerRight_hom, whiskerRight_hom]
  dsimp +instances only [pushforward, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, InducedCategory.homMk_hom]
  simp [Category.assoc]

private theorem map_leftUnitor {a b : I.Obj} (f : a ⟶ b) :
    (mapPrelax I F).map₂ (λ_ f).hom = eqToHom (by rfl) ≫ (λ_ ((mapPrelax I F).map f)).hom := by
  apply InducedCategory.hom_ext
  -- Normalize the induced-category instances as well as their displayed morphisms.
  dsimp +instances only [mapPrelax, pushforward]
  erw [Category.id_comp, leftUnitor_hom_hom, leftUnitor_hom_hom]
  dsimp +instances only [pushforward, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom]
  simp [Category.assoc]
  rfl

private theorem map_rightUnitor {a b : I.Obj} (f : a ⟶ b) :
    (mapPrelax I F).map₂ (ρ_ f).hom = eqToHom (by rfl) ≫ (ρ_ ((mapPrelax I F).map f)).hom := by
  apply InducedCategory.hom_ext
  dsimp +instances only [mapPrelax, pushforward]
  erw [Category.id_comp, rightUnitor_hom_hom, rightUnitor_hom_hom]
  dsimp +instances only [pushforward, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom]
  simp [Category.assoc]
  rfl

private theorem map_associator {a b c d : I.Obj} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (mapPrelax I F).map₂ (α_ f g h).hom = eqToHom (by rfl) ≫
      (α_ ((mapPrelax I F).map f) ((mapPrelax I F).map g) ((mapPrelax I F).map h)).hom ≫
        eqToHom (by rfl) := by
  apply InducedCategory.hom_ext
  dsimp +instances only [mapPrelax, pushforward]
  erw [Category.id_comp, Category.comp_id, associator_hom_hom, associator_hom_hom]
  dsimp +instances only [pushforward, Iso.trans_hom, Iso.trans_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv]
  simp [Category.assoc]
  rfl

/-- Applying an ambient pseudofunctor to 2-cells induces a strict pseudofunctor on the
chosen generators. Strictness here concerns the chosen operations on generators; the ambient
pseudofunctor need not preserve its own identities or composition strictly. The body is
exposed so its object and generator maps compute in dependent 2-cell types. -/
@[expose]
def pushforwardPseudofunctor : StrictPseudofunctor I.Obj (I.pushforward F).Obj :=
  StrictPseudofunctor.mk' {
    obj a := ⟨a.obj⟩
    map f := f
    map₂ η := InducedCategory.homMk (F.map₂ η.hom)
    map₂_id _ := congrArg InducedCategory.homMk (F.map₂_id _)
    map₂_comp η θ := congrArg InducedCategory.homMk (F.map₂_comp η.hom θ.hom)
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left := by exact pushforward_whiskerLeft I F
    map₂_whisker_right := by exact pushforward_whiskerRight I F
    map₂_left_unitor := by exact map_leftUnitor I F
    map₂_right_unitor := by exact map_rightUnitor I F
    map₂_associator := by exact map_associator I F }

@[simp]
theorem pushforwardPseudofunctor_obj (a : I.Obj) :
    (I.pushforwardPseudofunctor F).obj a = ⟨a.obj⟩ := (rfl)

@[simp]
theorem pushforwardPseudofunctor_map {a b : I.Obj} (f : a ⟶ b) :
    (I.pushforwardPseudofunctor F).map f = f := (rfl)

/-- The induced functor applies the ambient pseudofunctor to the underlying 2-cell. -/
@[simp]
theorem pushforwardPseudofunctor_map₂_hom {a b : I.Obj} {f g : a ⟶ b} (η : f ⟶ g) :
    ((I.pushforwardPseudofunctor F).map₂ η).hom = F.map₂ η.hom := (rfl)

/-- Inclusion after the induced strict functor is exactly inclusion followed by the ambient
pseudofunctor, including the identity and composition comparison isomorphisms. -/
theorem pushforwardPseudofunctor_comp_inclusion :
    (I.pushforwardPseudofunctor F).toPseudofunctor.comp (I.pushforward F).inclusion =
      I.inclusion.comp F := by
  dsimp +instances only [pushforwardPseudofunctor, StrictPseudofunctor.mk',
    Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, inclusion,
    mapPrelax, pushforward]
  congr 2
  · funext a
    apply Iso.ext
    erw [PrelaxFunctor.map₂Iso_eqToIso, Iso.refl_trans]
    rfl
  · funext a b c f g
    apply Iso.ext
    erw [PrelaxFunctor.map₂Iso_eqToIso, Iso.refl_trans]
    rfl

/-- Pushing induction data along the identity pseudofunctor recovers the original data. -/
@[simp]
theorem pushforward_id : I.pushforward (Pseudofunctor.id B) = I := by
  cases I
  dsimp +instances only [pushforward, Pseudofunctor.id]
  congr 1
  · funext a
    apply Iso.ext
    dsimp +instances only [PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id,
      Functor.mapIso, Iso.trans]
    simp only [Iso.refl_hom]
    exact Category.comp_id _
  · funext a b c f g
    apply Iso.ext
    dsimp +instances only [PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id,
      Functor.mapIso, Iso.trans]
    simp only [Iso.refl_hom]
    exact Category.comp_id _

/-- Pushing induction data twice agrees with pushing along the composite pseudofunctor. -/
@[simp]
theorem pushforward_comp {E : Type*} [Bicategory E] (G : C ⥤ᵖ E) :
    (I.pushforward F).pushforward G = I.pushforward (F.comp G) := by
  dsimp +instances only [pushforward, Pseudofunctor.comp]
  congr 1
  · funext a
    apply Iso.ext
    dsimp +instances only [PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id,
      Functor.mapIso, Iso.trans]
    simp [Category.assoc]
    rfl
  · funext a b c f g
    apply Iso.ext
    dsimp +instances only [PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, PrelaxFunctor.id, PrelaxFunctorStruct.id,
      Functor.mapIso, Iso.trans]
    simp [Category.assoc]
    rfl

end TauCeti.BicategoryInductionData
