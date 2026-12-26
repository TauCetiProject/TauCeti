/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import TauCeti.CategoryTheory.Monoidal.Center.RegularBimodule
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-!
# Composition of regular-bimodule endofunctors

The bimodule endofunctors of the regular bimodule form a monoidal category under ordinary
composition.  With Mathlib's convention for endofunctor composition, `F ⊗ G` has underlying
functor `F.toFunctor ⋙ G.toFunctor`: first `F`, then `G`.  This is the convention for which
tensoring on the right is monoidal.

The equivalence between the Drinfeld centre and regular-bimodule endofunctors is upgraded to a
monoidal equivalence.  Consequently it identifies the groups of invertible isomorphism classes.

For the fusion-category interpretation, [eno10, §2.1] assumes an algebraically closed field of
characteristic zero and semisimple module categories.  Proposition 7.1(ii) identifies the second
homotopy group of the Brauer--Picard classifying space with invertible objects of the centre by
viewing `C` as its regular bimodule.  The construction below needs only a monoidal category and
packages the underlying endofunctor equivalence; it does not formalize the Brauer--Picard higher
groupoid.

## References

* [P. Etingof, D. Nikshych, V. Ostrik, *Fusion categories and homotopy theory*][eno10], §2.1,
  §4.1, and Proposition 7.1.
-/

public section

universe v u

namespace CategoryTheory.Functor

open MonoidalCategory
open MonoidalRightAction

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalRightAction C D]
  {D' : Type*} [Category* D'] [MonoidalRightAction C D']
  {D'' : Type*} [Category* D''] [MonoidalRightAction C D'']

namespace LaxRightLinear

variable (C D) in
/-- The identity functor is lax right-linear, with identity lineators. -/
@[simps]
instance id : (𝟭 D).LaxRightLinear C where
  μᵣ _ _ := 𝟙 _

variable (F : D ⥤ D') (G : D' ⥤ D'') [F.LaxRightLinear C] [G.LaxRightLinear C]

/-- The composite of lax right-linear functors is lax right-linear. -/
@[simps]
instance comp : (F ⋙ G).LaxRightLinear C where
  μᵣ d c := μᵣ G (F.obj d) c ≫ G.map (μᵣ F d c)
  μᵣ_naturality_right d _ _ f := by simp [← G.map_comp, -Functor.map_comp]
  μᵣ_naturality_left f c := by simp [← G.map_comp, -Functor.map_comp]
  μᵣ_associativity d c c' := by
    simp [← G.map_comp, -Functor.map_comp, ← μᵣ_associativity_assoc G]
  μᵣ_unitality d := by simp [← G.map_comp, ← μᵣ_unitality]

end LaxRightLinear

namespace OplaxRightLinear

variable (C D) in
/-- The identity functor is oplax right-linear, with identity lineators. -/
@[simps]
instance id : (𝟭 D).OplaxRightLinear C where
  δᵣ _ _ := 𝟙 _

variable (F : D ⥤ D') (G : D' ⥤ D'') [F.OplaxRightLinear C] [G.OplaxRightLinear C]

/-- The composite of oplax right-linear functors is oplax right-linear. -/
@[simps]
instance comp : (F ⋙ G).OplaxRightLinear C where
  δᵣ d c := G.map (δᵣ F d c) ≫ δᵣ G (F.obj d) c
  δᵣ_naturality_right d _ _ f := by simp [← G.map_comp_assoc]
  δᵣ_naturality_left f c := by simp [← G.map_comp_assoc]
  δᵣ_associativity d c c' := by
    simp [← G.map_comp_assoc, -Functor.map_comp, ← δᵣ_naturality_left_assoc]
  δᵣ_unitality_inv d := by simp

end OplaxRightLinear

namespace RightLinear

open LaxRightLinear OplaxRightLinear

variable (C D) in
/-- The identity functor is right-linear, with identity lineators. -/
instance id : (𝟭 D).RightLinear C where
  μᵣ_comp_δᵣ _ _ := Category.id_comp _
  δᵣ_comp_μᵣ _ _ := Category.id_comp _

variable (F : D ⥤ D') (G : D' ⥤ D'') [F.RightLinear C] [G.RightLinear C]

/-- The composite of right-linear functors is right-linear. -/
instance comp : (F ⋙ G).RightLinear C where
  μᵣ_comp_δᵣ d c := by simp [← G.map_comp_assoc]
  δᵣ_comp_μᵣ d c := by simp [← G.map_comp]

end RightLinear

end CategoryTheory.Functor

namespace TauCeti.RegularBimoduleFunctor

open CategoryTheory MonoidalCategory
open Functor.LeftLinear Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] endofunctorMonoidalCategory

/-- Composition of regular-bimodule endofunctors, in Mathlib's diagrammatic order. -/
@[reducible, expose, simps! toFunctor]
def tensorObj (F G : RegularBimoduleFunctor C) : RegularBimoduleFunctor C where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  leftLinear := Functor.LeftLinear.comp F.toFunctor G.toFunctor
  rightLinear := Functor.RightLinear.comp F.toFunctor G.toFunctor
  μₗ_whiskerRight_μᵣ c m d := by
    simp only [Functor.comp_obj, Functor.comp_map, Functor.LaxLeftLinear.comp_μₗ,
      Functor.LaxRightLinear.comp_μᵣ, comp_whiskerRight, Category.assoc]
    have h :=
      selfRightAction_μᵣ_naturality_left (F := G.toFunctor) (μₗ F.toFunctor c m) d
    dsimp only [selfLeftAction_actionObj] at h
    slice_lhs 2 3 => rw [h]
    simp only [Category.assoc, ← G.toFunctor.map_comp]
    rw [F.μₗ_whiskerRight_μᵣ]
    simp only [G.toFunctor.map_comp]
    rw [G.μₗ_whiskerRight_μᵣ_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have h' := selfLeftAction_μₗ_naturality_right
      (F := G.toFunctor) c (μᵣ F.toFunctor m d)
    dsimp only [selfRightAction_actionObj] at h'
    slice_rhs 3 4 => rw [h']
    simp only [Category.assoc]

/-- The identity regular-bimodule endofunctor. -/
@[reducible, expose, simps! toFunctor]
def tensorUnit : RegularBimoduleFunctor C where
  toFunctor := 𝟭 C
  leftLinear := Functor.LeftLinear.id C C
  rightLinear := Functor.RightLinear.id C C
  μₗ_whiskerRight_μᵣ _ _ _ := by simp

@[simp]
theorem tensorObj_μᵣ (F G : RegularBimoduleFunctor C) (m d : C) :
    μᵣ (tensorObj F G).toFunctor m d =
      μᵣ G.toFunctor (F.toFunctor.obj m) d ≫ G.toFunctor.map (μᵣ F.toFunctor m d) :=
  rfl

/-- Horizontal composition of morphisms of regular-bimodule endofunctors. -/
@[expose, simps! hom]
def tensorHom {F₁ F₂ G₁ G₂ : RegularBimoduleFunctor C} (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) :
    tensorObj F₁ G₁ ⟶ tensorObj F₂ G₂ where
  hom := f.hom ◫ g.hom
  isLeftLinear := NatTrans.IsLeftLinear.hcomp f.hom g.hom
  μᵣ_comp_app m d := by
    simp only [Functor.LaxRightLinear.comp_μᵣ, Functor.comp_obj, NatTrans.hcomp_app,
      comp_whiskerRight, Category.assoc]
    have hg := g.hom.naturality (μᵣ F₁.toFunctor m d)
    dsimp only [selfRightAction_actionObj] at hg
    slice_lhs 2 3 => rw [hg]
    slice_lhs 1 2 => rw [g.μᵣ_comp_app]
    simp only [Category.assoc, ← G₂.toFunctor.map_comp]
    rw [f.μᵣ_comp_app]
    simp only [G₂.toFunctor.map_comp]
    have h := selfRightAction_μᵣ_naturality_left
      (F := G₂.toFunctor) (f.hom.app m) d
    slice_rhs 2 3 => rw [h]
    simp only [Category.assoc]

/-- Forget the two module structures and their compatibility. -/
@[expose, simps]
def forget (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    RegularBimoduleFunctor C ⥤ (C ⥤ C) where
  obj F := F.toFunctor
  map f := f.hom

instance : (forget C).Faithful where
  map_injective h := hom_ext h

/-- Associativity of composition, lifted to regular-bimodule endofunctors. -/
noncomputable def associator (F G H : RegularBimoduleFunctor C) :
    tensorObj (tensorObj F G) H ≅ tensorObj F (tensorObj G H) :=
  isoMk (Functor.associator F.toFunctor G.toFunctor H.toFunctor) (by
    intro m d
    simp)

/-- The left unitor for composition, lifted to regular-bimodule endofunctors. -/
noncomputable def leftUnitor (F : RegularBimoduleFunctor C) : tensorObj tensorUnit F ≅ F :=
  isoMk (Functor.leftUnitor F.toFunctor) (by
    intro m d
    simp)

/-- The right unitor for composition, lifted to regular-bimodule endofunctors. -/
noncomputable def rightUnitor (F : RegularBimoduleFunctor C) : tensorObj F tensorUnit ≅ F :=
  isoMk (Functor.rightUnitor F.toFunctor) (by
    intro m d
    simp)

/-- The data of the composition monoidal structure. -/
@[reducible]
noncomputable instance monoidalCategoryStruct :
    MonoidalCategoryStruct (RegularBimoduleFunctor C) where
  tensorObj := tensorObj
  whiskerLeft F _ _ g := tensorHom (𝟙 F) g
  whiskerRight f G := tensorHom f (𝟙 G)
  tensorHom := tensorHom
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

@[simp]
theorem monoidal_tensorObj_toFunctor_obj (F G : RegularBimoduleFunctor C) (m : C) :
    (F ⊗ G).toFunctor.obj m = G.toFunctor.obj (F.toFunctor.obj m) :=
  rfl

@[simp]
theorem monoidal_tensorUnit_toFunctor_obj (m : C) :
    (𝟙_ (RegularBimoduleFunctor C)).toFunctor.obj m = m :=
  rfl

/-- The data exhibiting the forgetful functor as a strict monoidal inducing functor. -/
noncomputable def forgetInducingData : Monoidal.InducingFunctorData (forget C) := by
  letI : MonoidalCategory (C ⥤ C) := endofunctorMonoidalCategory C
  exact
    { μIso := fun _ _ ↦ Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := by
        intro X _ _ f
        ext m
        change ((Hom.hom (𝟙 X)) ◫ f.hom).app m = _
        simp [forget]
      whiskerRight_eq := by
        intro _ _ f Y
        ext m
        change (f.hom ◫ Hom.hom (𝟙 Y)).app m = _
        simp [forget]
      tensorHom_eq := by
        intro _ _ _ _ f g
        ext m
        change (f.hom ◫ g.hom).app m = _
        simp [forget]
      associator_eq := by
        intro X Y Z
        ext m
        change (associator X Y Z).hom.hom.app m = _
        simp [associator, forget, tensorObj]
      leftUnitor_eq := by
        intro X
        ext m
        change (leftUnitor X).hom.hom.app m = _
        simp [leftUnitor, forget, tensorObj, tensorUnit]
      rightUnitor_eq := by
        intro X
        ext m
        change (rightUnitor X).hom.hom.app m = _
        simp [rightUnitor, forget, tensorObj, tensorUnit] }

/-- Regular-bimodule endofunctors are monoidal under ordinary composition. -/
noncomputable instance monoidalCategory : MonoidalCategory (RegularBimoduleFunctor C) :=
  Monoidal.induced (forget C) forgetInducingData

/-- Forgetting the module structures is strict monoidal. -/
noncomputable instance forgetMonoidal : (forget C).Monoidal :=
  Monoidal.fromInducedMonoidal (forget C) forgetInducingData

@[simp]
theorem monoidal_whiskerLeft_hom (F : RegularBimoduleFunctor C)
    {G H : RegularBimoduleFunctor C} (g : G ⟶ H) :
    Hom.hom (F ◁ g) = 𝟙 F.toFunctor ◫ g.hom := rfl

@[simp]
theorem monoidal_whiskerRight_hom {F G : RegularBimoduleFunctor C} (f : F ⟶ G)
    (H : RegularBimoduleFunctor C) : Hom.hom (f ▷ H) = f.hom ◫ 𝟙 H.toFunctor := rfl

@[simp]
theorem monoidal_associator_hom (F G H : RegularBimoduleFunctor C) :
    Hom.hom (α_ F G H).hom = (Functor.associator F.toFunctor G.toFunctor H.toFunctor).hom := by
  change (associator F G H).hom.hom = _
  simp [associator]

@[simp]
theorem monoidal_leftUnitor_hom (F : RegularBimoduleFunctor C) :
    Hom.hom (λ_ F).hom = (Functor.leftUnitor F.toFunctor).hom := by
  change (leftUnitor F).hom.hom = _
  simp [leftUnitor]

@[simp]
theorem monoidal_rightUnitor_hom (F : RegularBimoduleFunctor C) :
    Hom.hom (ρ_ F).hom = (Functor.rightUnitor F.toFunctor).hom := by
  change (rightUnitor F).hom.hom = _
  simp [rightUnitor]

/-- The underlying endofunctor of `ofCenter` is tensoring on the right. -/
noncomputable def ofCenterForgetIso :
    ofCenter C ⋙ forget C ≅ Center.forget C ⋙ tensoringRight C :=
  Iso.refl _

/-- The unit comparison for tensoring on the right, lifted to bimodule endofunctors. -/
noncomputable def ofCenterUnitIso :
    𝟙_ (RegularBimoduleFunctor C) ≅ (ofCenter C).obj (𝟙_ (Center C)) :=
  let e : (𝟙_ (RegularBimoduleFunctor C)).toFunctor ≅
      ((ofCenter C).obj (𝟙_ (Center C))).toFunctor :=
    NatIso.ofComponents (fun m ↦ (MonoidalCategory.rightUnitor m).symm) (fun f ↦ by
      change f ≫ (ρ_ _).inv = (ρ_ _).inv ≫ f ▷ (𝟙_ C)
      simp)
  @isoMk C _ _ _ _ e
    { μₗ_comp_app := by
        intro c m
        change μₗ (Functor.id C) c m ≫ (ρ_ (c ⊗ m)).inv =
          c ◁ (ρ_ m).inv ≫ μₗ (tensorRight (𝟙_ C)) c m
        simp only [Functor.LaxLeftLinear.id_μₗ, tensorRight_μₗ]
        dsimp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight]
        simp } (by
    intro m d
    change μᵣ (Functor.id C) m d ≫ (ρ_ (m ⊗ d)).inv =
      (ρ_ m).inv ▷ d ≫
        μᵣ ((ofCenter C).obj (𝟙_ (Center C))).toFunctor m d
    rw [ofCenter_obj_μᵣ]
    simp only [Functor.LaxRightLinear.id_μᵣ]
    rw [Center.tensorUnit_β]
    simp only [Iso.trans_hom, Iso.symm_hom]
    dsimp only [selfRightAction_actionObj, Functor.flip_obj_obj, curriedTensor_obj_obj]
    monoidal)

/-- The tensor comparison for tensoring on the right, lifted to bimodule endofunctors. -/
noncomputable def ofCenterTensorIso (X Y : Center C) :
    (ofCenter C).obj X ⊗ (ofCenter C).obj Y ≅ (ofCenter C).obj (X ⊗ Y) :=
  let e : ((ofCenter C).obj X ⊗ (ofCenter C).obj Y).toFunctor ≅
      ((ofCenter C).obj (X ⊗ Y)).toFunctor :=
    NatIso.ofComponents (fun m ↦ MonoidalCategory.associator m X.1 Y.1) (fun f ↦ by
      change (f ▷ X.1) ▷ Y.1 ≫ (α_ _ X.1 Y.1).hom =
        (α_ _ X.1 Y.1).hom ≫ f ▷ (X.1 ⊗ Y.1)
      simp)
  @isoMk C _ _ _ _ e
    { μₗ_comp_app := by
        intro c m
        change μₗ (tensorRight X.1 ⋙ tensorRight Y.1) c m ≫
          (α_ (c ⊗ m) X.1 Y.1).hom =
            c ◁ (α_ m X.1 Y.1).hom ≫ μₗ (tensorRight (X.1 ⊗ Y.1)) c m
        simp only [Functor.LaxLeftLinear.comp_μₗ, Functor.comp_obj, tensorRight_μₗ]
        dsimp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight,
          Functor.flip_obj_obj, curriedTensor_obj_obj, Functor.flip_obj_map,
          curriedTensor_map_app]
        simp } (by
    intro m d
    change μᵣ (tensorObj ((ofCenter C).obj X) ((ofCenter C).obj Y)).toFunctor m d ≫
      (α_ (m ⊗ d) X.1 Y.1).hom =
        (α_ m X.1 Y.1).hom ▷ d ≫ μᵣ ((ofCenter C).obj (X ⊗ Y)).toFunctor m d
    rw [tensorObj_μᵣ, ofCenter_obj_μᵣ, ofCenter_obj_μᵣ, ofCenter_obj_μᵣ,
      Center.tensor_β]
    simp only [Functor.comp_obj,
      Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    dsimp only [ofCenter, selfRightAction_actionObj, Functor.flip_obj_obj,
      curriedTensor_obj_obj, Functor.flip_obj_map, Functor.flip_map_app,
      curriedTensor_map_app, curriedTensor_obj_map]
    monoidal)

/-- The tensor comparison for `ofCenter` is natural in its left argument. -/
theorem ofCenterTensorIso_hom_natural_left {X Y : Center C} (f : X ⟶ Y)
    (Z : Center C) :
    (ofCenter C).map f ▷ (ofCenter C).obj Z ≫ (ofCenterTensorIso Y Z).hom =
      (ofCenterTensorIso X Z).hom ≫ (ofCenter C).map (f ▷ Z) := by
  apply (forget C).map_injective
  ext m
  simp only [ofCenterTensorIso, ofCenter, forget_map, comp_hom,
    monoidal_whiskerRight_hom, Functor.hcomp_id,
    NatTrans.comp_app, monoidal_tensorObj_toFunctor_obj, Functor.whiskerRight_app,
    Center.tensor_fst, Center.whiskerRight_f, isoMk_hom_hom]
  change (m ◁ f.f) ▷ Z.1 ≫ (α_ m Y.1 Z.1).hom =
    (α_ m X.1 Z.1).hom ≫ m ◁ (f.f ▷ Z.1)
  monoidal

/-- The tensor comparison for `ofCenter` is natural in its right argument. -/
theorem ofCenterTensorIso_hom_natural_right {X Y : Center C} (Z : Center C)
    (f : X ⟶ Y) :
    (ofCenter C).obj Z ◁ (ofCenter C).map f ≫ (ofCenterTensorIso Z Y).hom =
      (ofCenterTensorIso Z X).hom ≫ (ofCenter C).map (Z ◁ f) := by
  apply (forget C).map_injective
  ext m
  simp only [ofCenterTensorIso, ofCenter, forget_map, comp_hom,
    monoidal_whiskerLeft_hom, Functor.id_hcomp,
    NatTrans.comp_app, monoidal_tensorObj_toFunctor_obj, Functor.whiskerLeft_app,
    Center.tensor_fst, Center.whiskerLeft_f, isoMk_hom_hom]
  change (m ⊗ Z.1) ◁ f.f ≫ (α_ m Z.1 Y.1).hom =
    (α_ m Z.1 X.1).hom ≫ m ◁ (Z.1 ◁ f.f)
  monoidal

/-- The tensor comparison for `ofCenter` respects associators. -/
theorem ofCenterTensorIso_associativity (X Y Z : Center C) :
    (ofCenterTensorIso X Y).hom ▷ (ofCenter C).obj Z ≫
        (ofCenterTensorIso (X ⊗ Y) Z).hom ≫ (ofCenter C).map (α_ X Y Z).hom =
      (α_ ((ofCenter C).obj X) ((ofCenter C).obj Y) ((ofCenter C).obj Z)).hom ≫
        (ofCenter C).obj X ◁ (ofCenterTensorIso Y Z).hom ≫
          (ofCenterTensorIso X (Y ⊗ Z)).hom := by
  apply (forget C).map_injective
  ext m
  simp only [ofCenterTensorIso, ofCenter, forget_map, comp_hom,
    monoidal_whiskerRight_hom, Functor.hcomp_id,
    NatTrans.comp_app, monoidal_tensorObj_toFunctor_obj, Functor.whiskerRight_app,
    Center.tensor_fst,
    Center.associator_hom_f, monoidal_associator_hom, monoidal_whiskerLeft_hom,
    Functor.id_hcomp, Functor.associator_hom_app, Functor.comp_obj,
    Functor.whiskerLeft_app, Category.id_comp, isoMk_hom_hom,
    NatIso.ofComponents_hom_app]
  change ((α_ m X.1 Y.1).hom ▷ Z.1) ≫ (α_ m (X.1 ⊗ Y.1) Z.1).hom ≫
      m ◁ (α_ X.1 Y.1 Z.1).hom =
    (α_ (m ⊗ X.1) Y.1 Z.1).hom ≫ (α_ m X.1 (Y.1 ⊗ Z.1)).hom
  monoidal

/-- The tensor comparison for `ofCenter` respects the left unitor. -/
theorem ofCenterTensorIso_left_unitality (X : Center C) :
    (λ_ ((ofCenter C).obj X)).hom =
      (ofCenterUnitIso (C := C)).hom ▷ (ofCenter C).obj X ≫
        (ofCenterTensorIso (𝟙_ (Center C)) X).hom ≫ (ofCenter C).map (λ_ X).hom := by
  apply (forget C).map_injective
  ext m
  simp only [ofCenterUnitIso, ofCenterTensorIso, ofCenter, forget_map, comp_hom,
    monoidal_whiskerRight_hom, Functor.hcomp_id, NatTrans.comp_app,
    monoidal_tensorObj_toFunctor_obj, monoidal_tensorUnit_toFunctor_obj,
    Functor.whiskerRight_app,
    Center.tensor_fst, Center.leftUnitor_hom_f, monoidal_leftUnitor_hom,
    Functor.leftUnitor_hom_app, isoMk_hom_hom]
  change 𝟙 _ = ((ρ_ m).inv ▷ X.1) ≫ (α_ m (𝟙_ C) X.1).hom ≫
    m ◁ (λ_ X.1).hom
  monoidal

/-- The tensor comparison for `ofCenter` respects the right unitor. -/
theorem ofCenterTensorIso_right_unitality (X : Center C) :
    (ρ_ ((ofCenter C).obj X)).hom =
      (ofCenter C).obj X ◁ (ofCenterUnitIso (C := C)).hom ≫
        (ofCenterTensorIso X (𝟙_ (Center C))).hom ≫ (ofCenter C).map (ρ_ X).hom := by
  apply (forget C).map_injective
  ext m
  simp only [ofCenterUnitIso, ofCenterTensorIso, ofCenter, forget_map, comp_hom,
    monoidal_whiskerLeft_hom, Functor.id_hcomp, NatTrans.comp_app,
    monoidal_tensorObj_toFunctor_obj, monoidal_tensorUnit_toFunctor_obj,
    Functor.whiskerLeft_app, Center.tensor_fst,
    Center.rightUnitor_hom_f, monoidal_rightUnitor_hom,
    Functor.rightUnitor_hom_app, isoMk_hom_hom]
  change 𝟙 _ = (ρ_ (m ⊗ X.1)).inv ≫ (α_ m X.1 (𝟙_ C)).hom ≫
    m ◁ (ρ_ X.1).hom
  monoidal

/-- Tensoring on the right upgrades `ofCenter` to a monoidal functor. The tensorator has the
order dictated by diagrammatic functor composition: first tensor by `X`, then by `Y`. -/
noncomputable instance ofCenterMonoidal : (ofCenter C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ofCenterUnitIso (C := C)
      μIso := ofCenterTensorIso (C := C)
      μIso_hom_natural_left := ofCenterTensorIso_hom_natural_left
      μIso_hom_natural_right := ofCenterTensorIso_hom_natural_right
      associativity := ofCenterTensorIso_associativity
      left_unitality := ofCenterTensorIso_left_unitality
      right_unitality := ofCenterTensorIso_right_unitality }

noncomputable instance centerEquivalenceFunctorMonoidal :
    (centerEquivalence C).functor.Monoidal := by
  change (ofCenter C).Monoidal
  infer_instance

/-- The inverse of the centre equivalence carries the monoidal structure induced by its functor. -/
noncomputable instance centerEquivalenceInverseMonoidal :
    (centerEquivalence C).inverse.Monoidal :=
  (centerEquivalence C).inverseMonoidal

/-- The equivalence between the Drinfeld centre and regular-bimodule endofunctors is monoidal. -/
example : (centerEquivalence C).IsMonoidal := inferInstance

/-- The group isomorphism between invertible isomorphism classes in the centre and invertible
regular-bimodule endofunctors under composition. -/
noncomputable def invertibleClassMulEquiv :
    (Skeleton (Center C))ˣ ≃* (Skeleton (RegularBimoduleFunctor C))ˣ :=
  Units.mapEquiv (Skeleton.mulEquiv (centerEquivalence C))

end TauCeti.RegularBimoduleFunctor

