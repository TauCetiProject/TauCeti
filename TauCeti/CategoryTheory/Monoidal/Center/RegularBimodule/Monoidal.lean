/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import TauCeti.CategoryTheory.Monoidal.Center.RegularBimodule.Basic
public import TauCeti.CategoryTheory.Monoidal.Functor.LiftFaithful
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

The right-linear identity and composition instances used here adapt the corresponding
`LaxLeftLinear`, `OplaxLeftLinear` and `LeftLinear` instances in
`TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor`; the right-action instances now live there.

## References

* [P. Etingof, D. Nikshych, V. Ostrik, *Fusion categories and homotopy theory*][eno10], §2.1,
  §4.1, and Proposition 7.1.
-/

public section

universe v u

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
  μᵣ_comp_app m d :=
    NatTrans.μᵣ_comp_app_hcomp f.hom g.hom f.μᵣ_comp_app g.μᵣ_comp_app m d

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
private noncomputable def forgetInducingData : Monoidal.InducingFunctorData (forget C) := by
  letI : MonoidalCategory (C ⥤ C) := endofunctorMonoidalCategory C
  exact
    { μIso := fun _ _ ↦ Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := by
        intro X _ _ f
        ext m
        -- Expose the copied monoidal-structure projection under the inducing functor.
        change ((Hom.hom (𝟙 X)) ◫ f.hom).app m = _
        simp [forget]
      whiskerRight_eq := by
        intro _ _ f Y
        ext m
        -- Expose the copied monoidal-structure projection under the inducing functor.
        change (f.hom ◫ Hom.hom (𝟙 Y)).app m = _
        simp [forget]
      tensorHom_eq := by
        intro _ _ _ _ f g
        ext m
        -- Expose the copied monoidal-structure projection under the inducing functor.
        change (f.hom ◫ g.hom).app m = _
        simp [forget]
      associator_eq := by
        intro X Y Z
        ext m
        -- Expose the copied monoidal-structure projection under the inducing functor.
        change (associator X Y Z).hom.hom.app m = _
        simp [associator, forget, tensorObj]
      leftUnitor_eq := by
        intro X
        ext m
        -- Expose the copied monoidal-structure projection under the inducing functor.
        change (leftUnitor X).hom.hom.app m = _
        simp [leftUnitor, forget, tensorObj, tensorUnit]
      rightUnitor_eq := by
        intro X
        ext m
        -- Expose the copied monoidal-structure projection under the inducing functor.
        change (rightUnitor X).hom.hom.app m = _
        simp [rightUnitor, forget, tensorObj, tensorUnit] }

/-- Regular-bimodule endofunctors are monoidal under ordinary composition. The public
structure operations are explicit; only the coherence proofs use the private inducing data. -/
noncomputable instance monoidalCategory : MonoidalCategory (RegularBimoduleFunctor C) where
  toMonoidalCategoryStruct := monoidalCategoryStruct
  tensorHom_def := by exact (Monoidal.induced (forget C) forgetInducingData).tensorHom_def
  id_tensorHom_id := by exact (Monoidal.induced (forget C) forgetInducingData).id_tensorHom_id
  tensorHom_comp_tensorHom := by
    exact (Monoidal.induced (forget C) forgetInducingData).tensorHom_comp_tensorHom
  whiskerLeft_id := by exact (Monoidal.induced (forget C) forgetInducingData).whiskerLeft_id
  id_whiskerRight := by exact (Monoidal.induced (forget C) forgetInducingData).id_whiskerRight
  triangle := by exact (Monoidal.induced (forget C) forgetInducingData).triangle
  pentagon := by exact (Monoidal.induced (forget C) forgetInducingData).pentagon
  leftUnitor_naturality := by
    exact (Monoidal.induced (forget C) forgetInducingData).leftUnitor_naturality
  rightUnitor_naturality := by
    exact (Monoidal.induced (forget C) forgetInducingData).rightUnitor_naturality
  associator_naturality := by
    exact (Monoidal.induced (forget C) forgetInducingData).associator_naturality

/-- Forgetting the module structures is strict monoidal. Only the coherence proofs refer to
private inducing data; all four public structure maps are identities. -/
noncomputable instance forgetMonoidal : (forget C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := by
        exact (Monoidal.fromInducedCoreMonoidal (forget C) forgetInducingData).μIso_hom_natural_left
      μIso_hom_natural_right := by
        exact
          (Monoidal.fromInducedCoreMonoidal (forget C) forgetInducingData).μIso_hom_natural_right
      associativity := by
        exact (Monoidal.fromInducedCoreMonoidal (forget C) forgetInducingData).associativity
      left_unitality := by
        exact (Monoidal.fromInducedCoreMonoidal (forget C) forgetInducingData).left_unitality
      right_unitality := by
        exact (Monoidal.fromInducedCoreMonoidal (forget C) forgetInducingData).right_unitality }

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
  -- The induced structure copies this associator or unitor before projecting through `isoMk`.
  change (associator F G H).hom.hom = _
  simp [associator]

@[simp]
theorem monoidal_leftUnitor_hom (F : RegularBimoduleFunctor C) :
    Hom.hom (λ_ F).hom = (Functor.leftUnitor F.toFunctor).hom := by
  -- The induced structure copies this associator or unitor before projecting through `isoMk`.
  change (leftUnitor F).hom.hom = _
  simp [leftUnitor]

@[simp]
theorem monoidal_rightUnitor_hom (F : RegularBimoduleFunctor C) :
    Hom.hom (ρ_ F).hom = (Functor.rightUnitor F.toFunctor).hom := by
  -- The induced structure copies this associator or unitor before projecting through `isoMk`.
  change (rightUnitor F).hom.hom = _
  simp [rightUnitor]

@[simp]
theorem forget_ε : Functor.LaxMonoidal.ε (forget C) = 𝟙 _ := rfl

@[simp]
theorem forget_μ (F G : RegularBimoduleFunctor C) :
    Functor.LaxMonoidal.μ (forget C) F G = 𝟙 _ := rfl

@[simp]
theorem forget_η : Functor.OplaxMonoidal.η (forget C) = 𝟙 _ := rfl

@[simp]
theorem forget_δ (F G : RegularBimoduleFunctor C) :
    Functor.OplaxMonoidal.δ (forget C) F G = 𝟙 _ := rfl

@[simp]
theorem monoidal_associator_inv (F G H : RegularBimoduleFunctor C) :
    Hom.hom (α_ F G H).inv = (Functor.associator F.toFunctor G.toFunctor H.toFunctor).inv := by
  -- The induced structure copies this associator or unitor before projecting through `isoMk`.
  change (associator F G H).inv.hom = _
  simp [associator]

@[simp]
theorem monoidal_leftUnitor_inv (F : RegularBimoduleFunctor C) :
    Hom.hom (λ_ F).inv = (Functor.leftUnitor F.toFunctor).inv := by
  -- The induced structure copies this associator or unitor before projecting through `isoMk`.
  change (leftUnitor F).inv.hom = _
  simp [leftUnitor]

@[simp]
theorem monoidal_rightUnitor_inv (F : RegularBimoduleFunctor C) :
    Hom.hom (ρ_ F).inv = (Functor.rightUnitor F.toFunctor).inv := by
  -- The induced structure copies this associator or unitor before projecting through `isoMk`.
  change (rightUnitor F).inv.hom = _
  simp [rightUnitor]

/-- The underlying endofunctor of `ofCenter` is tensoring on the right. -/
@[expose]
noncomputable def ofCenterForgetIso :
    ofCenter C ⋙ forget C ≅ Center.forget C ⋙ tensoringRight C :=
  Iso.refl _

/-- The existing natural comparison commutes with the regular left lineators. -/
private instance ofCenterUnitIso_leftLinear :
    NatTrans.IsLeftLinear (F₁ := (𝟙_ (RegularBimoduleFunctor C)).toFunctor)
      (F₂ := ((ofCenter C).obj (𝟙_ (Center C))).toFunctor)
      (rightUnitorNatIso C).symm.hom C :=
    { μₗ_comp_app := by
        intro c m
        -- Expose the copied monoidal-structure projection under the inducing functor.
        -- The regular action and lifted natural-isomorphism wrappers are definitionally equal.
        change μₗ (Functor.id C) c m ≫ (ρ_ (c ⊗ m)).inv =
          c ◁ (ρ_ m).inv ≫ μₗ (tensorRight (𝟙_ C)) c m
        simp only [Functor.LaxLeftLinear.id_μₗ, tensorRight_μₗ]
        dsimp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight]
        simp }

/-- The unit comparison for tensoring on the right, lifted to bimodule endofunctors. -/
noncomputable def ofCenterUnitIso :
    𝟙_ (RegularBimoduleFunctor C) ≅ (ofCenter C).obj (𝟙_ (Center C)) :=
  let e : (𝟙_ (RegularBimoduleFunctor C)).toFunctor ≅
      ((ofCenter C).obj (𝟙_ (Center C))).toFunctor := (rightUnitorNatIso C).symm
  @isoMk C _ _ _ _ e
    (by exact ofCenterUnitIso_leftLinear (C := C)) (by
    intro m d
    -- Expose only the regular-action and natural-isomorphism projections for the lineator law.
    change μᵣ (Functor.id C) m d ≫ (ρ_ (m ⊗ d)).inv =
      (ρ_ m).inv ▷ d ≫
        μᵣ ((ofCenter C).obj (𝟙_ (Center C))).toFunctor m d
    rw [ofCenter_obj_μᵣ]
    simp only [Functor.LaxRightLinear.id_μᵣ]
    rw [Center.tensorUnit_β]
    simp only [Iso.trans_hom, Iso.symm_hom]
    dsimp only [selfRightAction_actionObj, Functor.flip_obj_obj, curriedTensor_obj_obj]
    monoidal)

/-- The existing natural comparison commutes with the regular left lineators. -/
private instance ofCenterTensorIso_leftLinear (X Y : Center C) :
    NatTrans.IsLeftLinear (F₁ := ((ofCenter C).obj X ⊗ (ofCenter C).obj Y).toFunctor)
      (F₂ := ((ofCenter C).obj (X ⊗ Y)).toFunctor)
      (tensorRightTensor X.1 Y.1).symm.hom C :=
    { μₗ_comp_app := by
        intro c m
        -- Expose the copied monoidal-structure projection under the inducing functor.
        -- The regular action and lifted natural-isomorphism wrappers are definitionally equal.
        change μₗ (tensorRight X.1 ⋙ tensorRight Y.1) c m ≫
          (α_ (c ⊗ m) X.1 Y.1).hom =
            c ◁ (α_ m X.1 Y.1).hom ≫ μₗ (tensorRight (X.1 ⊗ Y.1)) c m
        simp only [Functor.LaxLeftLinear.comp_μₗ, Functor.comp_obj, tensorRight_μₗ]
        dsimp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight,
          Functor.flip_obj_obj, curriedTensor_obj_obj, Functor.flip_obj_map,
          curriedTensor_map_app]
        simp }

/-- The tensor comparison for tensoring on the right, lifted to bimodule endofunctors. -/
noncomputable def ofCenterTensorIso (X Y : Center C) :
    (ofCenter C).obj X ⊗ (ofCenter C).obj Y ≅ (ofCenter C).obj (X ⊗ Y) :=
  let e : ((ofCenter C).obj X ⊗ (ofCenter C).obj Y).toFunctor ≅
      ((ofCenter C).obj (X ⊗ Y)).toFunctor := (tensorRightTensor X.1 Y.1).symm
  @isoMk C _ _ _ _ e
    (by exact ofCenterTensorIso_leftLinear X Y) (by
    intro m d
    -- Expose only the regular-action and natural-isomorphism projections for the lineator law.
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

@[simp]
theorem ofCenterForgetIso_hom_app_app (X : Center C) (m : C) :
    ((ofCenterForgetIso (C := C)).hom.app X).app m = 𝟙 (m ⊗ X.1) := rfl

@[simp]
theorem ofCenterForgetIso_inv_app_app (X : Center C) (m : C) :
    ((ofCenterForgetIso (C := C)).inv.app X).app m = 𝟙 (m ⊗ X.1) := rfl

theorem ofCenterUnitIso_hom_hom :
    (ofCenterUnitIso (C := C)).hom.hom = (rightUnitorNatIso C).inv := by
  unfold ofCenterUnitIso
  exact @isoMk_hom_hom C _ _ (𝟙_ (RegularBimoduleFunctor C))
    ((ofCenter C).obj (𝟙_ (Center C))) _ (ofCenterUnitIso_leftLinear (C := C)) _

theorem ofCenterUnitIso_inv_hom :
    (ofCenterUnitIso (C := C)).inv.hom = (rightUnitorNatIso C).hom := by
  unfold ofCenterUnitIso
  exact @isoMk_inv_hom C _ _ (𝟙_ (RegularBimoduleFunctor C))
    ((ofCenter C).obj (𝟙_ (Center C))) _ (ofCenterUnitIso_leftLinear (C := C)) _

theorem ofCenterTensorIso_hom_hom (X Y : Center C) :
    (ofCenterTensorIso X Y).hom.hom = (tensorRightTensor X.1 Y.1).inv := by
  unfold ofCenterTensorIso
  exact @isoMk_hom_hom C _ _ ((ofCenter C).obj X ⊗ (ofCenter C).obj Y)
    ((ofCenter C).obj (X ⊗ Y)) _ (ofCenterTensorIso_leftLinear X Y) _

theorem ofCenterTensorIso_inv_hom (X Y : Center C) :
    (ofCenterTensorIso X Y).inv.hom = (tensorRightTensor X.1 Y.1).hom := by
  unfold ofCenterTensorIso
  exact @isoMk_inv_hom C _ _ ((ofCenter C).obj X ⊗ (ofCenter C).obj Y)
    ((ofCenter C).obj (X ⊗ Y)) _ (ofCenterTensorIso_leftLinear X Y) _

@[simp]
theorem ofCenterUnitIso_hom_hom_app (m : C) :
    (ofCenterUnitIso (C := C)).hom.hom.app m = (ρ_ m).inv := by
  rw [ofCenterUnitIso_hom_hom]
  rfl

@[simp]
theorem ofCenterUnitIso_inv_hom_app (m : C) :
    (ofCenterUnitIso (C := C)).inv.hom.app m = (ρ_ m).hom := by
  rw [ofCenterUnitIso_inv_hom]
  rfl

@[simp]
theorem ofCenterTensorIso_hom_hom_app (X Y : Center C) (m : C) :
    (ofCenterTensorIso X Y).hom.hom.app m = (α_ m X.1 Y.1).hom := by
  rw [ofCenterTensorIso_hom_hom]
  exact tensorRightTensor_inv_app X.1 Y.1 m

@[simp]
theorem ofCenterTensorIso_inv_hom_app (X Y : Center C) (m : C) :
    (ofCenterTensorIso X Y).inv.hom.app m = (α_ m X.1 Y.1).inv := by
  rw [ofCenterTensorIso_inv_hom]
  exact tensorRightTensor_hom_app X.1 Y.1 m

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The forgetful image of the unit comparison is the unit comparison of tensoring right. -/
private theorem ofCenterUnitIso_image :
    ε (forget C) ≫ (forget C).map (ofCenterUnitIso (C := C)).hom ≫
        (ofCenterForgetIso (C := C)).hom.app (𝟙_ (Center C)) =
      ε (Center.forget C ⋙ tensoringRight C) := by
  simp only [Functor.LaxMonoidal.comp_ε, forget_ε, forget_map,
    ofCenterForgetIso, Iso.refl_hom, NatTrans.id_app, Center.forget_ε,
    ofCenterUnitIso_hom_hom]
  ext m
  -- Expose natural-transformation composition and the endofunctor tensor's component action.
  change (𝟙 m ≫ (rightUnitorNatIso C).inv.app m ≫ 𝟙 _) =
    (ε (tensoringRight C)).app m ≫ ((tensoringRight C).map (𝟙 (𝟙_ C))).app m
  simp

/-- The forgetful image of the tensor comparison is the tensor comparison of tensoring right. -/
private theorem ofCenterTensorIso_image (X Y : Center C) :
    μ (forget C) _ _ ≫ (forget C).map (ofCenterTensorIso X Y).hom ≫
        (ofCenterForgetIso (C := C)).hom.app (X ⊗ Y) =
      ((ofCenterForgetIso (C := C)).hom.app X ⊗ₘ
        (ofCenterForgetIso (C := C)).hom.app Y) ≫
        μ (Center.forget C ⋙ tensoringRight C) X Y := by
  simp only [Functor.LaxMonoidal.comp_μ, forget_μ, forget_map,
    ofCenterForgetIso, Iso.refl_hom, NatTrans.id_app, Center.forget_μ,
    ofCenterTensorIso_hom_hom]
  ext m
  -- Expose vertical composition while keeping horizontal composition opaque.
  change (𝟙 _ ≫ (tensorRightTensor X.1 Y.1).inv.app m ≫ 𝟙 _) =
    (𝟙 (tensorRight X.1) ⊗ₘ 𝟙 (tensorRight Y.1)).app m ≫
      (μ (tensoringRight C) X.1 Y.1).app m ≫
      ((tensoringRight C).map (𝟙 (X.1 ⊗ Y.1))).app m
  rw [endofunctorMonoidalCategory_tensorMap_app]
  simp

/-- Tensoring on the right is monoidal, with coherence lifted along the faithful forgetful
functor. The tensorator applies tensoring by `X` first and tensoring by `Y` second. -/
@[no_expose]
noncomputable instance ofCenterMonoidal : (ofCenter C).Monoidal :=
  by exact (Functor.CoreMonoidal.ofFaithful (ofCenterForgetIso (C := C))
    (ofCenterUnitIso (C := C)) (ofCenterTensorIso (C := C))
    ofCenterUnitIso_image ofCenterTensorIso_image).toMonoidal

@[simp]
theorem ofCenter_ε_hom_app (m : C) :
    (Hom.hom (ε (ofCenter C))).app m = (ρ_ m).inv := by
  simp only [Functor.LaxMonoidal.ε, Functor.CoreMonoidal.ofFaithful_εIso]
  exact ofCenterUnitIso_hom_hom_app m

@[simp]
theorem ofCenter_η_hom_app (m : C) :
    (Hom.hom (η (ofCenter C))).app m = (ρ_ m).hom := by
  simp only [Functor.OplaxMonoidal.η, Functor.CoreMonoidal.ofFaithful_εIso]
  exact ofCenterUnitIso_inv_hom_app m

@[simp]
theorem ofCenter_μ_hom_app (X Y : Center C) (m : C) :
    (Hom.hom (μ (ofCenter C) X Y)).app m = (α_ m X.1 Y.1).hom := by
  simp only [Functor.LaxMonoidal.μ, Functor.CoreMonoidal.ofFaithful_μIso]
  exact ofCenterTensorIso_hom_hom_app X Y m

@[simp]
theorem ofCenter_δ_hom_app (X Y : Center C) (m : C) :
    (Hom.hom (δ (ofCenter C) X Y)).app m = (α_ m X.1 Y.1).inv := by
  simp only [Functor.OplaxMonoidal.δ, Functor.CoreMonoidal.ofFaithful_μIso]
  exact ofCenterTensorIso_inv_hom_app X Y m

noncomputable instance centerEquivalenceFunctorMonoidal :
    (centerEquivalence C).functor.Monoidal := ofCenterMonoidal

/-- The inverse projection of the monoidal equivalence has its induced monoidal structure. -/
noncomputable instance centerEquivalenceInverseMonoidal :
    (centerEquivalence C).inverse.Monoidal := (centerEquivalence C).inverseMonoidal

/-- The inverse of the centre equivalence carries the monoidal structure induced by its functor. -/
noncomputable instance toCenterMonoidal : (toCenter C).Monoidal :=
  (centerEquivalence C).inverseMonoidal

/-- The equivalence between the Drinfeld centre and regular-bimodule endofunctors is monoidal. -/
example : (centerEquivalence C).IsMonoidal := inferInstance

/-- The group isomorphism between invertible isomorphism classes in the centre and invertible
regular-bimodule endofunctors under composition. -/
@[expose]
noncomputable def invertibleClassMulEquiv :
    (Skeleton (Center C))ˣ ≃* (Skeleton (RegularBimoduleFunctor C))ˣ :=
  Units.mapEquiv (Skeleton.mulEquiv (centerEquivalence C))

@[simp]
theorem invertibleClassMulEquiv_val (X : (Skeleton (Center C))ˣ) :
    ↑(invertibleClassMulEquiv (C := C) X) = Skeleton.monoidHom (ofCenter C) (↑X) := rfl

@[simp]
theorem invertibleClassMulEquiv_symm_val (F : (Skeleton (RegularBimoduleFunctor C))ˣ) :
    ↑((invertibleClassMulEquiv (C := C)).symm F) =
      Skeleton.monoidHom (toCenter C) (↑F) := rfl

end TauCeti.RegularBimoduleFunctor

