/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.TensorAction.Basic

/-!
# The tensor product of equivariant objects

Let a monoid `H` act on a monoidal category `C` by monoidal functors `T_h`, with tensor comparison
`J_h : T_h X ⊗ T_h Y ≅ T_h (X ⊗ Y)`, such that the associator and the unitor of the action are
monoidal transformations. Then the category of equivariant objects is monoidal: the tensor product
of `(X, u)` and `(Y, v)` is `X ⊗ Y` with

`w_h = (u_h ⊗ v_h) ∘ J_h⁻¹ : T_h (X ⊗ Y) ≅ T_h X ⊗ T_h Y ≅ X ⊗ Y`,

and the unit is the unit of `C` with the inverse of the unit comparison `𝟙 ≅ T_h 𝟙`. The forgetful
functor to `C` is monoidal, with identities as comparisons. The monoid `H` can be infinite, and `C`
need not be additive.

For a group `H` this is the monoidal category `C^H` of a categorical group action. For example, `H`
can be the Galois group of a finite extension `K` of `k`, acting on `K`-vector spaces by twists of
the scalars. Then equivariant objects are vector spaces with a semilinear action, and the tensor
product is the diagonal action.

## Main definitions

* `TauCeti.EquivariantObject.instMonoidalCategory`: the monoidal category of equivariant objects.
* `TauCeti.EquivariantObject.instMonoidalForget`: the forgetful functor is monoidal.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Definitions 2.7.1 and 2.7.2, and §4.15.
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor

namespace EquivariantObject

open TensorAction

variable {H C : Type*} [Monoid H] [Category* C] [MonoidalCategory C]
  [MonoidalLeftAction (Discrete H) C] [TensorAction (Discrete H) C]

/-! The lemmas `tensorMap_comm`, `associator_comm`, `leftUnitor_comm` and `rightUnitor_comm` are the
equivariance conditions of the structure morphisms, written in `C`. -/

private theorem tensorMap_comm {X X' Y Y' : EquivariantObject H C} (f : X ⟶ X') (g : Y ⟶ Y')
    (c : Discrete H) :
    c ⊴ₗ (f.hom ⊗ₘ g.hom) ≫ (actionTensorObjIso c X'.obj Y'.obj ≪≫ (X'.iso c ⊗ᵢ Y'.iso c)).hom =
      (actionTensorObjIso c X.obj Y.obj ≪≫ (X.iso c ⊗ᵢ Y.iso c)).hom ≫ (f.hom ⊗ₘ g.hom) := by
  simp only [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Category.assoc,
    actionTensorObjIso_hom_naturality_assoc, tensorHom_comp_tensorHom, Hom.comm]

private theorem associator_comm (X Y Z : EquivariantObject H C) (c : Discrete H) :
    c ⊴ₗ (α_ X.obj Y.obj Z.obj).hom ≫ (actionTensorObjIso c X.obj (Y.obj ⊗ Z.obj)).hom ≫
        ((X.iso c).hom ⊗ₘ (actionTensorObjIso c Y.obj Z.obj).hom ≫
          ((Y.iso c).hom ⊗ₘ (Z.iso c).hom)) =
      ((actionTensorObjIso c (X.obj ⊗ Y.obj) Z.obj).hom ≫
        ((actionTensorObjIso c X.obj Y.obj).hom ≫ ((X.iso c).hom ⊗ₘ (Y.iso c).hom) ⊗ₘ
          (Z.iso c).hom)) ≫
        (α_ X.obj Y.obj Z.obj).hom := by
  rw [← whiskerLeft_comp_tensorHom, ← whiskerRight_comp_tensorHom,
    actionTensorObjIso_hom_associator_assoc]
  simp only [Category.assoc, associator_naturality]

private theorem leftUnitor_comm (X : EquivariantObject H C) (c : Discrete H) :
    c ⊴ₗ (λ_ X.obj).hom ≫ (X.iso c).hom =
      ((actionTensorObjIso c (𝟙_ C) X.obj).hom ≫ ((actionTensorUnitIso C c).hom ⊗ₘ (X.iso c).hom)) ≫
        (λ_ X.obj).hom := by
  simp only [actionHomRight_leftUnitor_hom, tensorHom_def, Category.assoc, leftUnitor_naturality]

private theorem rightUnitor_comm (X : EquivariantObject H C) (c : Discrete H) :
    c ⊴ₗ (ρ_ X.obj).hom ≫ (X.iso c).hom =
      ((actionTensorObjIso c X.obj (𝟙_ C)).hom ≫ ((X.iso c).hom ⊗ₘ (actionTensorUnitIso C c).hom)) ≫
        (ρ_ X.obj).hom := by
  simp only [actionHomRight_rightUnitor_hom, tensorHom_def', Category.assoc, rightUnitor_naturality]

/-- The tensor product of `(X, u)` and `(Y, v)` is `X ⊗ Y` with `w_h = (u_h ⊗ v_h) ∘ J_h⁻¹`,
and the unit is `𝟙_ C` with the unit comparison. -/
instance : MonoidalCategoryStruct (EquivariantObject H C) where
  -- Proofs are given `by exact`, because the lemmas are private and the structure is exposed.
  tensorObj X Y :=
    { obj := X.obj ⊗ Y.obj
      iso c := actionTensorObjIso c X.obj Y.obj ≪≫ (X.iso c ⊗ᵢ Y.iso c)
      iso_tensor c c' := by
        simp only [Iso.trans_hom, MonoidalCategory.tensorIso_hom, iso_tensor, actionHomRight_comp,
          ← tensorHom_comp_tensorHom, Category.assoc, actionTensorObjIso_hom_naturality_assoc,
          actionTensorObjIso_hom_tensor_assoc] }
  tensorUnit :=
    { obj := 𝟙_ C
      iso c := actionTensorUnitIso C c
      iso_tensor c c' := actionTensorUnitIso_hom_tensor c c' }
  tensorHom f g := { hom := f.hom ⊗ₘ g.hom, comm := by exact tensorMap_comm f g }
  whiskerLeft X _ _ g :=
    { hom := X.obj ◁ g.hom
      comm c := by simpa only [id_hom, id_tensorHom] using tensorMap_comm (𝟙 X) g c }
  whiskerRight f Y :=
    { hom := f.hom ▷ Y.obj
      comm c := by simpa only [id_hom, tensorHom_id] using tensorMap_comm f (𝟙 Y) c }
  associator X Y Z := isoMk (α_ X.obj Y.obj Z.obj) fun c ↦ by
    simpa only [Iso.trans_hom, MonoidalCategory.tensorIso_hom] using associator_comm X Y Z c
  leftUnitor X := isoMk (λ_ X.obj) fun c ↦ by
    simpa only [Iso.trans_hom, MonoidalCategory.tensorIso_hom] using leftUnitor_comm X c
  rightUnitor X := isoMk (ρ_ X.obj) fun c ↦ by
    simpa only [Iso.trans_hom, MonoidalCategory.tensorIso_hom] using rightUnitor_comm X c

private theorem associator_refl (X Y Z : C) : (α_ X Y Z).hom =
    (((Iso.refl ((X ⊗ Y) ⊗ Z)).symm ≪≫ ((Iso.refl (X ⊗ Y)).symm ⊗ᵢ .refl Z)) ≪≫ α_ X Y Z ≪≫
      ((.refl X ⊗ᵢ .refl (Y ⊗ Z)) ≪≫ .refl (X ⊗ Y ⊗ Z))).hom := by
  simp

private theorem leftUnitor_refl (X : C) : (λ_ X).hom =
    (((Iso.refl (𝟙_ C ⊗ X)).symm ≪≫ ((Iso.refl (𝟙_ C)).symm ⊗ᵢ .refl X)) ≪≫ λ_ X).hom := by
  simp

private theorem rightUnitor_refl (X : C) : (ρ_ X).hom =
    (((Iso.refl (X ⊗ 𝟙_ C)).symm ≪≫ (.refl X ⊗ᵢ (Iso.refl (𝟙_ C)).symm)) ≪≫ ρ_ X).hom := by
  simp

/-- **The monoidal category of equivariant objects** of an action by monoidal functors. -/
instance instMonoidalCategory : MonoidalCategory (EquivariantObject H C) :=
  -- The comparisons are identities between objects that agree only after unfolding `forget` and the
  -- tensor product of equivariant objects. So `simp` cannot cancel them, and the laws are given as
  -- terms, or as statements in `C` that agree with the goals after this unfolding.
  Monoidal.induced (forget H C)
    { μIso _ _ := Iso.refl _
      whiskerLeft_eq _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
      whiskerRight_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
      tensorHom_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
      εIso := Iso.refl _
      associator_eq X Y Z := by exact associator_refl X.obj Y.obj Z.obj
      leftUnitor_eq X := by exact leftUnitor_refl X.obj
      rightUnitor_eq X := by exact rightUnitor_refl X.obj }

section Lemmas

variable (X Y Z : EquivariantObject H C) (c : Discrete H)

@[simp]
theorem tensorObj_obj : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl

@[simp]
theorem tensorObj_iso :
    (X ⊗ Y).iso c = actionTensorObjIso c X.obj Y.obj ≪≫ (X.iso c ⊗ᵢ Y.iso c) := rfl

@[simp]
theorem tensorUnit_obj : (𝟙_ (EquivariantObject H C)).obj = 𝟙_ C := rfl

@[simp]
theorem tensorUnit_iso : (𝟙_ (EquivariantObject H C)).iso c = actionTensorUnitIso C c := rfl

variable {X Y} in
@[simp]
theorem tensorHom_hom {X' Y' : EquivariantObject H C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

variable {Y Z} in
@[simp]
theorem whiskerLeft_hom (g : Y ⟶ Z) : (X ◁ g).hom = X.obj ◁ g.hom := rfl

variable {X Y} in
@[simp]
theorem whiskerRight_hom (f : X ⟶ Y) : (f ▷ Z).hom = f.hom ▷ Z.obj := rfl

@[simp]
theorem associator_hom_hom : (α_ X Y Z).hom.hom = (α_ X.obj Y.obj Z.obj).hom := rfl

@[simp]
theorem associator_inv_hom : (α_ X Y Z).inv.hom = (α_ X.obj Y.obj Z.obj).inv := rfl

@[simp]
theorem leftUnitor_hom_hom : (λ_ X).hom.hom = (λ_ X.obj).hom := rfl

@[simp]
theorem leftUnitor_inv_hom : (λ_ X).inv.hom = (λ_ X.obj).inv := rfl

@[simp]
theorem rightUnitor_hom_hom : (ρ_ X).hom.hom = (ρ_ X.obj).hom := rfl

@[simp]
theorem rightUnitor_inv_hom : (ρ_ X).inv.hom = (ρ_ X.obj).inv := rfl

/-- The forgetful functor from equivariant objects is monoidal, with identities as comparisons. -/
instance instMonoidalForget : (forget H C).Monoidal :=
  Monoidal.fromInducedMonoidal (forget H C) _

@[simp]
theorem forget_ε : LaxMonoidal.ε (forget H C) = 𝟙 (𝟙_ C) := (rfl)

@[simp]
theorem forget_η : OplaxMonoidal.η (forget H C) = 𝟙 (𝟙_ C) := (rfl)

@[simp]
theorem forget_μ : LaxMonoidal.μ (forget H C) X Y = 𝟙 (X.obj ⊗ Y.obj) := (rfl)

@[simp]
theorem forget_δ : OplaxMonoidal.δ (forget H C) X Y = 𝟙 (X.obj ⊗ Y.obj) := (rfl)

end Lemmas

end EquivariantObject

end TauCeti
