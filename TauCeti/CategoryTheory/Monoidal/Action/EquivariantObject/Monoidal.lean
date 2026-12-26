/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject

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

* `TauCeti.TensorAction`: an action of a monoidal category on a monoidal category by monoidal
  functors, with monoidal coherence transformations.
* `TauCeti.EquivariantObject.instMonoidalCategory`: the monoidal category of equivariant objects.
* `TauCeti.EquivariantObject.instMonoidalForget`: the forgetful functor is monoidal.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Definitions 2.7.1 and 2.7.2, and §4.15.
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor

/-- **An action by monoidal functors** of a monoidal category `S` on a monoidal category `C`: each
functor `X ↦ s ⊙ₗ X` is monoidal, and the morphisms of `S`, the associator and the unitor of the
action act by monoidal transformations. For `S = Discrete G` this is an action of the group `G` by
monoidal autoequivalences. -/
class TensorAction (S C : Type*) [Category* S] [MonoidalCategory S] [Category* C]
    [MonoidalCategory C] [MonoidalLeftAction S C] where
  /-- The action functors are monoidal. -/
  [monoidal (s : S) : (actionLeft C s).Monoidal]
  /-- Morphisms of `S` act by monoidal transformations. -/
  isMonoidal_map {s t : S} (f : s ⟶ t) : NatTrans.IsMonoidal ((curriedAction S C).map f)
  /-- The associator of the action is monoidal. -/
  isMonoidal_assoc (s t : S) : NatTrans.IsMonoidal (actionLeftTensorIso C s t).hom
  /-- The unitor of the action is monoidal. -/
  isMonoidal_unit : NatTrans.IsMonoidal (actionUnitNatIso S C).hom

namespace TensorAction

attribute [instance_reducible, instance] monoidal

section Comparisons

variable {S C : Type*} [Category* S] [MonoidalCategory S] [Category* C] [MonoidalCategory C]
  [MonoidalLeftAction S C] [TensorAction S C]

/-- The tensor comparison `s ⊙ₗ (X ⊗ Y) ≅ (s ⊙ₗ X) ⊗ (s ⊙ₗ Y)` of an action by monoidal
functors. -/
def tensorIso (s : S) (X Y : C) : s ⊙ₗ (X ⊗ Y) ≅ (s ⊙ₗ X) ⊗ (s ⊙ₗ Y) :=
  (Monoidal.μIso (actionLeft C s) X Y).symm

variable (C) in
/-- The unit comparison `s ⊙ₗ 𝟙_ C ≅ 𝟙_ C` of an action by monoidal functors. -/
def unitIso (s : S) : s ⊙ₗ (𝟙_ C) ≅ 𝟙_ C :=
  (Monoidal.εIso (actionLeft C s)).symm

/-- The tensor comparison is natural. -/
@[reassoc]
theorem tensorIso_hom_naturality (s : S) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    s ⊴ₗ (f ⊗ₘ g) ≫ (tensorIso s X' Y').hom =
      (tensorIso s X Y).hom ≫ (s ⊴ₗ f ⊗ₘ s ⊴ₗ g) :=
  (OplaxMonoidal.δ_natural (actionLeft C s) f g).symm

/-- The tensor comparison is compatible with the associator of the action. -/
@[reassoc]
theorem tensorIso_hom_tensor (s t : S) (X Y : C) :
    (tensorIso (s ⊗ t) X Y).hom ≫ ((αₗ s t X).hom ⊗ₘ (αₗ s t Y).hom) =
      (αₗ s t (X ⊗ Y)).hom ≫ s ⊴ₗ (tensorIso t X Y).hom ≫ (tensorIso s _ _).hom := by
  have := isMonoidal_assoc (C := C) s t
  have h : (tensorIso (s ⊗ t) X Y).inv ≫ (αₗ s t (X ⊗ Y)).hom =
      ((αₗ s t X).hom ⊗ₘ (αₗ s t Y).hom) ≫ (tensorIso s _ _).inv ≫ s ⊴ₗ (tensorIso t X Y).inv := by
    have h := NatTrans.IsMonoidal.tensor (τ := (actionLeftTensorIso C s t).hom) X Y
    simp only [Functor.LaxMonoidal.comp_μ, actionLeftTensorIso_hom_app] at h
    exact h
  rw [← cancel_epi (tensorIso (s ⊗ t) X Y).inv, Iso.inv_hom_id_assoc, reassoc_of% h]
  simp only [actionHomRight_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The unit comparison is compatible with the associator of the action. -/
@[reassoc]
theorem unitIso_hom_tensor (s t : S) :
    (unitIso C (s ⊗ t)).hom =
      (αₗ s t (𝟙_ C)).hom ≫ s ⊴ₗ (unitIso C t).hom ≫ (unitIso C s).hom := by
  have := isMonoidal_assoc (C := C) s t
  have h : (unitIso C (s ⊗ t)).inv ≫ (αₗ s t (𝟙_ C)).hom =
      (unitIso C s).inv ≫ s ⊴ₗ (unitIso C t).inv := by
    have h := NatTrans.IsMonoidal.unit (τ := (actionLeftTensorIso C s t).hom)
    simp only [Functor.LaxMonoidal.comp_ε, actionLeftTensorIso_hom_app] at h
    exact h
  rw [← cancel_epi (unitIso C (s ⊗ t)).inv, Iso.inv_hom_id, reassoc_of% h]
  simp only [actionHomRight_inv_hom_assoc, Iso.inv_hom_id]

/-- The tensor comparison is compatible with the associator of `C`. -/
@[reassoc]
theorem tensorIso_hom_associator (s : S) (X Y Z : C) :
    s ⊴ₗ (α_ X Y Z).hom ≫ (tensorIso s X (Y ⊗ Z)).hom ≫ (s ⊙ₗ X) ◁ (tensorIso s Y Z).hom =
      (tensorIso s (X ⊗ Y) Z).hom ≫ (tensorIso s X Y).hom ▷ (s ⊙ₗ Z) ≫ (α_ _ _ _).hom :=
  (OplaxMonoidal.associativity (actionLeft C s) X Y Z).symm

/-- The comparisons are compatible with the left unitor of `C`. -/
theorem tensorIso_hom_leftUnitor (s : S) (X : C) :
    s ⊴ₗ (λ_ X).hom =
      (tensorIso s (𝟙_ C) X).hom ≫ (unitIso C s).hom ▷ (s ⊙ₗ X) ≫ (λ_ (s ⊙ₗ X)).hom :=
  (OplaxMonoidal.left_unitality_hom (actionLeft C s) X).symm

/-- The comparisons are compatible with the right unitor of `C`. -/
theorem tensorIso_hom_rightUnitor (s : S) (X : C) :
    s ⊴ₗ (ρ_ X).hom =
      (tensorIso s X (𝟙_ C)).hom ≫ (s ⊙ₗ X) ◁ (unitIso C s).hom ≫ (ρ_ (s ⊙ₗ X)).hom :=
  (OplaxMonoidal.right_unitality_hom (actionLeft C s) X).symm

end Comparisons

end TensorAction

namespace EquivariantObject

open TensorAction

variable {H C : Type*} [Monoid H] [Category* C] [MonoidalCategory C]
  [MonoidalLeftAction (Discrete H) C] [TensorAction (Discrete H) C]

/-- The tensor product of equivariant objects, with `w_h = (u_h ⊗ v_h) ∘ J_h⁻¹`. -/
@[expose, simps]
def tensor (X Y : EquivariantObject H C) : EquivariantObject H C where
  obj := X.obj ⊗ Y.obj
  iso c := tensorIso c X.obj Y.obj ≪≫ (X.iso c ⊗ᵢ Y.iso c)
  iso_tensor c c' := by
    simp only [Iso.trans_hom, MonoidalCategory.tensorIso_hom, iso_tensor, actionHomRight_comp,
      ← tensorHom_comp_tensorHom, Category.assoc, tensorIso_hom_naturality_assoc,
      tensorIso_hom_tensor_assoc]

/-- The unit of `C` as an equivariant object. -/
@[expose, simps]
def unit : EquivariantObject H C where
  obj := 𝟙_ C
  iso c := unitIso C c
  iso_tensor c c' := unitIso_hom_tensor c c'

private theorem tensorMap_comm {X X' Y Y' : EquivariantObject H C} (f : X ⟶ X') (g : Y ⟶ Y')
    (c : Discrete H) :
    c ⊴ₗ (f.hom ⊗ₘ g.hom) ≫ (tensorIso c X'.obj Y'.obj ≪≫ (X'.iso c ⊗ᵢ Y'.iso c)).hom =
      (tensorIso c X.obj Y.obj ≪≫ (X.iso c ⊗ᵢ Y.iso c)).hom ≫ (f.hom ⊗ₘ g.hom) := by
  simp only [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Category.assoc,
    tensorIso_hom_naturality_assoc, tensorHom_comp_tensorHom, Hom.comm]

/-- The tensor product of morphisms of equivariant objects. -/
@[expose, simps]
def tensorMap {X X' Y Y' : EquivariantObject H C} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensor X Y ⟶ tensor X' Y' where
  hom := f.hom ⊗ₘ g.hom
  comm := by exact tensorMap_comm f g

private theorem associator_comm (X Y Z : EquivariantObject H C) (c : Discrete H) :
    c ⊴ₗ (α_ X.obj Y.obj Z.obj).hom ≫ (tensorIso c X.obj (Y.obj ⊗ Z.obj)).hom ≫
        ((X.iso c).hom ⊗ₘ (tensorIso c Y.obj Z.obj).hom ≫ ((Y.iso c).hom ⊗ₘ (Z.iso c).hom)) =
      ((tensorIso c (X.obj ⊗ Y.obj) Z.obj).hom ≫
        ((tensorIso c X.obj Y.obj).hom ≫ ((X.iso c).hom ⊗ₘ (Y.iso c).hom) ⊗ₘ (Z.iso c).hom)) ≫
        (α_ X.obj Y.obj Z.obj).hom := by
  rw [← whiskerLeft_comp_tensorHom, ← whiskerRight_comp_tensorHom, tensorIso_hom_associator_assoc]
  simp only [Category.assoc, associator_naturality]

private theorem leftUnitor_comm (X : EquivariantObject H C) (c : Discrete H) :
    c ⊴ₗ (λ_ X.obj).hom ≫ (X.iso c).hom =
      ((tensorIso c (𝟙_ C) X.obj).hom ≫ ((unitIso C c).hom ⊗ₘ (X.iso c).hom)) ≫
        (λ_ X.obj).hom := by
  simp only [tensorIso_hom_leftUnitor, tensorHom_def, Category.assoc, leftUnitor_naturality]

private theorem rightUnitor_comm (X : EquivariantObject H C) (c : Discrete H) :
    c ⊴ₗ (ρ_ X.obj).hom ≫ (X.iso c).hom =
      ((tensorIso c X.obj (𝟙_ C)).hom ≫ ((X.iso c).hom ⊗ₘ (unitIso C c).hom)) ≫
        (ρ_ X.obj).hom := by
  simp only [tensorIso_hom_rightUnitor, tensorHom_def', Category.assoc, rightUnitor_naturality]

@[simps]
instance : MonoidalCategoryStruct (EquivariantObject H C) where
  tensorObj := tensor
  tensorHom := tensorMap
  whiskerLeft X _ _ g := tensorMap (𝟙 X) g
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorUnit := unit
  associator X Y Z := isoMk (α_ X.obj Y.obj Z.obj) (by exact associator_comm X Y Z)
  leftUnitor X := isoMk (λ_ X.obj) (by exact leftUnitor_comm X)
  rightUnitor X := isoMk (ρ_ X.obj) (by exact rightUnitor_comm X)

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

/-- The comparison isomorphisms, all identities, that show that the forgetful functor induces the
monoidal structure. -/
def inducingData : Monoidal.InducingFunctorData (forget H C) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq X _ _ f :=
    (id_tensorHom X.obj f.hom).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_eq f Y :=
    (tensorHom_id f.hom Y.obj).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorHom_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  εIso := Iso.refl _
  associator_eq X Y Z := associator_refl X.obj Y.obj Z.obj
  leftUnitor_eq X := leftUnitor_refl X.obj
  rightUnitor_eq X := rightUnitor_refl X.obj

/-- **The monoidal category of equivariant objects** of an action by monoidal functors. -/
instance instMonoidalCategory : MonoidalCategory (EquivariantObject H C) :=
  Monoidal.induced (forget H C) inducingData

/-- The forgetful functor from equivariant objects is monoidal, with identities as comparisons. -/
instance instMonoidalForget : (forget H C).Monoidal :=
  (Monoidal.fromInducedCoreMonoidal (forget H C) inducingData).toMonoidal

end EquivariantObject

end TauCeti
