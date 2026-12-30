/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Action.Basic
import TauCeti.CategoryTheory.Monoidal.Functor
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Actions by monoidal functors

Let a monoidal category `S` act on a monoidal category `C`. The action is a *tensor action* if each
functor `X ↦ s ⊙ₗ X` is monoidal, and the morphisms of `S` and the associator of the action act by
monoidal transformations. The unitor of the action is then monoidal too. For `S = Discrete G` this
is an action of the group `G` by monoidal autoequivalences.

## Main definitions

* `TauCeti.TensorAction`: an action of a monoidal category on a monoidal category by monoidal
  functors, with monoidal coherence transformations.
* `TauCeti.TensorAction.ofIsDiscrete`: the constructor for a discrete monoidal category `S`.
* `TauCeti.TensorAction.actionTensorObjIso`: the comparison `s ⊙ₗ (X ⊗ Y) ≅ (s ⊙ₗ X) ⊗ (s ⊙ₗ Y)`.
* `TauCeti.TensorAction.actionTensorUnitIso`: the comparison `s ⊙ₗ 𝟙_ C ≅ 𝟙_ C`.

## Main results

* `TauCeti.isMonoidal_actionUnitNatIso_hom`: the unitor of the action is monoidal, if the associator
  and the morphisms of `S` act by monoidal transformations.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Definition 2.7.1.
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor

/-- Let the functors `X ↦ s ⊙ₗ X` of an action be monoidal. If the associator of the action at the
unit of `S` is monoidal, and `ρ_ (𝟙_ S)` acts by a monoidal transformation, then the unitor of the
action is monoidal. -/
theorem isMonoidal_actionUnitNatIso_hom {S C : Type*} [Category* S] [MonoidalCategory S]
    [Category* C] [MonoidalCategory C] [MonoidalLeftAction S C] [∀ s : S, (actionLeft C s).Monoidal]
    (hρ : NatTrans.IsMonoidal (F₁ := actionLeft C (𝟙_ S ⊗ 𝟙_ S)) (F₂ := actionLeft C (𝟙_ S))
      ((curriedAction S C).map (ρ_ (𝟙_ S)).hom))
    (hα : NatTrans.IsMonoidal (actionLeftTensorIso C (𝟙_ S) (𝟙_ S)).hom) :
    NatTrans.IsMonoidal (actionUnitNatIso S C).hom := by
  let F := actionLeft C (𝟙_ S)
  let l := (actionUnitNatIso S C).hom
  have : F.Faithful := .of_iso (actionUnitNatIso S C).symm
  have key (X : C) : ((curriedAction S C).map (ρ_ (𝟙_ S)).hom).app X =
      (actionLeftTensorIso C (𝟙_ S) (𝟙_ S)).hom.app X ≫ F.map (l.app X) :=
    (MonoidalLeftAction.rightUnitor_actionHom (𝟙_ S) X).trans <| by
      rw [actionLeftTensorIso_hom_app]
      rfl
  -- By `key`, whiskering `l` with the faithful functor `F` gives a composite of monoidal maps.
  have h : Functor.whiskerRight l F = (actionLeftTensorIso C (𝟙_ S) (𝟙_ S)).inv ≫
      (curriedAction S C).map (ρ_ (𝟙_ S)).hom ≫ F.leftUnitor.inv := by
    ext X
    simp only [NatTrans.comp_app, key, Category.assoc, Iso.inv_hom_id_app_assoc]
    exact (Category.comp_id _).symm
  have : NatTrans.IsMonoidal (Functor.whiskerRight l F) := by
    rw [h]
    infer_instance
  exact .of_whiskerRight l F

/-- **An action by monoidal functors** of a monoidal category `S` on a monoidal category `C`: each
functor `X ↦ s ⊙ₗ X` is monoidal, and the morphisms of `S` and the associator of the action act by
monoidal transformations. The unitor of the action is then monoidal too, see
`TensorAction.isMonoidal_unit`. For `S = Discrete G` this is an action of the group `G` by monoidal
autoequivalences. -/
class TensorAction (S C : Type*) [Category* S] [MonoidalCategory S] [Category* C]
    [MonoidalCategory C] [MonoidalLeftAction S C] where
  /-- The action functors are monoidal. -/
  [monoidal (s : S) : (actionLeft C s).Monoidal]
  /-- Morphisms of `S` act by monoidal transformations. -/
  isMonoidal_map {s t : S} (f : s ⟶ t) : NatTrans.IsMonoidal ((curriedAction S C).map f)
  /-- The associator of the action is monoidal. -/
  isMonoidal_assoc (s t : S) : NatTrans.IsMonoidal (actionLeftTensorIso C s t).hom

namespace TensorAction

attribute [instance_reducible, instance] monoidal
attribute [instance] isMonoidal_map isMonoidal_assoc

/-- The unitor of a tensor action is monoidal. -/
instance isMonoidal_unit {S C : Type*} [Category* S] [MonoidalCategory S] [Category* C]
    [MonoidalCategory C] [MonoidalLeftAction S C] [TensorAction S C] :
    NatTrans.IsMonoidal (actionUnitNatIso S C).hom :=
  isMonoidal_actionUnitNatIso_hom (isMonoidal_map _) (isMonoidal_assoc _ _)

section Group

variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
  [MonoidalLeftAction (Discrete G) C] [TensorAction (Discrete G) C]

/-- The forward functor has the tensor action's monoidal structure at `g`. -/
instance instMonoidalActionLeftEquivalenceFunctor (g : G) :
    (actionLeftEquivalence C g).functor.Monoidal :=
  inferInstanceAs (actionLeft C (Discrete.mk g)).Monoidal

/-- The inverse functor has the tensor action's monoidal structure at `g⁻¹`. -/
instance instMonoidalActionLeftEquivalenceInverse (g : G) :
    (actionLeftEquivalence C g).inverse.Monoidal :=
  inferInstanceAs (actionLeft C (Discrete.mk g⁻¹)).Monoidal

/-- The action equivalence of a group element is monoidal for the tensor action structures
on the functors of `g` and `g⁻¹`. -/
instance isMonoidal_actionLeftEquivalence (g : G) : (actionLeftEquivalence C g).IsMonoidal := by
  let u := (actionUnitNatIso (Discrete G) C).inv ≫
    (curriedAction (Discrete G) C).map (Discrete.eqToIso (inv_mul_cancel g)).inv ≫
    (actionLeftTensorIso C (Discrete.mk g⁻¹) (Discrete.mk g)).hom
  have hu : NatTrans.IsMonoidal u := by
    dsimp only [u]
    infer_instance
  have h : (actionLeftEquivalence C g).unit = u := by
    ext d
    simp only [u, NatTrans.comp_app, actionLeftTensorIso_hom_app]
    exact actionLeftEquivalence_unitIso_hom_app C g d
  have : NatTrans.IsMonoidal (actionLeftEquivalence C g).unit := by
    rw [h]
    exact hu
  exact Equivalence.isMonoidal_of_isMonoidal_unit _

end Group

section Discrete

variable {S C : Type*} [Category* S] [MonoidalCategory S] [IsDiscrete S] [Category* C]
  [MonoidalCategory C] [MonoidalLeftAction S C]

/-- If `S` is discrete, each morphism of `S` acts by a monoidal transformation, because it is an
identity. -/
theorem isMonoidal_curriedAction_map [∀ s : S, (actionLeft C s).Monoidal] {s t : S} (f : s ⟶ t) :
    NatTrans.IsMonoidal (F₁ := actionLeft C s) (F₂ := actionLeft C t)
      ((curriedAction S C).map f) := by
  obtain rfl := obj_ext_of_isDiscrete f
  obtain rfl : f = 𝟙 s := Subsingleton.elim _ _
  rw [Functor.map_id]
  exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (actionLeft C s)))

-- `ofIsDiscrete` is an `abbrev`, because it constructs an instance.
/-- An action of a discrete monoidal category, for example of `Discrete G` for a group `G`, is a
tensor action if the action functors are monoidal and the associator of the action is a monoidal
transformation. There is no condition on the morphisms of `S`. -/
abbrev ofIsDiscrete [∀ s : S, (actionLeft C s).Monoidal]
    (isMonoidal_assoc : ∀ s t : S, NatTrans.IsMonoidal (actionLeftTensorIso C s t).hom) :
    TensorAction S C where
  isMonoidal_map := isMonoidal_curriedAction_map
  isMonoidal_assoc := isMonoidal_assoc

end Discrete

variable {S C : Type*} [Category* S] [MonoidalCategory S] [Category* C] [MonoidalCategory C]
  [MonoidalLeftAction S C] [TensorAction S C]

/-- The tensor comparison `s ⊙ₗ (X ⊗ Y) ≅ (s ⊙ₗ X) ⊗ (s ⊙ₗ Y)` of an action by monoidal
functors. -/
def actionTensorObjIso (s : S) (X Y : C) : s ⊙ₗ (X ⊗ Y) ≅ (s ⊙ₗ X) ⊗ (s ⊙ₗ Y) :=
  (Monoidal.μIso (actionLeft C s) X Y).symm

/-- The tensor comparison is the oplax comparison of the action functor. -/
theorem actionTensorObjIso_hom (s : S) (X Y : C) :
    (actionTensorObjIso s X Y).hom = OplaxMonoidal.δ (actionLeft C s) X Y := (rfl)

/-- The inverse of the tensor comparison is the lax comparison of the action functor. -/
theorem actionTensorObjIso_inv (s : S) (X Y : C) :
    (actionTensorObjIso s X Y).inv = LaxMonoidal.μ (actionLeft C s) X Y := (rfl)

variable (C) in
/-- The unit comparison `s ⊙ₗ 𝟙_ C ≅ 𝟙_ C` of an action by monoidal functors. -/
def actionTensorUnitIso (s : S) : s ⊙ₗ (𝟙_ C) ≅ 𝟙_ C :=
  (Monoidal.εIso (actionLeft C s)).symm

/-- The unit comparison is the oplax comparison of the action functor. -/
theorem actionTensorUnitIso_hom (s : S) :
    (actionTensorUnitIso C s).hom = OplaxMonoidal.η (actionLeft C s) := (rfl)

/-- The inverse of the unit comparison is the lax comparison of the action functor. -/
theorem actionTensorUnitIso_inv (s : S) :
    (actionTensorUnitIso C s).inv = LaxMonoidal.ε (actionLeft C s) := (rfl)

/-! The laws of the comparisons: naturality, and compatibility with the associators and the unitors
of the action and of `C`. -/

-- The proofs use the laws of the monoidal functors `actionLeft C s`: `(actionLeft C s).obj X` is
-- `s ⊙ₗ X` and `(actionLeft C s).map f` is `s ⊴ₗ f`, both by definition.

/-- The tensor comparison is natural in the objects of `C`. -/
@[reassoc]
theorem actionTensorObjIso_hom_naturality (s : S) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    s ⊴ₗ (f ⊗ₘ g) ≫ (actionTensorObjIso s X' Y').hom =
      (actionTensorObjIso s X Y).hom ≫ (s ⊴ₗ f ⊗ₘ s ⊴ₗ g) :=
  (OplaxMonoidal.δ_natural (actionLeft C s) f g).symm

/-- The tensor comparison is natural in the acting object. -/
@[reassoc]
theorem actionTensorObjIso_hom_naturality_left {s t : S} (f : s ⟶ t) (X Y : C) :
    f ⊵ₗ (X ⊗ Y) ≫ (actionTensorObjIso t X Y).hom =
      (actionTensorObjIso s X Y).hom ≫ (f ⊵ₗ X ⊗ₘ f ⊵ₗ Y) :=
  (NatTrans.IsMonoidal.δ_comp_tensorHom_app ((curriedAction S C).map f) X Y).symm

/-- The unit comparison is natural in the acting object. -/
@[reassoc (attr := simp)]
theorem actionTensorUnitIso_hom_naturality {s t : S} (f : s ⟶ t) :
    f ⊵ₗ (𝟙_ C) ≫ (actionTensorUnitIso C t).hom = (actionTensorUnitIso C s).hom :=
  NatTrans.IsMonoidal.app_comp_η ((curriedAction S C).map f)

/-- The tensor comparison is compatible with the associator of the action. -/
@[reassoc]
theorem actionTensorObjIso_hom_tensor (s t : S) (X Y : C) :
    (actionTensorObjIso (s ⊗ t) X Y).hom ≫ ((αₗ s t X).hom ⊗ₘ (αₗ s t Y).hom) =
      (αₗ s t (X ⊗ Y)).hom ≫ s ⊴ₗ (actionTensorObjIso t X Y).hom ≫
        (actionTensorObjIso s _ _).hom := by
  have h := NatTrans.IsMonoidal.δ_comp_tensorHom_app (actionLeftTensorIso C s t).hom X Y
  simp only [OplaxMonoidal.comp_δ, actionLeftTensorIso_hom_app] at h
  exact h

/-- The unit comparison is compatible with the associator of the action. -/
@[reassoc]
theorem actionTensorUnitIso_hom_tensor (s t : S) :
    (actionTensorUnitIso C (s ⊗ t)).hom =
      (αₗ s t (𝟙_ C)).hom ≫ s ⊴ₗ (actionTensorUnitIso C t).hom ≫
        (actionTensorUnitIso C s).hom := by
  have h := NatTrans.IsMonoidal.app_comp_η (actionLeftTensorIso C s t).hom
  simp only [OplaxMonoidal.comp_η, actionLeftTensorIso_hom_app] at h
  exact h.symm

/-- The tensor comparison at the unit of `S` is given by the unitor of the action. -/
@[reassoc (attr := simp)]
theorem actionTensorObjIso_hom_unit (X Y : C) :
    (actionTensorObjIso (𝟙_ S) X Y).hom ≫ ((λₗ X).hom ⊗ₘ (λₗ Y).hom) = (λₗ (X ⊗ Y)).hom := by
  have h := NatTrans.IsMonoidal.δ_comp_tensorHom_app (actionUnitNatIso S C).hom X Y
  rw [OplaxMonoidal.id_δ, Category.comp_id] at h
  exact h

/-- The unit comparison at the unit of `S` is the unitor of the action. -/
@[simp]
theorem actionTensorUnitIso_unit : actionTensorUnitIso C (𝟙_ S) = λₗ (𝟙_ C) := by
  have h := NatTrans.IsMonoidal.app_comp_η (actionUnitNatIso S C).hom
  rw [OplaxMonoidal.id_η, Category.comp_id] at h
  exact Iso.ext h.symm

/-- The tensor comparison is compatible with the associator of `C`. -/
@[reassoc]
theorem actionTensorObjIso_hom_associator (s : S) (X Y Z : C) :
    s ⊴ₗ (α_ X Y Z).hom ≫ (actionTensorObjIso s X (Y ⊗ Z)).hom ≫
        (s ⊙ₗ X) ◁ (actionTensorObjIso s Y Z).hom =
      (actionTensorObjIso s (X ⊗ Y) Z).hom ≫ (actionTensorObjIso s X Y).hom ▷ (s ⊙ₗ Z) ≫
        (α_ _ _ _).hom :=
  (OplaxMonoidal.associativity (actionLeft C s) X Y Z).symm

/-- The action on the left unitor of `C`, in terms of the comparisons. -/
theorem actionHomRight_leftUnitor_hom (s : S) (X : C) :
    s ⊴ₗ (λ_ X).hom = (actionTensorObjIso s (𝟙_ C) X).hom ≫
      (actionTensorUnitIso C s).hom ▷ (s ⊙ₗ X) ≫ (λ_ (s ⊙ₗ X)).hom :=
  (OplaxMonoidal.left_unitality_hom (actionLeft C s) X).symm

/-- The action on the right unitor of `C`, in terms of the comparisons. -/
theorem actionHomRight_rightUnitor_hom (s : S) (X : C) :
    s ⊴ₗ (ρ_ X).hom = (actionTensorObjIso s X (𝟙_ C)).hom ≫
      (s ⊙ₗ X) ◁ (actionTensorUnitIso C s).hom ≫ (ρ_ (s ⊙ₗ X)).hom :=
  (OplaxMonoidal.right_unitality_hom (actionLeft C s) X).symm

end TensorAction

end TauCeti
