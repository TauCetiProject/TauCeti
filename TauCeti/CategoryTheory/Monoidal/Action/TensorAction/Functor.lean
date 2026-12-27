/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.TensorAction

import Mathlib.CategoryTheory.CommSq

/-!
# Monoidal functors that commute with tensor actions

Let a monoidal category `S` act on monoidal categories `C` and `D` by monoidal functors, and let
`F : C ⥤ D` be a monoidal functor with lineators `s ⊙ₗ F X ⟶ F (s ⊙ₗ X)`. The functor `F` commutes
with the actions as a monoidal functor if the lineator of each `s : S` is a monoidal
transformation. Then the lineators are compatible with the tensor comparisons
`s ⊙ₗ (X ⊗ Y) ≅ (s ⊙ₗ X) ⊗ (s ⊙ₗ Y)` and the unit comparisons `s ⊙ₗ 𝟙_ ≅ 𝟙_` of the two actions.

## Main definitions

* `TauCeti.TensorAction.IsTensorLinear`: the lineators of `F` are monoidal transformations.

## Main results

* `TauCeti.TensorAction.IsTensorLinear.actionHomRight_μ_comp_μₗ` and `actionHomRight_ε_comp_μₗ`:
  the compatibility of the lineators with the tensor and the unit comparisons.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Definition 2.7.1 and §4.15.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor

namespace TauCeti.TensorAction

variable {S C D : Type*} [Category* S] [MonoidalCategory S] [Category* C] [MonoidalCategory C]
  [Category* D] [MonoidalCategory D] [MonoidalLeftAction S C] [MonoidalLeftAction S D]
  [TensorAction S C] [TensorAction S D]

variable (S) in
/-- A lax monoidal functor that is lax linear for actions of `S` by monoidal functors is *tensor
linear* if its lineators are monoidal transformations. For `S = Discrete G` this is a monoidal
functor that commutes with the actions of the group `G`. -/
class IsTensorLinear (F : C ⥤ D) [F.LaxMonoidal] [F.LaxLeftLinear S] : Prop where
  /-- The lineators at each `s : S` are a monoidal transformation. -/
  isMonoidal_lineator (F) (s : S) : NatTrans.IsMonoidal (LaxLeftLinear.lineator F s)

attribute [instance] IsTensorLinear.isMonoidal_lineator

namespace IsTensorLinear

variable (F : C ⥤ D) [F.LaxMonoidal] [F.LaxLeftLinear S] [IsTensorLinear S F] (s : S)

/-- The lineators are compatible with the tensor comparisons of the actions. -/
@[reassoc]
theorem actionHomRight_μ_comp_μₗ (X Y : C) :
    s ⊴ₗ LaxMonoidal.μ F X Y ≫ LaxLeftLinear.μₗ F s (X ⊗ Y) ≫
        F.map (actionTensorObjIso s X Y).hom =
      (actionTensorObjIso s (F.obj X) (F.obj Y)).hom ≫
        (LaxLeftLinear.μₗ F s X ⊗ₘ LaxLeftLinear.μₗ F s Y) ≫ LaxMonoidal.μ F (s ⊙ₗ X) (s ⊙ₗ Y) := by
  have h := NatTrans.IsMonoidal.tensor (τ := LaxLeftLinear.lineator F s) X Y
  rw [LaxLeftLinear.lineator_app, LaxLeftLinear.lineator_app, LaxLeftLinear.lineator_app] at h
  have p : CommSq (actionTensorObjIso s (F.obj X) (F.obj Y)).inv
      ((LaxLeftLinear.μₗ F s X ⊗ₘ LaxLeftLinear.μₗ F s Y) ≫ LaxMonoidal.μ F (s ⊙ₗ X) (s ⊙ₗ Y))
      (s ⊴ₗ LaxMonoidal.μ F X Y ≫ LaxLeftLinear.μₗ F s (X ⊗ Y))
      (F.map (actionTensorObjIso s X Y).inv) := ⟨by
    rw [← Category.assoc, Category.assoc (_ ⊗ₘ _), actionTensorObjIso_inv, actionTensorObjIso_inv]
    exact h⟩
  rw [← Category.assoc]
  exact (CommSq.horiz_inv (f := (actionTensorObjIso s (F.obj X) (F.obj Y)).symm)
    (i := (F.mapIso (actionTensorObjIso s X Y)).symm) p).w.symm

/-- The lineators are compatible with the unit comparisons of the actions. -/
@[reassoc]
theorem actionHomRight_ε_comp_μₗ :
    s ⊴ₗ LaxMonoidal.ε F ≫ LaxLeftLinear.μₗ F s (𝟙_ C) ≫ F.map (actionTensorUnitIso C s).hom =
      (actionTensorUnitIso D s).hom ≫ LaxMonoidal.ε F := by
  have h := NatTrans.IsMonoidal.unit (τ := LaxLeftLinear.lineator F s)
  rw [LaxLeftLinear.lineator_app] at h
  have p : CommSq (actionTensorUnitIso D s).inv
      (LaxMonoidal.ε F) (s ⊴ₗ LaxMonoidal.ε F ≫ LaxLeftLinear.μₗ F s (𝟙_ C))
      (F.map (actionTensorUnitIso C s).inv) := ⟨by
    rw [← Category.assoc, actionTensorUnitIso_inv, actionTensorUnitIso_inv]
    exact h⟩
  rw [← Category.assoc]
  exact (CommSq.horiz_inv (f := (actionTensorUnitIso D s).symm)
    (i := (F.mapIso (actionTensorUnitIso C s)).symm) p).w.symm

end IsTensorLinear

/-- The constructor of `IsTensorLinear` from the compatibility of the lineators with the comparisons
of the two actions. -/
theorem IsTensorLinear.of_comp_μₗ (F : C ⥤ D) [F.LaxMonoidal] [F.LaxLeftLinear S]
    (tensor : ∀ (s : S) (X Y : C),
      s ⊴ₗ LaxMonoidal.μ F X Y ≫ LaxLeftLinear.μₗ F s (X ⊗ Y) ≫
          F.map (actionTensorObjIso s X Y).hom =
        (actionTensorObjIso s (F.obj X) (F.obj Y)).hom ≫
          (LaxLeftLinear.μₗ F s X ⊗ₘ LaxLeftLinear.μₗ F s Y) ≫ LaxMonoidal.μ F (s ⊙ₗ X) (s ⊙ₗ Y))
    (unit : ∀ s : S,
      s ⊴ₗ LaxMonoidal.ε F ≫ LaxLeftLinear.μₗ F s (𝟙_ C) ≫ F.map (actionTensorUnitIso C s).hom =
        (actionTensorUnitIso D s).hom ≫ LaxMonoidal.ε F) :
    IsTensorLinear S F where
  isMonoidal_lineator s :=
    { unit := by
        have h := (CommSq.horiz_inv (f := actionTensorUnitIso D s)
          (i := F.mapIso (actionTensorUnitIso C s))
          ⟨(unit s).symm.trans (Category.assoc _ _ _).symm⟩).w
        rw [← Category.assoc, F.mapIso_inv, actionTensorUnitIso_inv, actionTensorUnitIso_inv] at h
        rw [LaxLeftLinear.lineator_app]
        exact h
      tensor X Y := by
        have h := (CommSq.horiz_inv (f := actionTensorObjIso s (F.obj X) (F.obj Y))
          (i := F.mapIso (actionTensorObjIso s X Y))
          ⟨(tensor s X Y).symm.trans (Category.assoc _ _ _).symm⟩).w
        rw [← Category.assoc, Category.assoc (_ ⊗ₘ _), F.mapIso_inv, actionTensorObjIso_inv,
          actionTensorObjIso_inv] at h
        rw [LaxLeftLinear.lineator_app, LaxLeftLinear.lineator_app, LaxLeftLinear.lineator_app]
        exact h }

end TauCeti.TensorAction
