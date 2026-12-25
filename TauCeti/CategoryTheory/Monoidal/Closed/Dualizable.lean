/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
public import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Closed.Unit
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.TensorStrength

/-!
# Tensoring an internal hom in closed monoidal categories

In a monoidal category there is a natural morphism `[A, X] ⊗ Y ⟶ [A, X ⊗ Y]` for a closed object
`A`. For `X = 𝟙_ C` it is the dual-tensor comparison `TauCeti.dualTensorIhom`, up to the left
unitor, so its invertibility makes `[A, 𝟙_ C]` a left dual of `A`.

In a preadditive monoidal category, a finite decomposition `∑ i, u i ≫ v i` of an endomorphism of
`A` through the unit gives a morphism in the opposite direction whose composites with the
comparison are induced by that endomorphism. For the identity of `A` this inverts the comparison.

## Main definitions

* `CategoryTheory.MonoidalClosed.ihomTensorStrength`: the tensor strength `[A, X] ⊗ Y ⟶ [A, X ⊗ Y]`.
* `CategoryTheory.MonoidalClosed.ihomTensorPseudoInverse`: the morphism in the opposite direction
  given by maps `u i : A ⟶ 𝟙_ C` and `v i : 𝟙_ C ⟶ A`.
-/

public section

universe v u

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section TensorStrength

variable (A : C) [Closed A]

open MonoidalOpposite

open MonoidalCategory.MonoidalLeftAction in
attribute [local instance] monoidalOppositeLeftAction

/-- The natural morphism `[A, X] ⊗ Y ⟶ [A, X ⊗ Y]`: evaluate, then tensor with `Y`. This is
`MonoidalLeftAction.internalHomTensorStrength` for the right action of `C` on itself. -/
noncomputable def ihomTensorStrength (X Y : C) :
    (ihom A).obj X ⊗ Y ⟶ (ihom A).obj (X ⊗ Y) :=
  (MonoidalLeftAction.internalHomTensorStrength (actionRightAdjunction A) (mop Y) X).unmop

/-- Uncurrying the tensor strength evaluates the internal hom and tensors with `Y`. -/
@[simp]
theorem uncurry_ihomTensorStrength (X Y : C) :
    uncurry (ihomTensorStrength A X Y) =
      (α_ A ((ihom A).obj X) Y).inv ≫ (ihom.ev A).app X ▷ Y := by
  have h := MonoidalLeftAction.internalHomTensorStrength_eval (actionRightAdjunction A) (mop Y) X
  rw [internalHomEval_actionRightAdjunction, internalHomEval_actionRightAdjunction] at h
  rw [uncurry_eq]
  exact h

/-- The tensor strength `[A, X] ⊗ Y ⟶ [A, X ⊗ Y]` is natural in the closed object. -/
@[reassoc]
theorem pre_app_whiskerRight_comp_ihomTensorStrength {B : C} [Closed B] (f : B ⟶ A) (X Y : C) :
    (pre f).app X ▷ Y ≫ ihomTensorStrength B X Y =
      ihomTensorStrength A X Y ≫ (pre f).app (X ⊗ Y) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_ihomTensorStrength, uncurry_pre_app,
    uncurry_ihomTensorStrength, associator_inv_naturality_middle_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    id_tensor_pre_app_comp_ev]

/-- The tensor strength `[A, X] ⊗ Y ⟶ [A, X ⊗ Y]` is natural in `X`. -/
@[reassoc]
theorem ihomTensorStrength_naturality_left {X X' : C} (f : X ⟶ X') (Y : C) :
    (ihom A).map f ▷ Y ≫ ihomTensorStrength A X' Y =
      ihomTensorStrength A X Y ≫ (ihom A).map (f ▷ Y) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_ihomTensorStrength, uncurry_natural_right,
    uncurry_ihomTensorStrength, associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
    ihom.ev_naturality, comp_whiskerRight, Category.assoc]

/-- The tensor strength `[A, X] ⊗ Y ⟶ [A, X ⊗ Y]` is natural in `Y`. -/
@[reassoc]
theorem ihomTensorStrength_naturality_right (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    (ihom A).obj X ◁ f ≫ ihomTensorStrength A X Y' =
      ihomTensorStrength A X Y ≫ (ihom A).map (X ◁ f) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_ihomTensorStrength, uncurry_natural_right,
    uncurry_ihomTensorStrength, associator_inv_naturality_right_assoc, whisker_exchange,
    Category.assoc]
  simp only [Functor.id_obj]

/-- The dual-tensor comparison is the tensor strength at the unit, followed by the left unitor. -/
theorem dualTensorIhom_app_eq_ihomTensorStrength_comp (Z : C) :
    (TauCeti.dualTensorIhom A).app Z =
      ihomTensorStrength A (𝟙_ C) Z ≫ (ihom A).map (λ_ Z).hom := by
  apply uncurry_injective
  rw [TauCeti.dualTensorIhom_app, uncurry_curry, uncurry_natural_right,
    uncurry_ihomTensorStrength, Category.assoc]

end TensorStrength

/-- Out of the unit, the tensor strength composes the two identifications `[𝟙, Z] ≅ Z`. -/
theorem ihomTensorStrength_unit [Closed (𝟙_ C)] (X Y : C) :
    ihomTensorStrength (𝟙_ C) X Y =
      (unitIsoSelf (X := X)).hom ▷ Y ≫ (unitIsoSelf (X := X ⊗ Y)).inv := by
  apply uncurry_injective
  rw [uncurry_ihomTensorStrength, uncurry_natural_left, unitIsoSelf_inv, uncurry_curry,
    leftUnitor_naturality, unitIsoSelf_hom, comp_whiskerRight, leftUnitor_tensor_hom,
    Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

section PseudoInverse

variable {A : C} [Closed A] [Closed (𝟙_ C)] {ι : Type*} [Fintype ι]

/-- The morphism `[A, X ⊗ Y] ⟶ [A, X] ⊗ Y` given by morphisms `u i : A ⟶ 𝟙_ C` and
`v i : 𝟙_ C ⟶ A`: restrict along `v i`, identify `[𝟙, X ⊗ Y]` with `[𝟙, X] ⊗ Y`, and restrict
along `u i`. -/
noncomputable def ihomTensorPseudoInverse [Preadditive C] (u : ι → (A ⟶ 𝟙_ C))
    (v : ι → (𝟙_ C ⟶ A)) (X Y : C) : (ihom A).obj (X ⊗ Y) ⟶ (ihom A).obj X ⊗ Y :=
  ∑ i, (pre (v i)).app (X ⊗ Y) ≫ (unitIsoSelf (X := X ⊗ Y)).hom ≫
    (unitIsoSelf (X := X)).inv ▷ Y ≫ (pre (u i)).app X ▷ Y

variable [Preadditive C] [MonoidalPreadditive C]

/-- The tensor strength followed by the pseudo-inverse is restriction along `∑ i, u i ≫ v i`. -/
theorem ihomTensorStrength_comp_ihomTensorPseudoInverse (u : ι → (A ⟶ 𝟙_ C)) (v : ι → (𝟙_ C ⟶ A))
    (X Y : C) :
    ihomTensorStrength A X Y ≫ ihomTensorPseudoInverse u v X Y =
      (pre (∑ i, u i ≫ v i)).app X ▷ Y := by
  rw [ihomTensorPseudoInverse, pre_app_sum, sum_whiskerRight, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pre_app_whiskerRight_comp_ihomTensorStrength_assoc, ihomTensorStrength_unit,
    Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, pre_map,
    NatTrans.comp_app, comp_whiskerRight]

/-- The pseudo-inverse followed by the tensor strength is restriction along `∑ i, u i ≫ v i`. -/
theorem ihomTensorPseudoInverse_comp_ihomTensorStrength (u : ι → (A ⟶ 𝟙_ C)) (v : ι → (𝟙_ C ⟶ A))
    (X Y : C) :
    ihomTensorPseudoInverse u v X Y ≫ ihomTensorStrength A X Y =
      (pre (∑ i, u i ≫ v i)).app (X ⊗ Y) := by
  rw [ihomTensorPseudoInverse, pre_app_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Category.assoc, Category.assoc, Category.assoc,
    pre_app_whiskerRight_comp_ihomTensorStrength, ihomTensorStrength_unit, Category.assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    Iso.hom_inv_id_assoc, pre_map, NatTrans.comp_app]

/-- If the identity of `A` factors through a finite sum of copies of the unit, then
`[A, X] ⊗ Y ⟶ [A, X ⊗ Y]` is an isomorphism. -/
theorem isIso_ihomTensorStrength_of_sum_eq_id (u : ι → (A ⟶ 𝟙_ C)) (v : ι → (𝟙_ C ⟶ A))
    (h : ∑ i, u i ≫ v i = 𝟙 A) (X Y : C) : IsIso (ihomTensorStrength A X Y) :=
  ⟨ihomTensorPseudoInverse u v X Y,
    by rw [ihomTensorStrength_comp_ihomTensorPseudoInverse, h, pre_id, NatTrans.id_app,
      id_whiskerRight],
    by rw [ihomTensorPseudoInverse_comp_ihomTensorStrength, h, pre_id, NatTrans.id_app]⟩

end PseudoInverse

end CategoryTheory.MonoidalClosed
