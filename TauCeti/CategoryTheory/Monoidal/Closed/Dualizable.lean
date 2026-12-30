/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
public import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Closed.Unit
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.TensorStrength
import TauCeti.CategoryTheory.Monoidal.Opposite.Rigid
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed

/-!
# Tensoring an internal hom in closed monoidal categories

In a monoidal category there is a natural morphism `[A, X] ⊗ Y ⟶ [A, X ⊗ Y]` for a closed object
`A`. For `X = 𝟙_ C` it is the dual-tensor comparison `TauCeti.dualTensorIhom`, up to the left
unitor, so its invertibility at `Y = A` makes `[A, 𝟙_ C]` a left dual of `A`.

It is an isomorphism when `A` or `Y` has a left dual. In a closed symmetric monoidal category that
is compactly generated with compact unit, Clausen and Scholze (Lecture VIII) call an object `Y`
nuclear when the induced map `Hom(𝟙_ C, [A, 𝟙_ C] ⊗ Y) → Hom(A, Y)` is bijective for every compact
object `A`. An isomorphism `[A, 𝟙_ C] ⊗ Y ⟶ [A, Y]` implies this, by applying `Hom(𝟙_ C, -)`, so
the condition holds when `Y` has a left dual.

In a preadditive monoidal category, a finite decomposition `∑ i, u i ≫ v i` of an endomorphism of
`A` through the unit gives a morphism in the opposite direction whose composites with the
comparison are induced by that endomorphism.

## Main definitions

* `CategoryTheory.MonoidalClosed.ihomTensorStrength`: the tensor strength `[A, X] ⊗ Y ⟶ [A, X ⊗ Y]`.
* `CategoryTheory.MonoidalClosed.dualTensorIhomFlip`: the dual-tensor comparison
  `[A, 𝟙_ C] ⊗ Y ⟶ [A, Y]` as a natural transformation in `A`, for fixed `Y`.
* `CategoryTheory.MonoidalClosed.ihomTensorToTensorIhom`: the morphism
  `[A, X ⊗ Y] ⟶ [A, X] ⊗ Y` given by maps `u i : A ⟶ 𝟙_ C` and `v i : 𝟙_ C ⟶ A`.

## Main results

* `CategoryTheory.MonoidalClosed.isIso_ihomTensorStrength_of_exactPairing`: the strength is an
  isomorphism when `A` has a left dual.
* `CategoryTheory.MonoidalClosed.isIso_ihomTensorStrength_of_exactPairing_right`: it is an
  isomorphism when `Y` has a left dual.
* `CategoryTheory.MonoidalClosed.isIso_dualTensorIhom_app_of_exactPairing`: when `Y` has a left
  dual, the dual-tensor comparison `[A, 𝟙_ C] ⊗ Y ⟶ [A, Y]` is an isomorphism.

* `CategoryTheory.MonoidalClosed.isIso_dualTensorIhom_app_of_isInvertible`: the same
  comparison is an isomorphism for closed `A` and invertible `D` at `Y = D`.
* `CategoryTheory.MonoidalClosed.dualTensorIhom_app_tensor`: for closed `A`, the comparison at
  `X ⊗ Y` factors through the comparison at `X` tensored with `Y`.
* `CategoryTheory.MonoidalClosed.isIso_dualTensorIhom_app_tensor`: for closed `A`, invertibility
  at `X` extends to `X ⊗ Y` if the tensor strength at `X, Y` is invertible.
* `CategoryTheory.MonoidalClosed.pre_app_whiskerRight_comp_dualTensorIhom_app`: the dual-tensor
  comparison is natural in the closed object `A`.

## References

* D. Clausen and P. Scholze, *Condensed Mathematics and Complex Geometry*, Lecture VIII, for
  nuclear objects.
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
  -- The whiskerings and the associator of the opposite action are by definition `A ◁ _`,
  -- `_ ▷ Y` and `(α_ _ _ _).inv`, and `ihomTensorStrength` is the `unmop` of the general strength.
  exact h

/-- Evaluating after the tensor strength evaluates the internal hom and tensors with `Y`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_ihomTensorStrength_comp_ev (X Y : C) :
    A ◁ ihomTensorStrength A X Y ≫ (ihom.ev A).app (X ⊗ Y) =
      (α_ A ((ihom A).obj X) Y).inv ≫ (ihom.ev A).app X ▷ Y := by
  rw [← uncurry_eq, uncurry_ihomTensorStrength]

/-- The tensor strength by the unit is the right unitor. -/
@[reassoc]
theorem ihomTensorStrength_rightUnitor (X : C) :
    ihomTensorStrength A X (𝟙_ C) ≫ (ihom A).map (ρ_ X).hom = (ρ_ ((ihom A).obj X)).hom := by
  -- The `unmop` of the unit law of the general strength: the unitor of the opposite action is by
  -- definition the right unitor of `C`.
  exact congrArg (·.unmop)
    (MonoidalLeftAction.internalHomTensorStrength_unit (actionRightAdjunction A) X)

/-- The tensor strength by `Y ⊗ Y'` is the tensor strength by `Y` followed by the one by `Y'`. -/
@[reassoc]
theorem ihomTensorStrength_associator (X Y Y' : C) :
    ihomTensorStrength A X (Y ⊗ Y') ≫ (ihom A).map (α_ X Y Y').inv =
      (α_ ((ihom A).obj X) Y Y').inv ≫ ihomTensorStrength A X Y ▷ Y' ≫
        ihomTensorStrength A (X ⊗ Y) Y' := by
  -- The `unmop` of associativity of the general strength: the tensor product, whiskerings and
  -- associators of `Cᴹᵒᵖ` and of its action are by definition those of `C` with the factors
  -- swapped.
  exact congrArg (·.unmop) (MonoidalLeftAction.internalHomTensorStrength_tensor
    (actionRightAdjunction A) (mop Y') (mop Y) X)

/-- The tensor strength is an isomorphism when `A` has a left dual `D`. -/
theorem isIso_ihomTensorStrength_of_exactPairing (D : C) [ExactPairing D A] (X Y : C) :
    IsIso (ihomTensorStrength A X Y) := by
  -- `[A, -]` is tensoring with `D`.
  let θ (Z : C) : D ⊗ Z ≅ (ihom A).obj Z := (TauCeti.ihomIsoTensorLeft D A).symm.app Z
  have hθ (Z : C) : uncurry (θ Z).hom = (α_ A D Z).inv ≫ ε_ D A ▷ Z ≫ (λ_ Z).hom := by
    rw [uncurry_eq]
    exact TauCeti.whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev Z
  have h : (θ X).hom ▷ Y ≫ ihomTensorStrength A X Y =
      (α_ D X Y).hom ≫ (θ (X ⊗ Y)).hom := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_ihomTensorStrength, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, ← uncurry_eq, uncurry_natural_left, hθ, hθ]
    monoidal
  have h' : ihomTensorStrength A X Y =
      inv ((θ X).hom ▷ Y) ≫ (α_ D X Y).hom ≫ (θ (X ⊗ Y)).hom := by
    rw [← h, IsIso.inv_hom_id_assoc]
  rw [h']
  infer_instance

instance isIso_ihomTensorStrength_of_hasLeftDual [HasLeftDual A] (X Y : C) :
    IsIso (ihomTensorStrength A X Y) :=
  isIso_ihomTensorStrength_of_exactPairing A (ᘁA) X Y

/-- The tensor strength `[A, X] ⊗ Y ⟶ [A, X ⊗ Y]` is an isomorphism when `Y` has a left dual
`D`. -/
theorem isIso_ihomTensorStrength_of_exactPairing_right (D X Y : C) [ExactPairing D Y] :
    IsIso (ihomTensorStrength A X Y) := by
  have := MonoidalLeftAction.internalHomTensorStrength_isIso_of_exactPairing
    (actionRightAdjunction A) (mop Y) (mop D) X
  -- `ihomTensorStrength` is by definition the `unmop` of the general strength, and `mop Y` acts by
  -- `_ ⊗ Y`, so the two morphisms have the same source and target; `unmop` preserves isomorphisms.
  exact inferInstanceAs (IsIso (MonoidalLeftAction.internalHomTensorStrength
    (actionRightAdjunction A) (mop Y) X).unmop)

/-- The tensor strength `[A, X] ⊗ Y ⟶ [A, X ⊗ Y]` is an isomorphism when `Y` has a left dual. -/
instance isIso_ihomTensorStrength_of_hasLeftDual_right (X Y : C) [HasLeftDual Y] :
    IsIso (ihomTensorStrength A X Y) :=
  isIso_ihomTensorStrength_of_exactPairing_right A (ᘁY) X Y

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
      ihomTensorStrength A X Y ≫ (ihom A).map (f ▷ Y) :=
  -- The `unmop` of naturality of the general strength: the whiskering `_ ⊵ₗ` of the opposite action
  -- is by definition `_ ▷ Y`, and `(ihom A ⋙ mopFunctor C).map` unmops to `(ihom A).map`.
  (congrArg (·.unmop) (MonoidalLeftAction.internalHomTensorStrength_naturality
    (actionRightAdjunction A) (mop Y) f)).symm

/-- The tensor strength `[A, X] ⊗ Y ⟶ [A, X ⊗ Y]` is natural in `Y`. -/
@[reassoc]
theorem ihomTensorStrength_naturality_right (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    (ihom A).obj X ◁ f ≫ ihomTensorStrength A X Y' =
      ihomTensorStrength A X Y ≫ (ihom A).map (X ◁ f) :=
  -- The `unmop` of naturality in the acting object, at `f.mop`: whiskering by it in `Cᴹᵒᵖ` and in
  -- the action is by definition `_ ◁ f` and `X ◁ f` in `C`.
  (congrArg (·.unmop) (MonoidalLeftAction.internalHomTensorStrength_naturality_left
    (actionRightAdjunction A) f.mop X)).symm

/-- The dual-tensor comparison is the tensor strength at the unit, followed by the left unitor. -/
theorem dualTensorIhom_app_eq_ihomTensorStrength_comp (Z : C) :
    (TauCeti.dualTensorIhom A).app Z =
      ihomTensorStrength A (𝟙_ C) Z ≫ (ihom A).map (λ_ Z).hom := by
  apply uncurry_injective
  rw [TauCeti.dualTensorIhom_app, uncurry_curry, uncurry_natural_right,
    uncurry_ihomTensorStrength, Category.assoc]

/-- The dual-tensor comparison `[A, 𝟙] ⊗ Y ⟶ [A, Y]` is an isomorphism when `Y` has a left dual
`D`. -/
theorem isIso_dualTensorIhom_app_of_exactPairing (D Y : C) [ExactPairing D Y] :
    IsIso ((TauCeti.dualTensorIhom A).app Y) := by
  have := isIso_ihomTensorStrength_of_exactPairing_right A D (𝟙_ C) Y
  rw [dualTensorIhom_app_eq_ihomTensorStrength_comp]
  infer_instance

/-- The dual-tensor comparison `[A, 𝟙] ⊗ Y ⟶ [A, Y]` is an isomorphism when `Y` has a left
dual. -/
instance isIso_dualTensorIhom_app_of_hasLeftDual (Y : C) [HasLeftDual Y] :
    IsIso ((TauCeti.dualTensorIhom A).app Y) :=
  isIso_dualTensorIhom_app_of_exactPairing A (ᘁY) Y

/-- For an invertible target the dual-tensor comparison is invertible without a chosen dual. -/
instance isIso_dualTensorIhom_app_of_isInvertible (D : C) [IsInvertible D] :
    IsIso ((TauCeti.dualTensorIhom A).app D) := by
  let : HasLeftDual D := Classical.choice (IsInvertible.nonempty_hasLeftDual D)
  exact isIso_dualTensorIhom_app_of_hasLeftDual A D

/-- For a closed object `A`, the comparison at `X ⊗ Y` factors through the comparison at `X`
tensored with `Y` and the tensor strength. -/
-- This expands a comparison into a longer composite, so it is not a simp lemma.
@[reassoc]
theorem dualTensorIhom_app_tensor (X Y : C) :
    (TauCeti.dualTensorIhom A).app (X ⊗ Y) =
      (α_ ((ihom A).obj (𝟙_ C)) X Y).inv ≫ (TauCeti.dualTensorIhom A).app X ▷ Y ≫
        ihomTensorStrength A X Y := by
  rw [dualTensorIhom_app_eq_ihomTensorStrength_comp, leftUnitor_tensor_hom, Functor.map_comp,
    ← Category.assoc, ihomTensorStrength_associator]
  simp only [dualTensorIhom_app_eq_ihomTensorStrength_comp, comp_whiskerRight, Category.assoc,
    ihomTensorStrength_naturality_left]

/-- For a closed object `A`, if the comparison at `X` and the tensor strength at `X, Y` are
isomorphisms, the comparison at `X ⊗ Y` is an isomorphism. The strength condition holds in
particular when `Y` has a left dual. -/
instance isIso_dualTensorIhom_app_tensor (X Y : C)
    [IsIso ((TauCeti.dualTensorIhom A).app X)] [IsIso (ihomTensorStrength A X Y)] :
    IsIso ((TauCeti.dualTensorIhom A).app (X ⊗ Y)) := by
  rw [dualTensorIhom_app_tensor]
  infer_instance

variable {A} in
/-- The dual-tensor comparison `[A, 𝟙] ⊗ Y ⟶ [A, Y]` is natural in the closed object. -/
@[reassoc]
theorem pre_app_whiskerRight_comp_dualTensorIhom_app {B : C} [Closed B] (f : B ⟶ A) (Y : C) :
    (pre f).app (𝟙_ C) ▷ Y ≫ (TauCeti.dualTensorIhom B).app Y =
      (TauCeti.dualTensorIhom A).app Y ≫ (pre f).app Y := by
  simp [dualTensorIhom_app_eq_ihomTensorStrength_comp,
    pre_app_whiskerRight_comp_ihomTensorStrength_assoc]

end TensorStrength

/-- The dual-tensor comparison `[A, 𝟙] ⊗ Y ⟶ [A, Y]` as a natural transformation of functors of
`A`, for a fixed object `Y`. For fixed `A` it is the transformation `TauCeti.dualTensorIhom A`. -/
noncomputable def dualTensorIhomFlip [MonoidalClosed C] (Y : C) :
    (internalHom (C := C)).flip.obj (𝟙_ C) ⋙ tensorRight Y ⟶ (internalHom (C := C)).flip.obj Y where
  app A := (TauCeti.dualTensorIhom A.unop).app Y
  -- The functors `[-, 𝟙]` and `[-, Y]` send `f` to `(pre f.unop).app _`, by definition.
  naturality _ _ f := by exact pre_app_whiskerRight_comp_dualTensorIhom_app f.unop Y

@[simp]
theorem dualTensorIhomFlip_app [MonoidalClosed C] (Y : C) (A : Cᵒᵖ) :
    (dualTensorIhomFlip Y).app A = (TauCeti.dualTensorIhom A.unop).app Y := (rfl)

/-- Out of the unit, the tensor strength composes the two identifications `[𝟙, Z] ≅ Z`. -/
theorem ihomTensorStrength_unit [Closed (𝟙_ C)] (X Y : C) :
    ihomTensorStrength (𝟙_ C) X Y =
      (unitIsoSelf (X := X)).hom ▷ Y ≫ (unitIsoSelf (X := X ⊗ Y)).inv := by
  apply uncurry_injective
  rw [uncurry_ihomTensorStrength, uncurry_natural_left, unitIsoSelf_inv, uncurry_curry,
    leftUnitor_naturality, unitIsoSelf_hom, comp_whiskerRight, leftUnitor_tensor_hom,
    Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

section ToTensorIhom

variable {A : C} [Closed A] [Closed (𝟙_ C)] {ι : Type*} [Fintype ι]

/-- The morphism `[A, X ⊗ Y] ⟶ [A, X] ⊗ Y` given by morphisms `u i : A ⟶ 𝟙_ C` and
`v i : 𝟙_ C ⟶ A`: restrict along `v i`, identify `[𝟙, X ⊗ Y]` with `[𝟙, X] ⊗ Y`, and restrict
along `u i`. -/
noncomputable def ihomTensorToTensorIhom [Preadditive C] (u : ι → (A ⟶ 𝟙_ C))
    (v : ι → (𝟙_ C ⟶ A)) (X Y : C) : (ihom A).obj (X ⊗ Y) ⟶ (ihom A).obj X ⊗ Y :=
  ∑ i, (pre (v i)).app (X ⊗ Y) ≫ (unitIsoSelf (X := X ⊗ Y)).hom ≫
    (unitIsoSelf (X := X)).inv ▷ Y ≫ (pre (u i)).app X ▷ Y

variable [Preadditive C] [MonoidalPreadditive C]

/-- Tensor strength, then `ihomTensorToTensorIhom`, is restriction along `∑ i, u i ≫ v i`. -/
theorem ihomTensorStrength_comp_ihomTensorToTensorIhom (u : ι → (A ⟶ 𝟙_ C)) (v : ι → (𝟙_ C ⟶ A))
    (X Y : C) :
    ihomTensorStrength A X Y ≫ ihomTensorToTensorIhom u v X Y =
      (pre (∑ i, u i ≫ v i)).app X ▷ Y := by
  rw [ihomTensorToTensorIhom, pre_app_sum, sum_whiskerRight, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pre_app_whiskerRight_comp_ihomTensorStrength_assoc, ihomTensorStrength_unit,
    Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, pre_map,
    NatTrans.comp_app, comp_whiskerRight]

/-- `ihomTensorToTensorIhom`, then tensor strength, is restriction along `∑ i, u i ≫ v i`. -/
theorem ihomTensorToTensorIhom_comp_ihomTensorStrength (u : ι → (A ⟶ 𝟙_ C)) (v : ι → (𝟙_ C ⟶ A))
    (X Y : C) :
    ihomTensorToTensorIhom u v X Y ≫ ihomTensorStrength A X Y =
      (pre (∑ i, u i ≫ v i)).app (X ⊗ Y) := by
  rw [ihomTensorToTensorIhom, pre_app_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Category.assoc, Category.assoc, Category.assoc,
    pre_app_whiskerRight_comp_ihomTensorStrength, ihomTensorStrength_unit, Category.assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    Iso.hom_inv_id_assoc, pre_map, NatTrans.comp_app]

end ToTensorIhom

end CategoryTheory.MonoidalClosed
