/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Shift

/-!
# Shifts in the monoidal derived category

The tensor product of the monoidal category `DerivedCategory D` is isomorphic to the derived tensor
product by `TauCeti.derivedTensorIsoCurriedTensor`. Along this isomorphism the commutation of the
derived tensor product with the shifts in both variables, `TauCeti.derivedTensorCommShift₂Int`,
passes to the tensor product of `DerivedCategory D`.

## Main results

* `DerivedCategory.curriedTensorCommShift₂Int`: the tensor product of the derived category commutes
  with the shifts in both variables, with the signed interchange law.
* `TauCeti.derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorRight` and
  `TauCeti.derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorLeft`: the comparison isomorphisms
  correspond to `TauCeti.derivedTensorShift₁Iso` and `TauCeti.derivedTensorShift₂Iso`.

## References

* The Stacks Project, More on Algebra, Section 15.60, Tags 06Y2 and 064M.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor
open scoped MonoidalCategory

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

universe w

variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory D] [HasDerivedCategory.{w} D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]

namespace TauCeti

open DerivedCategory

local notation "θ" => derivedTensorIsoCurriedTensor D

/-- The tensor product of the derived category commutes with the shifts in both variables, with the
sign `(-1) ^ (m * n)` for the interchange of the shifts by `m` and `n`. This is
`TauCeti.derivedTensorCommShift₂Int`, transported along
`TauCeti.derivedTensorIsoCurriedTensor`. -/
instance _root_.DerivedCategory.curriedTensorCommShift₂Int :
    (MonoidalCategory.curriedTensor (DerivedCategory D)).CommShift₂Int :=
  .ofIso θ .int

/-- The isomorphism between the derived tensor product and the tensor product of the derived
category is compatible with the shifts in both variables. -/
instance commShift₂_derivedTensorIsoCurriedTensor_hom : NatTrans.CommShift₂ (θ).hom .int :=
  CommShift₂.ofIso_compatibility _ _

/-- The isomorphism `X⟦n⟧ ⊗ Y ≅ (X ⊗ Y)⟦n⟧` of the derived category corresponds to
`TauCeti.derivedTensorShift₁Iso`. -/
@[reassoc]
theorem derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorRight (X Y : DerivedCategory D)
    (n : ℤ) :
    ((θ).hom.app (X⟦n⟧)).app Y ≫ ((MonoidalCategory.tensorRight Y).commShiftIso n).hom.app X =
      ((derivedTensorShift₁Iso D n).hom.app X).app Y ≫ (((θ).hom.app X).app Y)⟦n⟧' := by
  have := NatTrans.CommShift₂.commShift_flipApp (τ := (θ).hom) (h := .int) Y
  simpa [commShiftIso_derivedTensor_flip_obj] using
    (NatTrans.shift_app_comm ((θ).hom.flipApp Y) n X).symm

/-- The isomorphism `X ⊗ Y⟦n⟧ ≅ (X ⊗ Y)⟦n⟧` of the derived category corresponds to
`TauCeti.derivedTensorShift₂Iso`. -/
@[reassoc]
theorem derivedTensorIsoCurriedTensor_comp_commShiftIso_tensorLeft (X Y : DerivedCategory D)
    (n : ℤ) :
    ((θ).hom.app X).app (Y⟦n⟧) ≫ ((MonoidalCategory.tensorLeft X).commShiftIso n).hom.app Y =
      ((derivedTensorShift₂Iso D n).hom.app X).app Y ≫ (((θ).hom.app X).app Y)⟦n⟧' := by
  have := NatTrans.CommShift₂.commShift_app (τ := (θ).hom) (h := .int) X
  simpa [commShiftIso_derivedTensor_obj] using
    (NatTrans.shift_app_comm ((θ).hom.app X) n Y).symm

end TauCeti
