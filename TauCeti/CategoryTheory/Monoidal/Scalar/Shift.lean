/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.CommShift
public import TauCeti.CategoryTheory.Monoidal.Scalar.Center
import TauCeti.CategoryTheory.Monoidal.Shift

/-!
# The action of the central ring commutes with the shifts

Let `C` be a monoidal category with shifts by an additive monoid, whose tensor product commutes with
the shifts in the first variable, naturally in the second. Then the right action
`TauCeti.scalarRightHom` of a scalar `r : End (𝟙_ C)` commutes with the shifts. If `C` is
preadditive and the tensor product is additive in the second variable, then this action is the
central element `TauCeti.scalarRightRingHom C r`, which therefore commutes with the shifts.

The action on `X⟦a⟧` is conjugate to the shift of the action on `X`, and a scalar commutes with
every automorphism, so the unitors need no compatibility with the shifts.

## Main results

* `CategoryTheory.End.scalarRightHom_shift`: the action of a scalar on `X⟦a⟧` is the shift of its
  action on `X`, in a monoidal category.
* `CategoryTheory.End.scalarRightRingHom_app_shift`: the same for the action as a central element.
* `TauCeti.commShift_scalarRightRingHom`: the right action of a scalar is a natural transformation
  commuting with the shifts.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.End

open TauCeti

/-- The right action of a scalar on `X⟦a⟧` is the shift of its action on `X`, if the tensor product
commutes with the shifts in the first variable, naturally in the second. -/
theorem scalarRightHom_shift {C A : Type*} [Category* C] [MonoidalCategory C] [AddMonoid A]
    [HasShift C A] [∀ Y : C, (tensorRight Y).CommShift A]
    [∀ {Y Z : C} (f : Y ⟶ Z), NatTrans.CommShift ((curriedTensor C).flip.map f) A]
    (r : End (𝟙_ C)) (X : C) (a : A) :
    (scalarRightHom (X⟦a⟧) r).asHom = (scalarRightHom X r).asHom⟦a⟧' := by
  -- The action on `X⟦a⟧` is conjugate to the shift of the action on `X`, by an automorphism `w`.
  let w : X⟦a⟧ ≅ X⟦a⟧ := (ρ_ (X⟦a⟧)).symm ≪≫ ((tensorRight (𝟙_ C)).commShiftIso a).app X ≪≫
    (shiftFunctor C a).mapIso (ρ_ X)
  have key : (scalarRightHom (X⟦a⟧) r).asHom =
      w.hom ≫ (scalarRightHom X r).asHom⟦a⟧' ≫ w.inv := by
    simp [w, scalarRightHom_apply_asHom, shift_whiskerLeft]
  -- The action commutes with every automorphism, so the conjugation is trivial.
  rw [← cancel_epi w.hom, ← scalarRightHom_naturality, key]
  simp

/-- The right action of a scalar, as a central element, commutes with the shifts if the tensor
product commutes with the shifts in the first variable, naturally in the second. -/
theorem scalarRightRingHom_app_shift {C A : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [(tensoringRight C).Additive] [AddMonoid A] [HasShift C A]
    [∀ Y : C, (tensorRight Y).CommShift A]
    [∀ {Y Z : C} (f : Y ⟶ Z), NatTrans.CommShift ((curriedTensor C).flip.map f) A]
    (r : End (𝟙_ C)) (X : C) (a : A) :
    (scalarRightRingHom C r).app (X⟦a⟧) = ((scalarRightRingHom C r).app X)⟦a⟧' := by
  simp only [scalarRightRingHom_app_eq_scalarRightHom, scalarRightHom_shift]

end CategoryTheory.End

namespace TauCeti

variable {C A : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(tensoringRight C).Additive] [AddMonoid A] [HasShift C A]
  [∀ Y : C, (tensorRight Y).CommShift A]
  [∀ {Y Z : C} (f : Y ⟶ Z), NatTrans.CommShift ((curriedTensor C).flip.map f) A]

/-- The right action of a scalar is a central element commuting with the shifts, if the tensor
product commutes with the shifts in the first variable, naturally in the second. -/
instance commShift_scalarRightRingHom (r : End (𝟙_ C)) :
    NatTrans.CommShift (scalarRightRingHom C r).asHom A :=
  ⟨fun a ↦ by
    ext X
    simpa using (End.scalarRightRingHom_app_shift r X a).symm⟩

end TauCeti
