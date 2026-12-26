/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import TauCeti.CategoryTheory.Center.Basic
public import TauCeti.CategoryTheory.Monoidal.Scalar.Center

/-!
# The action of the central ring commutes with the shifts

Let `C` be a preadditive monoidal category with a shift by `ℤ`, whose tensor product commutes with
the shifts in both variables (`Functor.CommShift₂Int`). Then the right action
`TauCeti.scalarRightRingHom` of a scalar `r : End (𝟙_ C)` commutes with the shifts.

The action on `X⟦a⟧` is conjugate to the shift of the action on `X`, and a central element commutes
with every automorphism, so the unitors need no compatibility with the shifts.

## Main results

* `CategoryTheory.MonoidalCategory.whiskerLeft_shift`: whiskering on `X⟦a⟧` is conjugate to the
  shift of whiskering on `X`.
* `CategoryTheory.End.scalarRightRingHom_app_shift`: the action of a scalar on `X⟦a⟧` is the shift
  of its action on `X`.
* `TauCeti.commShift_scalarRightRingHom`: the right action of a scalar is a natural transformation
  commuting with the shifts.
-/

public section

open CategoryTheory MonoidalCategory

/-- Whiskering on `X⟦a⟧` is conjugate to the shift of whiskering on `X`. -/
theorem CategoryTheory.MonoidalCategory.whiskerLeft_shift {C : Type*} [Category* C]
    [MonoidalCategory C] [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [(curriedTensor C).CommShift₂Int] (X : C) (a : ℤ) {Y Z : C} (f : Y ⟶ Z) :
    X⟦a⟧ ◁ f = ((tensorRight Y).commShiftIso a).hom.app X ≫ (X ◁ f)⟦a⟧' ≫
      ((tensorRight Z).commShiftIso a).inv.app X := by
  simpa only [Functor.flip_obj_obj, curriedTensor_obj_obj, Functor.flip_map_app,
    curriedTensor_obj_map] using NatTrans.app_shift ((curriedTensor C).flip.map f) a X

namespace CategoryTheory.End

open TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(tensoringRight C).Additive]

/-- The right action of a scalar commutes with the shifts when the tensor product does. -/
theorem scalarRightRingHom_app_shift [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [(curriedTensor C).CommShift₂Int] (r : End (𝟙_ C)) (X : C) (a : ℤ) :
    (scalarRightRingHom C r).app (X⟦a⟧) = ((scalarRightRingHom C r).app X)⟦a⟧' := by
  set z := scalarRightRingHom C r
  -- The action on `X⟦a⟧` is conjugate to the shift of the action on `X`, by an automorphism `w`.
  let w : X⟦a⟧ ≅ X⟦a⟧ := (ρ_ (X⟦a⟧)).symm ≪≫ ((tensorRight (𝟙_ C)).commShiftIso a).app X ≪≫
    (shiftFunctor C a).mapIso (ρ_ X)
  have key : z.app (X⟦a⟧) = w.hom ≫ (z.app X)⟦a⟧' ≫ w.inv := by
    simp [z, w, scalarRightRingHom_app, whiskerLeft_shift]
  -- A central element commutes with every automorphism, so the conjugation is trivial.
  rw [← CatCenter.inv_comp_app_comp_hom z w, key]
  simp

end CategoryTheory.End

namespace TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(tensoringRight C).Additive] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [(curriedTensor C).CommShift₂Int]

/-- The right action of a scalar is a central element commuting with the shifts. -/
instance commShift_scalarRightRingHom (r : End (𝟙_ C)) :
    NatTrans.CommShift (scalarRightRingHom C r).asHom ℤ :=
  ⟨fun a ↦ by
    ext X
    simpa using (End.scalarRightRingHom_app_shift r X a).symm⟩

end TauCeti
