/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Shift.CommShift
public import Mathlib.CategoryTheory.Shift.CommShiftTwo

/-!
# Signed interchange of shifts

For a bifunctor commuting with shifts separately, `Functor.commShiftIso₁` packages
the first-variable comparison as a natural isomorphism in the second variable.
For additive integral shifts on a preadditive target, we use the signed shift of
`TauCeti.shiftFunctorCommShift`. Then compatibility of this transformation with shifts
is exactly the interchange law of `Functor.CommShift₂Int`. This lets us check that law
after localization using the one-variable API for `NatTrans.CommShift`.
-/

public section

noncomputable section

namespace CategoryTheory.Functor

open TauCeti

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- An additive functor's shift comparison respects the signed shifts on both sides. -/
lemma commShift_commShiftIso_hom [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ a : ℤ, (shiftFunctor C a).Additive] [∀ a : ℤ, (shiftFunctor D a).Additive]
    (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] (m : ℤ) :
    letI := shiftFunctorCommShift C m
    letI := shiftFunctorCommShift D m
    NatTrans.CommShift (F.commShiftIso m).hom ℤ := by
  let := shiftFunctorCommShift C m
  let := shiftFunctorCommShift D m
  constructor
  intro n
  ext X
  simp [commShiftIso_comp_hom_app, shiftFunctorCommShift_commShiftIso_hom_app,
    map_shiftFunctorComm_hom_app, ← Functor.map_comp]

section

variable {M : Type*} [AddMonoid M] [HasShift C M] [HasShift E M]
  (F : C ⥤ D ⥤ E) [∀ Y, (F.flip.obj Y).CommShift M]
  [∀ {Y Z} (f : Y ⟶ Z), NatTrans.CommShift (F.flip.map f) M]

/-- Shifting the first input shifts the output, naturally in the second input. -/
def commShiftIso₁ (X : C) (m : M) : F.obj (X⟦m⟧) ≅ F.obj X ⋙ shiftFunctor E m :=
  NatIso.ofComponents (fun Y ↦ ((F.flip.obj Y).commShiftIso m).app X)
    (fun f ↦ (NatTrans.shift_app_comm (F.flip.map f) m X).symm)

@[simp]
lemma commShiftIso₁_hom_app (X : C) (m : M) (Y : D) :
    (F.commShiftIso₁ X m).hom.app Y = ((F.flip.obj Y).commShiftIso m).hom.app X := (rfl)

@[simp]
lemma commShiftIso₁_inv_app (X : C) (m : M) (Y : D) :
    (F.commShiftIso₁ X m).inv.app Y = ((F.flip.obj Y).commShiftIso m).inv.app X := (rfl)

/-- Naturality of the first-variable comparison in the shifted input. -/
@[reassoc]
lemma commShiftIso₁_hom_naturality {X X' : C} (f : X ⟶ X') (m : M) :
    F.map (f⟦m⟧') ≫ (F.commShiftIso₁ X' m).hom =
      (F.commShiftIso₁ X m).hom ≫ whiskerRight (F.map f) (shiftFunctor E m) := by
  ext Y
  simpa using ((F.flip.obj Y).commShiftIso m).hom.naturality f

end

variable (F : C ⥤ D ⥤ E) [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] [Preadditive E]
  [∀ a : ℤ, (shiftFunctor E a).Additive] [∀ Y, (F.flip.obj Y).CommShift ℤ]
  [∀ {Y Z} (f : Y ⟶ Z), NatTrans.CommShift (F.flip.map f) ℤ]
  [∀ X, (F.obj X).CommShift ℤ]

/-- Compatibility of the first-variable comparison with signed shifts is the
two-variable interchange law with sign `(-1)^(m*n)`. -/
lemma commShift_commShiftIso₁_hom_iff (X : C) (m : ℤ) :
    letI := shiftFunctorCommShift E m
    NatTrans.CommShift (F.commShiftIso₁ X m).hom ℤ ↔ ∀ (Y : D) (n : ℤ),
      ((F.obj (X⟦m⟧)).commShiftIso n).hom.app Y ≫
        (((F.flip.obj Y).commShiftIso m).hom.app X)⟦n⟧' =
      ((F.flip.obj (Y⟦n⟧)).commShiftIso m).hom.app X ≫
        (((F.obj X).commShiftIso n).hom.app Y)⟦m⟧' ≫
          (shiftComm ((F.obj X).obj Y) m n).inv ≫ (CommShift₂Setup.int.ε m n).val.app _ := by
  let := shiftFunctorCommShift E m
  constructor
  · intro h Y n
    simpa [commShiftIso_comp_hom_app, shiftFunctorCommShift_commShiftIso_hom_app,
      ← shiftFunctorComm_symm E m n, shiftComm, mul_comm n m] using
      NatTrans.shift_app_comm (F.commShiftIso₁ X m).hom n Y
  · intro h
    constructor
    intro n
    ext Y
    simpa [commShiftIso_comp_hom_app, shiftFunctorCommShift_commShiftIso_hom_app,
      ← shiftFunctorComm_symm E m n, shiftComm, mul_comm n m] using h Y n

end CategoryTheory.Functor
