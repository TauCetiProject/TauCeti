/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Shift.CommShift.Basic
public import Mathlib.CategoryTheory.Shift.CommShiftTwo

/-!
# Signed interchange of shifts

Suppose a bifunctor `F` commutes with shifts in its first variable and the comparisons
are natural in the second. `Functor.commShiftIso₁` assembles these comparisons into
a natural isomorphism of functors of the second variable.

For a fixed `X` and integer `m`, suppose that `F.obj X` and `F.obj (X⟦m⟧)` also commute
with integral shifts and the target is preadditive with additive shifts. With the signed structure
`TauCeti.shiftFunctorCommShift`, compatibility of the isomorphism with shifts is exactly
the interchange equation in Mathlib's `Functor.CommShift₂Int`
(`Functor.commShift_commShiftIso₁_hom_iff`). Thus one can check this equation after
localization using `TauCeti.natTrans_commShift_of_whiskerLeft`.
-/

public section

noncomputable section

namespace CategoryTheory.Functor

open TauCeti

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

section

variable {M : Type*} [AddMonoid M] [HasShift C M] [HasShift E M]
  (F : C ⥤ D ⥤ E) [∀ Y, (F.flip.obj Y).CommShift M]
  [∀ {Y Z} (f : Y ⟶ Z), NatTrans.CommShift (F.flip.map f) M]

/-- If every `F.flip.map f` respects the first-variable shift comparisons, they assemble
into a natural isomorphism in the second input. -/
def commShiftIso₁ (X : C) (m : M) : F.obj (X⟦m⟧) ≅ F.obj X ⋙ shiftFunctor E m :=
  NatIso.ofComponents (fun Y ↦ ((F.flip.obj Y).commShiftIso m).app X)
    (fun f ↦ by
      simpa only [Iso.app_hom, comp_map, flip_map_app] using
        (NatTrans.shift_app_comm (F.flip.map f) m X).symm)

@[simp]
lemma commShiftIso₁_hom_app (X : C) (m : M) (Y : D) :
    (F.commShiftIso₁ X m).hom.app Y = ((F.flip.obj Y).commShiftIso m).hom.app X := by
  simp only [commShiftIso₁, NatIso.ofComponents_hom_app, Iso.app_hom]

@[simp]
lemma commShiftIso₁_inv_app (X : C) (m : M) (Y : D) :
    (F.commShiftIso₁ X m).inv.app Y = ((F.flip.obj Y).commShiftIso m).inv.app X := by
  simp only [commShiftIso₁, NatIso.ofComponents_inv_app, Iso.app_inv]

/-- Naturality of the first-variable comparison in the shifted input. -/
@[reassoc]
lemma commShiftIso₁_hom_naturality {X X' : C} (f : X ⟶ X') (m : M) :
    F.map (f⟦m⟧') ≫ (F.commShiftIso₁ X' m).hom =
      (F.commShiftIso₁ X m).hom ≫ whiskerRight (F.map f) (shiftFunctor E m) := by
  ext Y
  simpa only [NatTrans.comp_app, commShiftIso₁_hom_app, whiskerRight_app, flip_obj_map] using
    (F.flip.obj Y).commShiftIso_hom_naturality f m

end

variable (F : C ⥤ D ⥤ E) [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] [Preadditive E]
  [∀ a : ℤ, (shiftFunctor E a).Additive] [∀ Y, (F.flip.obj Y).CommShift ℤ]
  [∀ {Y Z} (f : Y ⟶ Z), NatTrans.CommShift (F.flip.map f) ℤ]

attribute [local instance] shiftFunctorCommShift in
/-- Compatibility of the first-variable comparison with signed shifts is the
two-variable interchange law with sign `(-1)^(m*n)`. -/
lemma commShift_commShiftIso₁_hom_iff (X : C) (m : ℤ)
    [(F.obj X).CommShift ℤ] [(F.obj (X⟦m⟧)).CommShift ℤ] :
    NatTrans.CommShift (F.commShiftIso₁ X m).hom ℤ ↔ ∀ (Y : D) (n : ℤ),
      ((F.obj (X⟦m⟧)).commShiftIso n).hom.app Y ≫
        (((F.flip.obj Y).commShiftIso m).hom.app X)⟦n⟧' =
      ((F.flip.obj (Y⟦n⟧)).commShiftIso m).hom.app X ≫
        (((F.obj X).commShiftIso n).hom.app Y)⟦m⟧' ≫
          (shiftComm ((F.obj X).obj Y) m n).inv ≫ (CommShift₂Setup.int.ε m n).val.app _ := by
  refine Iff.trans ⟨fun h ↦ h.shift_comm, fun h ↦ ⟨h⟩⟩ ?_
  conv_rhs => rw [forall_comm]
  refine forall_congr' fun n ↦ ?_
  rw [NatTrans.ext_iff, funext_iff]
  refine forall_congr' fun Y ↦ ?_
  simp [commShiftIso_comp_hom_app, shiftFunctorCommShift_commShiftIso_hom_app,
    ← shiftFunctorComm_symm E m n, shiftComm, mul_comm n m]

end CategoryTheory.Functor
