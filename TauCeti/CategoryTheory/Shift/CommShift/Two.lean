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

If a bifunctor to a preadditive category satisfies the signed interchange law, so does its
composite with an additive functor commuting with shifts
(`Functor.commShift₂IntCompWhiskeringRight`).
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

section Postcomposition

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [HasShift C₁ ℤ] [HasShift C₂ ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  (G : C₁ ⥤ C₂ ⥤ D) [G.CommShift₂Int] (L : D ⥤ E) [L.CommShift ℤ] [L.Additive]

/-- The composite of a bifunctor commuting with shifts in both variables, with the signed
interchange law, and an additive functor commuting with shifts is again such a bifunctor. -/
instance commShift₂IntCompWhiskeringRight :
    (G ⋙ (whiskeringRight C₂ D E).obj L).CommShift₂Int where
  commShiftObj X₁ := CommShift.comp (G.obj X₁) L
  commShift_map f := inferInstanceAs (NatTrans.CommShift (whiskerRight (G.map f) L) ℤ)
  commShiftFlipObj X₂ := CommShift.comp (G.flip.obj X₂) L
  commShift_flip_map f := inferInstanceAs (NatTrans.CommShift (whiskerRight (G.flip.map f) L) ℤ)
  comm X₁ X₂ m n := by
    have h := congr_arg L.map (G.commShift₂_comm .int X₁ X₂ m n)
    have h₁ := (L.commShiftIso n).hom.naturality (((G.flip.obj X₂).commShiftIso m).hom.app X₁)
    have h₂ := (L.commShiftIso m).hom.naturality (((G.obj X₁).commShiftIso n).hom.app X₂)
    have h₃ := L.map_shiftFunctorComm_hom_app ((G.obj X₁).obj X₂) n m
    dsimp [commShiftIso] at h h₁ h₂ h₃ ⊢
    simp only [L.map_comp, ← shiftFunctorComm_symm _ n m, Iso.symm_inv, h₃,
      Category.assoc] at h ⊢
    simp only [Functor.map_comp, Category.assoc, Category.id_comp, Functor.map_id]
    rw [← reassoc_of% h₁, reassoc_of% h, ← reassoc_of% h₂]
    simp

lemma commShiftIso_comp_whiskeringRight_obj_hom_app (X₁ : C₁) (X₂ : C₂) (n : ℤ) :
    (((G ⋙ (whiskeringRight C₂ D E).obj L).obj X₁).commShiftIso n).hom.app X₂ =
      L.map (((G.obj X₁).commShiftIso n).hom.app X₂) ≫
        (L.commShiftIso n).hom.app ((G.obj X₁).obj X₂) :=
  commShiftIso_comp_hom_app (G.obj X₁) L n X₂

lemma commShiftIso_comp_whiskeringRight_flip_obj_hom_app (X₁ : C₁) (X₂ : C₂) (n : ℤ) :
    (((G ⋙ (whiskeringRight C₂ D E).obj L).flip.obj X₂).commShiftIso n).hom.app X₁ =
      L.map (((G.flip.obj X₂).commShiftIso n).hom.app X₁) ≫
        (L.commShiftIso n).hom.app ((G.obj X₁).obj X₂) :=
  commShiftIso_comp_hom_app (G.flip.obj X₂) L n X₁

end Postcomposition

end CategoryTheory.Functor
