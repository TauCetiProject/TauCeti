/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Shift.CommShift.Basic
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import TauCeti.CategoryTheory.NatTrans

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

The interchange law of any bifunctor that commutes with shifts in both variables only has to be
checked up to isomorphism in each variable (`Functor.commShift₂_comm_of_iso`).

If a bifunctor to a preadditive category satisfies the signed interchange law, so does its
composite with an additive functor commuting with shifts
(`Functor.commShift₂IntCompWhiskeringRight`).

If the tensor product of a monoidal category commutes with shifts in its first variable, then
`X⟦a⟧ ◁ f` is conjugate to `(X ◁ f)⟦a⟧'` (`MonoidalCategory.shift_whiskerLeft`). For a morphism `f`
from the unit, `(𝟙_ C)⟦a⟧ ◁ f` agrees with `f⟦a⟧'` up to isomorphisms
(`MonoidalCategory.shift_tensorUnit_whiskerLeft`).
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

section Interchange

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] {M : Type*} [AddCommMonoid M]
  [HasShift C₁ M] [HasShift C₂ M] [HasShift E M] (G : C₁ ⥤ C₂ ⥤ E)

/-- The interchange law for a bifunctor is invariant under isomorphisms in both variables. -/
lemma commShift₂_comm_of_iso (h : CommShift₂Setup E M) [∀ Y₁, (G.obj Y₁).CommShift M]
    [∀ {X Y : C₁} (f : X ⟶ Y), NatTrans.CommShift (G.map f) M]
    [∀ Y₂, (G.flip.obj Y₂).CommShift M]
    [∀ {X Y : C₂} (f : X ⟶ Y), NatTrans.CommShift (G.flip.map f) M]
    {X₁ Y₁ : C₁} {X₂ Y₂ : C₂} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (m n : M)
    (H : ((G.obj (X₁⟦m⟧)).commShiftIso n).hom.app X₂ ≫
        (((G.flip.obj X₂).commShiftIso m).hom.app X₁)⟦n⟧' =
      ((G.flip.obj (X₂⟦n⟧)).commShiftIso m).hom.app X₁ ≫
        (((G.obj X₁).commShiftIso n).hom.app X₂)⟦m⟧' ≫
          (shiftComm ((G.obj X₁).obj X₂) m n).inv ≫ (h.ε m n).val.app _) :
    ((G.obj (Y₁⟦m⟧)).commShiftIso n).hom.app Y₂ ≫
        (((G.flip.obj Y₂).commShiftIso m).hom.app Y₁)⟦n⟧' =
      ((G.flip.obj (Y₂⟦n⟧)).commShiftIso m).hom.app Y₁ ≫
        (((G.obj Y₁).commShiftIso n).hom.app Y₂)⟦m⟧' ≫
          (shiftComm ((G.obj Y₁).obj Y₂) m n).inv ≫ (h.ε m n).val.app _ := by
  -- For a fixed object in one variable, both sides are natural transformations in the other.
  let τ : G.flip.obj (X₂⟦n⟧) ⟶ G.flip.obj X₂ ⋙ shiftFunctor E n :=
    { app X := ((G.obj X).commShiftIso n).hom.app X₂
      naturality _ _ f := (NatTrans.shift_app_comm (G.map f) n X₂).symm }
  let σ : shiftFunctor E n ⋙ shiftFunctor E m ⟶ shiftFunctor E m ⋙ shiftFunctor E n :=
    { app Z := (shiftComm Z m n).inv ≫ (h.ε m n).val.app _
      naturality _ _ f := by
        have h₁ := (shiftFunctorComm E m n).inv.naturality f
        have h₂ := (h.ε m n).val.naturality (f⟦m⟧'⟦n⟧')
        dsimp at h₁ h₂ ⊢
        rw [Category.assoc, ← h₂, reassoc_of% h₁] }
  have H₁ := NatTrans.app_eq_of_iso
    (whiskerLeft (shiftFunctor C₁ m) τ ≫
      whiskerRight ((G.flip.obj X₂).commShiftIso m).hom (shiftFunctor E n))
    (((G.flip.obj (X₂⟦n⟧)).commShiftIso m).hom ≫
      whiskerRight τ (shiftFunctor E m) ≫
        whiskerLeft (G.flip.obj X₂) σ) e₁ (by simpa [σ, τ] using H)
  have H₂ := NatTrans.app_eq_of_iso
    (((G.obj (Y₁⟦m⟧)).commShiftIso n).hom ≫
      whiskerRight (G.commShiftIso₁ Y₁ m).hom (shiftFunctor E n))
    (whiskerLeft (shiftFunctor C₂ n) (G.commShiftIso₁ Y₁ m).hom ≫
      whiskerRight ((G.obj Y₁).commShiftIso n).hom (shiftFunctor E m) ≫
        whiskerLeft (G.obj Y₁) σ) e₂ (by simpa [σ] using H₁)
  simpa [σ] using H₂

end Interchange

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
    have k₁ (X : C₁) := commShiftIso_comp_hom_app (G.obj X) L n X₂
    have k₂ (X : C₂) :
        letI : ((G ⋙ (whiskeringRight C₂ D E).obj L).flip.obj X).CommShift ℤ :=
          CommShift.comp (G.flip.obj X) L
        (((G ⋙ (whiskeringRight C₂ D E).obj L).flip.obj X).commShiftIso m).hom.app X₁ =
          L.map (((G.flip.obj X).commShiftIso m).hom.app X₁) ≫
            (L.commShiftIso m).hom.app ((G.obj X₁).obj X) :=
      commShiftIso_comp_hom_app (G.flip.obj X) L m X₁
    dsimp at h h₁ h₂ h₃ k₁ k₂ ⊢
    simp only [L.map_comp, ← shiftFunctorComm_symm _ n m, Iso.symm_inv, h₃,
      Category.assoc] at h ⊢
    simp only [k₁, k₂, Functor.map_comp, Category.assoc]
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

namespace CategoryTheory.MonoidalCategory

variable {C A : Type*} [Category* C] [MonoidalCategory C] [AddMonoid A] [HasShift C A]
  [∀ Y : C, (tensorRight Y).CommShift A]
  [∀ {Y Z : C} (f : Y ⟶ Z), NatTrans.CommShift ((curriedTensor C).flip.map f) A]

/-- In a monoidal category whose tensor product commutes with the shifts in the first variable,
whiskering on `X⟦a⟧` is conjugate to the shift of whiskering on `X`. -/
lemma shift_whiskerLeft (X : C) (a : A) {Y Z : C} (f : Y ⟶ Z) :
    X⟦a⟧ ◁ f = ((tensorRight Y).commShiftIso a).hom.app X ≫ (X ◁ f)⟦a⟧' ≫
      ((tensorRight Z).commShiftIso a).inv.app X := by
  simpa only [Functor.flip_obj_obj, curriedTensor_obj_obj, Functor.flip_map_app,
    curriedTensor_obj_map] using NatTrans.app_shift ((curriedTensor C).flip.map f) a X

/-- In a monoidal category whose tensor product commutes with the shifts in the first variable, a
morphism `f` from the unit acts on `(𝟙_ C)⟦a⟧` as its shift `f⟦a⟧'`, up to isomorphisms. -/
lemma shift_tensorUnit_whiskerLeft (a : A) {U : C} (f : 𝟙_ C ⟶ U) :
    (𝟙_ C)⟦a⟧ ◁ f = (ρ_ ((𝟙_ C)⟦a⟧)).hom ≫ f⟦a⟧' ≫ (ρ_ (U⟦a⟧)).inv ≫
      ((tensorRight (𝟙_ C)).commShiftIso a).hom.app U ≫ ((ρ_ U).hom ≫ (λ_ U).inv)⟦a⟧' ≫
        ((tensorRight U).commShiftIso a).inv.app (𝟙_ C) := by
  have h₁ := ((tensorRight (𝟙_ C)).commShiftIso a).hom.naturality f
  have h₂ : 𝟙_ C ◁ f = f ▷ 𝟙_ C ≫ (ρ_ U).hom ≫ (λ_ U).inv := by simp [← unitors_equal]
  dsimp at h₁
  rw [shift_whiskerLeft, h₂, Functor.map_comp, Category.assoc, ← reassoc_of% h₁,
    whiskerRight_id_assoc]

end CategoryTheory.MonoidalCategory
