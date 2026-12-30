/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Tensoring a distinguished triangle with an object

Let `C` be a pretriangulated category with a monoidal structure, and let `X` be an object such that
`X ⊗ -` is triangulated. Tensoring a distinguished triangle with `X` gives a distinguished triangle,
so `X ◁ f` is an isomorphism for its first morphism `f` exactly when `X` tensored with its third
object is zero, and similarly for the second morphism and the first object. In a braided category
the same holds for tensoring with `X` on the right.

We also show that a fully faithful monoidal triangle functor `F : D ⥤ C` reflects this structure on
the tensor product: if `F.obj X ⊗ -` is triangulated for each `X` in `D`, then so is `X ⊗ -`.

## Main results

* `CategoryTheory.Pretriangulated.Triangle.isIso_whiskerLeft_mor₁_iff` and
  `CategoryTheory.Pretriangulated.Triangle.isIso_whiskerLeft_mor₂_iff`: tensoring the morphisms of
  a distinguished triangle with an object on the left.
* `CategoryTheory.Pretriangulated.Triangle.isIso_whiskerRight_mor₁_iff` and
  `CategoryTheory.Pretriangulated.Triangle.isIso_whiskerRight_mor₂_iff`: the same on the right, in
  a braided category.
* `CategoryTheory.Functor.exists_commShift_isTriangulated_tensorLeft`: a full tensor subcategory of
  a tensor triangulated category is tensor triangulated.
-/

public section

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace CategoryTheory.Pretriangulated.Triangle

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  (T : Triangle C) (hT : T ∈ distTriang C) (X : C) [(tensorLeft X).CommShift ℤ]
  [(tensorLeft X).IsTriangulated]
include hT

/-- Tensoring the first morphism of a distinguished triangle on the left with `X` gives an
isomorphism if and only if `X` tensored with the third object is zero. -/
theorem isIso_whiskerLeft_mor₁_iff : IsIso (X ◁ T.mor₁) ↔ IsZero (X ⊗ T.obj₃) :=
  (isZero₃_iff_isIso₁ _ ((tensorLeft X).map_distinguished T hT)).symm

/-- Tensoring the second morphism of a distinguished triangle on the left with `X` gives an
isomorphism if and only if `X` tensored with the first object is zero. -/
theorem isIso_whiskerLeft_mor₂_iff : IsIso (X ◁ T.mor₂) ↔ IsZero (X ⊗ T.obj₁) :=
  (isZero₁_iff_isIso₂ _ ((tensorLeft X).map_distinguished T hT)).symm

variable [BraidedCategory C]

/-- In a braided category, tensoring the first morphism of a distinguished triangle on the right
with `X` gives an isomorphism if and only if the third object tensored with `X` is zero. -/
theorem isIso_whiskerRight_mor₁_iff : IsIso (T.mor₁ ▷ X) ↔ IsZero (T.obj₃ ⊗ X) := by
  rw [← isIso_comp_right_iff _ (β_ X T.obj₂).inv, BraidedCategory.braiding_inv_naturality_left,
    isIso_comp_left_iff, isIso_whiskerLeft_mor₁_iff T hT]
  exact ⟨fun h ↦ h.of_iso (β_ _ _), fun h ↦ h.of_iso (β_ _ _)⟩

/-- In a braided category, tensoring the second morphism of a distinguished triangle on the right
with `X` gives an isomorphism if and only if the first object tensored with `X` is zero. -/
theorem isIso_whiskerRight_mor₂_iff : IsIso (T.mor₂ ▷ X) ↔ IsZero (T.obj₁ ⊗ X) := by
  rw [← isIso_comp_right_iff _ (β_ X T.obj₃).inv, BraidedCategory.braiding_inv_naturality_left,
    isIso_comp_left_iff, isIso_whiskerLeft_mor₂_iff T hT]
  exact ⟨fun h ↦ h.of_iso (β_ _ _), fun h ↦ h.of_iso (β_ _ _)⟩

end CategoryTheory.Pretriangulated.Triangle

/-- Let `F : D ⥤ C` be a fully faithful monoidal triangle functor. If tensoring on the left with the
values of `F` is triangulated, then the functors `X ⊗ -` on `D` commute with the shifts such that
they are triangulated too. -/
theorem CategoryTheory.Functor.exists_commShift_isTriangulated_tensorLeft {C D : Type*}
    [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D] [Preadditive C]
    [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] [MonoidalCategory C] [MonoidalCategory D] (F : D ⥤ C)
    [F.Full] [F.Faithful] [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ X : D, (tensorLeft (F.obj X)).CommShift ℤ] [∀ X : D, (tensorLeft (F.obj X)).IsTriangulated] :
    ∃ _ : ∀ X : D, (tensorLeft X).CommShift ℤ, ∀ X : D, (tensorLeft X).IsTriangulated := by
  let e (X : D) := (Functor.Monoidal.commTensorLeft F X).symm
  let (X : D) := Functor.CommShift.ofComp (e X) ℤ
  refine ⟨inferInstance, fun X ↦ ?_⟩
  have := Functor.CommShift.ofComp_compatibility (e X) ℤ
  exact (Functor.isTriangulated_iff_comp_right (e X)).2 inferInstance
