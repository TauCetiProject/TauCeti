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

## Main results

* `CategoryTheory.Pretriangulated.Triangle.isIso_whiskerLeft_mor₁_iff` and
  `CategoryTheory.Pretriangulated.Triangle.isIso_whiskerLeft_mor₂_iff`: tensoring the morphisms of
  a distinguished triangle with an object on the left.
* `CategoryTheory.Pretriangulated.Triangle.isIso_whiskerRight_mor₁_iff` and
  `CategoryTheory.Pretriangulated.Triangle.isIso_whiskerRight_mor₂_iff`: the same on the right, in
  a braided category.
-/

public section

namespace CategoryTheory.Pretriangulated.Triangle

open Limits MonoidalCategory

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
