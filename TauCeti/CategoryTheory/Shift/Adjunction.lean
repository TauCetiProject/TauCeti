/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Morphisms from shifts and adjunctions

Let `F ⊣ G` be an adjunction between categories with shifts, with `F` commuting with the shifts.

* `CategoryTheory.Adjunction.forall_shift_hom_eq_zero_iff`: every morphism from `X⟦a⟧` to `G.obj Y`
  vanishes if and only if every morphism from `(F.obj X)⟦a⟧` to `Y` does.
* `CategoryTheory.Adjunction.forall_shift_hom_eq_zero_iff_of_isIso_unit_app`: if the unit at `Y` is
  an isomorphism, every morphism from `X⟦a⟧` to `Y` vanishes if and only if every morphism from
  `(F.obj X)⟦a⟧` to `F.obj Y` does.
-/

public section

namespace CategoryTheory.Adjunction

open Limits

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
  [F.CommShift A]

include adj in
/-- For an adjunction `F ⊣ G` with `F` commuting with the shifts, every morphism from `X⟦a⟧` to
`G.obj Y` vanishes if and only if every morphism from `(F.obj X)⟦a⟧` to `Y` does. -/
theorem forall_shift_hom_eq_zero_iff (X : C) (Y : D) (a : A) :
    (∀ φ : X⟦a⟧ ⟶ G.obj Y, φ = 0) ↔ ∀ φ : (F.obj X)⟦a⟧ ⟶ Y, φ = 0 := by
  rw [← subsingleton_iff_forall_eq, ← subsingleton_iff_forall_eq]
  exact ((adj.homEquiv _ _).symm.trans
    ((F.commShiftIso a).app X).homFromEquiv).subsingleton_congr

/-- For an adjunction `F ⊣ G` with `F` commuting with the shifts, and an object `Y` at which the
unit is an isomorphism, every morphism from `X⟦a⟧` to `Y` vanishes if and only if every morphism
from `(F.obj X)⟦a⟧` to `F.obj Y` does. -/
theorem forall_shift_hom_eq_zero_iff_of_isIso_unit_app (X Y : C) [IsIso (adj.unit.app Y)] (a : A) :
    (∀ φ : X⟦a⟧ ⟶ Y, φ = 0) ↔ ∀ φ : (F.obj X)⟦a⟧ ⟶ F.obj Y, φ = 0 := by
  rw [← adj.forall_shift_hom_eq_zero_iff, ← subsingleton_iff_forall_eq,
    ← subsingleton_iff_forall_eq]
  exact (asIso (adj.unit.app Y)).homToEquiv.subsingleton_congr

end CategoryTheory.Adjunction
