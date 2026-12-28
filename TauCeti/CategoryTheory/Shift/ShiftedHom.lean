/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Composition of shifted morphisms

This file complements Mathlib's `CategoryTheory.ShiftedHom`: a morphism that follows a composition
of shifted morphisms can be absorbed in the second factor
(`CategoryTheory.ShiftedHom.comp_comp_shift_map`).
-/

public section

namespace CategoryTheory.ShiftedHom

variable {C : Type*} [Category* C] {M : Type*} [AddMonoid M] [HasShift C M] {X Y Z Z' : C}

/-- A morphism that follows a composition of shifted morphisms can be absorbed in the second
factor. -/
lemma comp_comp_shift_map {a b c : M} (f : ShiftedHom X Y a) (g : ShiftedHom Y Z b) (φ : Z ⟶ Z')
    (h : b + a = c) :
    f.comp g h ≫ φ⟦c⟧' = f.comp (g ≫ φ⟦b⟧' : ShiftedHom Y Z' b) h := by
  rw [← ShiftedHom.comp_mk₀ _ (0 : M) rfl, ← ShiftedHom.comp_mk₀ _ (0 : M) rfl,
    ShiftedHom.comp_assoc _ _ _ h (zero_add b) (by rw [zero_add, h])]

end CategoryTheory.ShiftedHom
