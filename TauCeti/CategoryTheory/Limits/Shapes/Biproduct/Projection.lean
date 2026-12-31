/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Invertible biproduct projections

A summand accounts for the whole biproduct precisely when every other summand is zero.
This criterion applies to a specified bilimit bicone, including decompositions given by
explicit maps in a category without chosen biproducts.
-/

public section

namespace CategoryTheory.Limits.Bicone.IsBilimit

variable {C J : Type*} [Category* C] [HasZeroMorphisms C] {f : J → C} {b : Bicone f}

/-- A projection is invertible exactly when all the other summands vanish. -/
theorem isIso_π_iff (hb : b.IsBilimit) (i : J) :
    IsIso (b.π i) ↔ ∀ j, j ≠ i → IsZero (f j) := by
  constructor
  · intro h j hji
    have hj : b.ι j = 0 := by
      rw [← cancel_mono (b.π i), bicone_ι_π_ne b hji, zero_comp]
    rw [IsZero.iff_id_eq_zero, ← bicone_ι_π_self b j, hj, zero_comp]
  · intro h
    refine ⟨b.ι i, hb.isLimit.hom_ext ?_, bicone_ι_π_self b i⟩
    rintro ⟨j⟩
    by_cases hj : j = i
    · subst j
      simp
    · exact (h j hj).eq_of_tgt _ _

/-- An inclusion is invertible exactly when all the other summands vanish. -/
theorem isIso_ι_iff (hb : b.IsBilimit) (i : J) :
    IsIso (b.ι i) ↔ ∀ j, j ≠ i → IsZero (f j) := by
  rw [← hb.isIso_π_iff i]
  exact ⟨fun _ ↦ isIso_of_hom_comp_eq_id _ (bicone_ι_π_self b i),
    fun _ ↦ isIso_of_comp_hom_eq_id _ (bicone_ι_π_self b i)⟩

end CategoryTheory.Limits.Bicone.IsBilimit
