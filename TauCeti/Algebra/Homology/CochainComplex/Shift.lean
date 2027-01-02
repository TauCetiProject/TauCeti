/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Removing shifts from a composite of cochain maps

The chain map obtained by unshifting has the components of the composite, up to reindexing.
-/

public section

open CategoryTheory

namespace CochainComplex

/-- A map `z` from the shift of `A` by `b' + k` followed by the shift of a map `w` to the shift of
`B` by `b'` comes from a chain map `A ⟶ B`. -/
lemma exists_shift_map_eq_comp_and_f {C : Type*} [Category* C] [Preadditive C]
    {b' k b : ℤ} (hb : b' + k = b) {A B F : CochainComplex C ℤ}
    (z : A⟦b⟧ ⟶ F⟦k⟧) (w : F ⟶ B⟦b'⟧) :
    ∃ φ : A ⟶ B, φ⟦b⟧' ≫ (CategoryTheory.shiftFunctorAdd' _ b' k b hb).hom.app B = z ≫ w⟦k⟧' ∧
      ∀ n, z.f n ≫ (F.shiftFunctorObjXIso k n (n + k) rfl).hom ≫ w.f (n + k) =
        φ.f (n + b) ≫ (B.XIsoOfEq (by lia)).hom := by
  let β := CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) b' k b hb
  obtain ⟨φ, hφ⟩ := (CategoryTheory.shiftFunctor (CochainComplex C ℤ) b).map_surjective
    (z ≫ w⟦k⟧' ≫ β.inv.app B)
  refine ⟨φ, by simp [hφ, β], fun n ↦ ?_⟩
  have h : φ.f (n + b) = z.f n ≫ w.f (n + k) ≫ (β.inv.app B).f n := by
    simpa only [HomologicalComplex.comp_f, shiftFunctor_map_f'] using congr(($hφ).f n)
  rw [h]
  simp [β, shiftFunctorAdd'_inv_app_f', shiftFunctorObjXIso]

end CochainComplex
