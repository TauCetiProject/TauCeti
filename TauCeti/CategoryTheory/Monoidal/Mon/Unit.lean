/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# The unit of a monoid object isomorphic to the tensor unit

If the underlying object of a monoid is isomorphic to the tensor unit, the unit map
of the monoid is an isomorphism. The given isomorphism need not preserve multiplication.
-/

public section

namespace CategoryTheory.Iso

open MonoidalCategory MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C] {M : C} [MonObj M]

/-- If the underlying object of a monoid is isomorphic to the tensor unit, its unit map
is an isomorphism. -/
theorem isIso_monObj_one (e : 𝟙_ C ≅ M) : IsIso η[M] := by
  let r : M ⟶ 𝟙_ C := (ρ_ M).inv ≫ M ◁ e.hom ≫ μ[M] ≫ e.inv
  have hr : η[M] ≫ r = 𝟙 (𝟙_ C) := by
    dsimp only [r]
    rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]
    rw [one_mul_hom_assoc, unitors_equal]
    simp
  refine ⟨⟨r, hr, ?_⟩⟩
  rw [← cancel_epi e.hom, ← cancel_mono e.inv]
  calc
    (e.hom ≫ r ≫ η[M]) ≫ e.inv = (e.hom ≫ r) ≫ (η[M] ≫ e.inv) := by
      simp only [Category.assoc]
    _ = (η[M] ≫ e.inv) ≫ (e.hom ≫ r) := TauCeti.scalar_comm _ _
    _ = (e.hom ≫ 𝟙 M) ≫ e.inv := by simp [hr]

end CategoryTheory.Iso
