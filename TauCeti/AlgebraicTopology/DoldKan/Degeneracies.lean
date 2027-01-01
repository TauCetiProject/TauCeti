/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-!
# Morphisms which vanish on degeneracies

Let `X` be a simplicial object in a preadditive category. Mathlib's
`AlgebraicTopology.DoldKan.DegeneraciesVanish` says that a morphism out of `X _⦋n⦌` vanishes on the
degeneracies, and Mathlib characterizes this by the idempotent `QInfty`. This file adds the
criterion in terms of the complementary idempotent `PInfty`, and the behaviour under morphisms of
simplicial objects.

## Main results

* `AlgebraicTopology.DoldKan.DegeneraciesVanish.app_comp`: vanishing on degeneracies is preserved by
  precomposition with a morphism of simplicial objects.
* `AlgebraicTopology.DoldKan.degeneraciesVanish_iff_PInfty_f_comp`: a morphism vanishes on
  degeneracies exactly when `PInfty` fixes it.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace AlgebraicTopology.DoldKan

variable {C : Type*} [Category* C] [Preadditive C] {X Y : SimplicialObject C} {n : ℕ} {T : C}

/-- Precomposition with a component of a morphism of simplicial objects preserves the vanishing on
degeneracies. -/
lemma DegeneraciesVanish.app_comp {f : Y _⦋n⦌ ⟶ T} (hf : DegeneraciesVanish f) (g : X ⟶ Y) :
    DegeneraciesVanish (X := X) (g.app (.op ⦋n⦌) ≫ f) := by
  cases n with
  | zero => simp
  | succ n =>
    exact (degeneraciesVanish_succ_iff _).2 fun i ↦ by
      rw [SimplicialObject.σ_naturality_assoc, hf.σ_comp, Limits.comp_zero]

/-- A morphism vanishes on degeneracies exactly when it is fixed by precomposition with the
idempotent `PInfty`. -/
lemma degeneraciesVanish_iff_PInfty_f_comp (f : X _⦋n⦌ ⟶ T) :
    DegeneraciesVanish f ↔ PInfty.f n ≫ f = f := by
  have h := PInfty_f_add_QInfty_f (X := X) n =≫ f
  rw [Preadditive.add_comp, Category.id_comp] at h
  rw [degeneraciesVanish_iff_QInfty_f_comp]
  exact ⟨fun hf ↦ by rwa [hf, add_zero] at h, fun hf ↦ add_eq_left.1 (h.trans hf.symm)⟩

end AlgebraicTopology.DoldKan
