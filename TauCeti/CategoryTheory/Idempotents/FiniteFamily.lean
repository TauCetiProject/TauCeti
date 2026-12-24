/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Finite ordered families of idempotents

The ordered composite of an absorbing family of idempotents fixes exactly their common fixed
morphisms, while preserving any common map to a base.
-/

public section

namespace TauCeti

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {P Q : C}
variable {ι : Type*} [LinearOrder ι] {t : P ⟶ Q} {r : ι → (P ⟶ P)}

/-- A finite family of idempotents with the absorption law admits a common fixed endomorphism
over the same base, fixing every morphism fixed by all members of the family. -/
lemma exists_common_retraction_of_idempotents (hr : ∀ j, r j ≫ r j = r j)
    (hcomm : ∀ j l, j < l → r l ≫ r j ≫ r l = r l ≫ r j) (hrt : ∀ j, r j ≫ t = t) (S : Finset ι) :
    ∃ ρ : P ⟶ P, ρ ≫ t = t ∧ (∀ j ∈ S, ρ ≫ r j = ρ) ∧
      ∀ (Z : C) (z : Z ⟶ P), (∀ j ∈ S, z ≫ r j = z) → z ≫ ρ = z := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨𝟙 P, by simp⟩
  | insert a S ha ih =>
    obtain ⟨ρ, hρt, hρ, hρ'⟩ := ih
    refine ⟨ρ ≫ r a, by rw [Category.assoc, hrt, hρt], fun j hj ↦ ?_, fun Z z hz ↦ ?_⟩
    · obtain rfl | hj := Finset.mem_insert.1 hj
      · rw [Category.assoc, hr]
      · rw [← hρ j hj]
        simp only [Category.assoc, hcomm a j (ha j hj)]
    · rw [← Category.assoc, hρ' Z z fun j hj ↦ hz j (by simp [hj]), hz a (by simp)]

end TauCeti
