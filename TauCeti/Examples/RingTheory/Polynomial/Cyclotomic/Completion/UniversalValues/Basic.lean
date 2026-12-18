/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.UniversalValues.Basic

/-!
# Universal values at the orders one and two

Over `ℚ` the cyclotomic polynomials of distinct orders are coprime. So every pair of residues
modulo `Φ₁` and `Φ₂` is the pair of universal values of an element of `ℚ[q]^{1, 2}`, but the
universal values do not determine the element. Let `e₁` be the singleton projector at order one,
restricting to `1` at order one and to `0` at order two. Then `(q - 1) e₁` is nonzero, with
universal values `0`.

Over `ℤ` the universal values at the orders one and two do not determine the elements of the Habiro
ring `ℤ[q]^{n > 0}` either: the nonzero element `Φ₁ Φ₂ = q ^ 2 - 1` has residues `0` modulo `Φ₁`
and `Φ₂`.
-/

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- Every pair of residues modulo `Φ₁` and `Φ₂` is the pair of universal values of an element of
`ℚ[q]^{1, 2}`. -/
example : Function.Surjective (universalValues ℚ (Set.Subset.refl ({1, 2} : Set ℕ))) :=
  universalValues_surjective _ fun _ _ _ _ ↦ cyclotomic.isCoprime_rat

/-- The universal values do not determine the elements of `ℚ[q]^{1, 2}`. -/
example : ¬Function.Injective (universalValues ℚ (Set.Subset.refl ({1, 2} : Set ℕ))) :=
  universalValues_not_injective _ (n := 1) (by simp) one_pos fun _ _ h ↦
    cyclotomic.isCoprime_rat h.symm

/-- The witness: for the singleton projector `e₁` of `ℚ[q]^{1, 2}`, restricting to `1` at order one
and to `0` at order two, `(q - 1) e₁` is nonzero, and its universal values are `0`. -/
example :
    let e₁ : CycloCompletion ℚ {1, 2} := restrictProjector (T := {1}) (by simp)
      fun _ hm _ hk ↦ cyclotomic.isCoprime_rat (ne_of_mem_of_not_mem hm hk.2)
    fromPoly ℚ {1, 2} (X - 1) * e₁ ≠ 0 ∧
      universalValues ℚ (Set.Subset.refl _) (fromPoly ℚ {1, 2} (X - 1) * e₁) = 0 := by
  intro e₁
  rw [← cyclotomic_one]
  exact ⟨cyclotomic_mul_restrictProjector_ne_zero (by simp) one_pos _,
    universalValues_cyclotomic_mul_restrictProjector_eq_zero _ (by simp) _⟩

/-- Finitely many orders never suffice: over `ℤ`, the universal values at the orders one and two do
not determine the elements of the Habiro ring. -/
example : ¬Function.Injective
    (universalValues ℤ (S := {n | 0 < n}) (T := {1, 2}) (by simp [Set.insert_subset_iff])) :=
  universalValues_not_injective_of_finite _ (Set.toFinite _) (n := 1) Nat.one_pos one_pos

/-- The witness: the element `q ^ 2 - 1 = Φ₁ Φ₂` of the Habiro ring is nonzero, and its universal
values at the orders one and two are `0`. -/
example (h : ({1, 2} : Set ℕ) ⊆ {n | 0 < n}) :
    fromPoly ℤ {n | 0 < n} (X ^ 2 - 1) ≠ 0 ∧
      universalValues ℤ h (fromPoly ℤ {n | 0 < n} (X ^ 2 - 1)) = 0 := by
  refine ⟨fun h0 ↦ X_pow_sub_C_ne_zero two_pos (1 : ℤ)
    (fromPoly_injective (n := 1) Nat.one_pos one_pos (by simpa using h0)),
    funext fun ⟨m, hm⟩ ↦ ?_⟩
  rw [Pi.zero_apply, universalValues_apply, PolyFamilyLimit.proj_fromPoly, AdjoinRoot.mk_eq_zero]
  rcases hm with rfl | rfl
  · exact (⟨X + 1, by rw [cyclotomic_one]; ring⟩ : cyclotomic 1 ℤ ∣ X ^ 2 - 1)
  · exact (⟨X - 1, by rw [cyclotomic_two]; ring⟩ : cyclotomic 2 ℤ ∣ X ^ 2 - 1)

end TauCeti.Examples
