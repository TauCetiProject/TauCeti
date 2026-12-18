/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.LocalField.Herbrand.Basic

/-!
# Inverse Herbrand bounds at integral upper depths

The inverse Herbrand value at an integer upper depth is bounded by the depth times the
index of the corresponding upper ramification group in the whole Galois group. The
inequality follows from the sum of the cardinalities of the lower ramification groups.

## References

* J.-P. Serre, *Local Fields*, GTM 67, Chapter IV, §3.
-/

public section

open ValuativeRel TauCeti.LocalFieldsRamification

namespace TauCeti

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L] [IsGalois K L]

/-- At an integral upper depth, the inverse Herbrand value is bounded by the depth
times the index of the upper ramification group in the whole Galois group. -/
theorem psiNat_le_mul_index_upperRamificationGroup (n : ℕ) :
    psiNat K L n ≤ n * (upperRamificationGroup K L
      ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).index := by
  let m := psiNat K L n
  let U := upperRamificationGroup K L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩
  have hsub (i : ℕ) (hi : i ∈ Finset.Icc 1 m) :
      U ≤ lowerRamificationGroup K L i := by
    dsimp only [U]
    rw [upperRamificationGroup_natCast]
    exact lowerRamificationGroup_antitone K L (by exact_mod_cast (Finset.mem_Icc.mp hi).2)
  have hc (i : ℕ) (hi : i ∈ Finset.Icc 1 m) :
      Nat.card U ≤ Nat.card (lowerRamificationGroup K L i) :=
    Nat.card_le_card_of_injective (Subgroup.inclusion (hsub i hi)) (Subgroup.inclusion_injective _)
  have hsum : (∑ i ∈ Finset.Icc 1 m, Nat.card (lowerRamificationGroup K L i)) =
      n * Nat.card (lowerRamificationGroup K L 0) := (psiNat_eq_iff K L).1 rfl
  have h₁ : m * Nat.card U ≤ n * Nat.card (lowerRamificationGroup K L 0) := by
    calc
      _ = ∑ _i ∈ Finset.Icc 1 m, Nat.card U := by simp [Nat.card_Icc]
      _ ≤ _ := hsum ▸ (Finset.sum_le_sum fun i hi ↦ hc i hi)
  have h₂ : Nat.card (lowerRamificationGroup K L 0) ≤ Nat.card (L ≃ₐ[K] L) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have h₃ : m * Nat.card U ≤ (n * U.index) * Nat.card U := by
    calc
      _ ≤ n * Nat.card (L ≃ₐ[K] L) := h₁.trans (Nat.mul_le_mul_left n h₂)
      _ = _ := by rw [← U.index_mul_card, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right h₃ Nat.card_pos

end TauCeti
