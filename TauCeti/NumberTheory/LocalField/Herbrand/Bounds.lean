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
inequality follows from the general local-ring Herbrand estimate. A related summation
identity counts the lower ramification contributions through the inverse Herbrand depth.

## References

* J.-P. Serre, *Local Fields*, GTM 67, Chapter IV, §3.
-/

public section

open ValuativeRel

namespace TauCeti.LocalFieldsRamification

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L] [IsGalois K L]

/-- The inverse Herbrand value of a finite Galois local-field extension at integral upper depth
is at most that depth times the index of the upper ramification group. -/
theorem psiNat_le_mul_index_upperRamificationGroup (n : ℕ) :
    psiNat K L n ≤ n * (upperRamificationGroup K L
      ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).index := by
  rw [psiNat_eq_isLocalRingPsiNat, upperRamificationGroup_eq_isLocalRing_upperRamificationGroup]
  exact TauCeti.IsLocalRing.psiNat_le_mul_index_upperRamificationGroup (L ≃ₐ[K] L) 𝒪[L] n

variable {K L}

/-- The lower ramification contributions through the integral inverse Herbrand depth,
together with the number of summands, equal the ramification index times the successor
of the upper depth. -/
theorem sum_range_card_lowerRamificationGroup_sub_one_add_psiNat_add_one_eq (n : ℕ) :
    (∑ i ∈ Finset.range (psiNat K L n + 1),
      (Nat.card (lowerRamificationGroup K L i) - 1)) + (psiNat K L n + 1) =
        ramificationIndex K L * (n + 1) := by
  set m := psiNat K L n
  set g : ℕ → ℕ := fun i ↦ Nat.card (lowerRamificationGroup K L i)
  have hg : ∀ i, 1 ≤ g i := fun i ↦ Nat.card_pos
  -- `#G_0 + #G_1 + ⋯ + #G_m = (n + 1) e(L/K)`.
  have hsum : ∑ i ∈ Finset.range (m + 1), g i = ramificationIndex K L * (n + 1) := by
    have h : ∑ i ∈ Finset.range m, g (i + 1) = n * g 0 := by
      have h₀ := (psiNat_eq_iff K L).1 (rfl : psiNat K L n = m)
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        at h₀
      simp only [g, Nat.cast_zero, ← h₀]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm i 1]
    rw [Finset.sum_range_succ', h, ← natCard_lowerRamificationGroup_zero K L]
    simp only [g, Nat.cast_zero]
    ring
  have hsub : ∑ i ∈ Finset.range (m + 1), (g i - 1) + (m + 1) =
      ∑ i ∈ Finset.range (m + 1), g i := by
    calc ∑ i ∈ Finset.range (m + 1), (g i - 1) + (m + 1)
        = ∑ i ∈ Finset.range (m + 1), (g i - 1 + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      _ = ∑ i ∈ Finset.range (m + 1), g i :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hg i)
  exact hsub.trans hsum


end TauCeti.LocalFieldsRamification
