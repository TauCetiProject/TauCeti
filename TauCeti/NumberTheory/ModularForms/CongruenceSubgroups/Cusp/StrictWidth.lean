/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
import TauCeti.Data.Nat.GCD
import TauCeti.RingTheory.Coprime.Lemmas

/-!
# Strict cusp widths of Γ₁(N)

At the cusp represented by a matrix with first column (a,c), the least positive translation
in the conjugated group is of length N / gcd(c,N). This is the width for Laurent expansions
with integral exponents, even at an irregular cusp where the projective width is smaller.
See Diamond and Shurman, *A First Course in Modular Forms*, §§2.4, 3.2.
-/

public section

open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

/-- A translation at the cusp of `γ` belongs to Γ₁(N) exactly when its exponent is a multiple
of the strict width N / gcd(c,N), where c is the lower left entry of `γ`. -/
theorem conj_T_pow_mem_Gamma1_iff (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) (m : ℕ) :
    γ * ModularGroup.T ^ m * γ⁻¹ ∈ Gamma1 N ↔ N / Int.gcd (γ 1 0) N ∣ m := by
  rw [← zpow_natCast, conj_T_zpow_mem_Gamma1_iff, mul_right_comm, sq, ← mul_assoc]
  have h : (N : ℤ) ∣ (m : ℤ) * γ 1 0 ↔ N / Int.gcd (γ 1 0) N ∣ m := by
    rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast, Int.gcd_eq_natAbs_gcd_natAbs,
      Int.natAbs_natCast, Nat.gcd_comm, mul_comm, Nat.dvd_mul_left_iff_div_gcd_dvd (NeZero.ne N)]
  rw [← h]
  exact ⟨fun ⟨ha, hc⟩ ↦ (γ.isCoprime_col 0).dvd_of_dvd_mul_right_of_dvd_mul_right ha hc,
    fun hd ↦ ⟨hd.mul_right _, hd.mul_right _⟩⟩

namespace ModularForm

/-- The strict width of the translation orbit of the coset of `γ⁻¹`, representing `γ ∞`. -/
theorem cuspTranslationOrbitWidth_Gamma1 (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    cuspTranslationOrbitWidth
      (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹) :
        𝒮ℒ ⧸ ((Gamma1 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
          CuspTranslationOrbit ((Gamma1 N).map (mapGL ℝ))) =
      N / Int.gcd (γ 1 0) N := by
  refine Nat.dvd_right_iff_eq.mp fun m ↦ ?_
  rw [cuspTranslationOrbitWidth_mk_dvd_iff, inv_inv, conj_T_pow_mem_Gamma1_iff]

end ModularForm

end TauCeti
