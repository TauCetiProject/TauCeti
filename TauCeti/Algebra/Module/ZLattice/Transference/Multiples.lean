/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Testing multiples of a short dual vector

When short dual vectors pair nearly integrally with a point, translating the point by a
subgroup element preserves these tests. Along a dual vector pairing to one with a subgroup
element, a suitable translation makes the pairing small relative to the vector's length.
This controls the distance to the perpendicular hyperplane in subgroup transference.
-/

open scoped RealInnerProductSpace

namespace ZLattice

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Submodule ℤ E} {x w : E} {H ε : ℝ}

/-- Subtracting a subgroup element preserves near-integrality of a dual pairing. -/
theorem exists_abs_inner_sub_intCast_le_of_mem {y z : E} (hy : y ∈ dual L) (hz : z ∈ L)
    {m : ℤ} (hm : |⟪y, x⟫ - m| ≤ ε) : ∃ m' : ℤ, |⟪y, x - z⟫ - m'| ≤ ε := by
  obtain ⟨a, ha⟩ := mem_dual.mp hy z hz
  exact ⟨m - a, by simpa [inner_sub_right, ha] using hm⟩

/-- Subtracting a subgroup element preserves all dual tests at the same radius and tolerance. -/
theorem forall_dual_sub_of_mem {z : E} (hz : z ∈ L)
    (htest : ∀ y ∈ dual L, ‖y‖ ≤ H → ∃ m : ℤ, |⟪y, x⟫ - m| ≤ ε) :
    ∀ y ∈ dual L, ‖y‖ ≤ H → ∃ m : ℤ, |⟪y, x - z⟫ - m| ≤ ε := by
  intro y hy hyH
  obtain ⟨m, hm⟩ := htest y hy hyH
  exact exists_abs_inner_sub_intCast_le_of_mem hy hz hm

/-- Once the pairing with a dual vector is small, every tested natural multiple has
small pairing with the same point, without subtracting any integer. -/
theorem abs_inner_nsmul_le_of_forall_dual (hw : w ∈ dual L) (hε : 3 * ε < 1)
    (hx : |⟪w, x⟫| ≤ ε)
    (htest : ∀ y ∈ dual L, ‖y‖ ≤ H → ∃ m : ℤ, |⟪y, x⟫ - m| ≤ ε)
    (n : ℕ) (hn : ‖n • w‖ ≤ H) : |⟪n • w, x⟫| ≤ ε := by
  induction n with
  | zero => simpa using (abs_nonneg _).trans hx
  | succ n ih =>
    obtain ⟨m, hm⟩ := htest _ ((dual L).nsmul_mem hw (n + 1)) hn
    have hprev : ‖n • w‖ ≤ H := by
      simp only [RCLike.norm_nsmul ℝ, nsmul_eq_mul] at hn ⊢
      exact le_trans (by gcongr; omega) hn
    have hsmall : |⟪(n + 1) • w, x⟫| ≤ ε + ε := by
      rw [succ_nsmul, inner_add_left]
      exact (abs_add_le _ _).trans (add_le_add (ih hprev) hx)
    have hm' : |(m : ℝ)| < 1 := by
      have h := abs_sub_le (m : ℝ) ⟪(n + 1) • w, x⟫ 0
      rw [sub_zero, sub_zero, abs_sub_comm (m : ℝ)] at h
      linarith
    have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hm')
    simpa [hm0] using hm

/-- If a short dual vector pairs to one with a subgroup element, some subgroup translation
preserves all dual tests and bounds the normal component by twice the tolerance divided by
the test radius. The unscaled pairing also stays within the tolerance. -/
theorem exists_mem_abs_inner_sub_le_of_forall_dual (hw : w ∈ dual L) (hwH : ‖w‖ ≤ H)
    {u : E} (hu : u ∈ L) (hwu : ⟪w, u⟫ = 1) (hε : 3 * ε < 1)
    (htest : ∀ y ∈ dual L, ‖y‖ ≤ H → ∃ m : ℤ, |⟪y, x⟫ - m| ≤ ε) :
    ∃ z ∈ L, |⟪w, x - z⟫| ≤ ε ∧ H * |⟪w, x - z⟫| ≤ 2 * ε * ‖w‖ ∧
      ∀ y ∈ dual L, ‖y‖ ≤ H → ∃ m : ℤ, |⟪y, x - z⟫ - m| ≤ ε := by
  obtain ⟨k, hk⟩ := htest w hw hwH
  let z := k • u
  have hz : z ∈ L := L.smul_mem k hu
  have hx : |⟪w, x - z⟫| ≤ ε := by
    simpa [z, inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, hwu] using hk
  have hsub := forall_dual_sub_of_mem hz htest
  refine ⟨z, hz, hx, ?_, hsub⟩
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr (by rintro rfl; simp at hwu)
  let n := ⌊H / ‖w‖⌋₊
  have hnH : ‖n • w‖ ≤ H := by
    rw [RCLike.norm_nsmul ℝ, nsmul_eq_mul]
    exact (le_div_iff₀ hwpos).mp (Nat.floor_le (div_nonneg (hwpos.le.trans hwH) hwpos.le))
  have hmul := abs_inner_nsmul_le_of_forall_dual hw hε hx hsub n hnH
  rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left, abs_mul, Nat.abs_cast] at hmul
  have hH : H ≤ (2 * n) * ‖w‖ := by
    have hhalf := Nat.div_two_lt_floor ((one_le_div hwpos).mpr hwH)
    exact (div_le_iff₀ hwpos).mp ((div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mp hhalf.le)
  calc
    _ ≤ 2 * (n * |⟪w, x - z⟫|) * ‖w‖ := by
      rw [← mul_assoc, mul_right_comm (2 * (n : ℝ))]
      exact mul_le_mul_of_nonneg_right hH (abs_nonneg _)
    _ ≤ _ := by gcongr

end

end ZLattice
