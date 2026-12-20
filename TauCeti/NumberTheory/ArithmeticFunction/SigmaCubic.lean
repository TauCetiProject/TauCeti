/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic
/-! Explicit cubic divisor-sum estimates for the weight-four Eisenstein coefficients. -/
public noncomputable section
namespace TauCeti
open Finset

/-- Cubic reciprocal divisor sums reuse the canonical inverse-square finite tail bound. -/
theorem sum_divisors_inv_cube_le (n : ℕ) :
    ∑ d ∈ n.divisors, ((d : ℝ) ^ 3)⁻¹ ≤ (3 / 2 : ℝ) := by
  by_cases hn : n = 0
  · subst n
    norm_num
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩
  have hsub : n.divisors.erase 1 ⊆ Ioc 1 n := by
    intro d hd
    obtain ⟨hd1, hdn⟩ := Finset.mem_erase.mp hd
    exact Finset.mem_Ioc.mpr ⟨by have := Nat.pos_of_mem_divisors hdn; omega,
      Nat.divisor_le hdn⟩
  have hsquare : ∑ d ∈ n.divisors.erase 1, ((d : ℝ) ^ 2)⁻¹ ≤ 1 := by
    calc
      _ ≤ ∑ d ∈ Ioc 1 n, ((d : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ (1 : ℝ)⁻¹ - (n : ℝ)⁻¹ :=
        by simpa only [Nat.cast_one] using
          (sum_Ioc_inv_sq_le_sub (α := ℝ) one_ne_zero (Nat.one_le_iff_ne_zero.mpr hn))
      _ ≤ 1 := by simp
  have hcube : ∑ d ∈ n.divisors.erase 1, ((d : ℝ) ^ 3)⁻¹ ≤
      (1 / 2 : ℝ) * ∑ d ∈ n.divisors.erase 1, ((d : ℝ) ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hd2 : 2 ≤ d := by have := (Finset.mem_Ioc.mp (hsub hd)).1; omega
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    calc
      _ ≤ (2 * (d : ℝ) ^ 2)⁻¹ := by
        apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
        nlinarith [sq_nonneg (d : ℝ)]
      _ = (1 / 2 : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by simp [mul_inv_rev, mul_comm]
  rw [← Finset.sum_erase_add _ _ h1]
  norm_num only [Nat.cast_one, one_pow, inv_one]
  linarith

/-- Cubic divisor sums have an explicit all-index growth bound, including zero. -/
theorem sigma_three_le_three_halves_cube (n : ℕ) :
    (ArithmeticFunction.sigma 3 n : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ 3 := by
  rw [sigma_eq_pow_mul_sum_divisors_inv]
  exact (mul_le_mul_of_nonneg_left (sum_divisors_inv_cube_le n) (by positivity)).trans_eq
    (mul_comm _ _)

/-- The original integer itself supplies the leading cubic term of its divisor sum. -/
theorem cube_le_sigma_three (n : ℕ) :
    (n : ℝ) ^ 3 ≤ (ArithmeticFunction.sigma 3 n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩
  have hn : n ^ 3 ≤ ArithmeticFunction.sigma 3 n := by
    rw [ArithmeticFunction.sigma_apply]
    exact Finset.single_le_sum (f := fun d : ℕ ↦ d ^ 3) (fun _ _ ↦ Nat.zero_le _) hmem
  exact_mod_cast hn

end TauCeti
