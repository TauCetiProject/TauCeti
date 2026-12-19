/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic
/-! Explicit cubic divisor-sum estimates for the weight-four Eisenstein coefficients. -/
public noncomputable section
namespace TauCeti
open Finset

/-- Cubic reciprocal terms beyond one have a finite telescoping majorant. -/
theorem sum_Icc_inv_cube_le (n : ℕ) :
    ∑ k ∈ Icc 2 n, ((k : ℝ) ^ 3)⁻¹ ≤ (1 / 2 : ℝ) := by
  have hstrong : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Icc 2 n, ((k : ℝ) ^ 3)⁻¹ ≤ (1 / 2 : ℝ) * (1 - (n : ℝ)⁻¹) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hzero : n = 0
      · subst n
        norm_num
      have hn1 : 1 ≤ n := by omega
      have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have _hnext : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
      have hterm : (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤
          (1 / 2 : ℝ) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
        push_cast
        field_simp
        nlinarith [sq_nonneg ((n : ℝ) - 1)]
      have hprev := ih hn1
      calc
        _ ≤ (1 / 2 : ℝ) * (1 - (n : ℝ)⁻¹) +
            (1 / 2 : ℝ) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) :=
          add_le_add hprev hterm
        _ = (1 / 2 : ℝ) * (1 - ((n + 1 : ℕ) : ℝ)⁻¹) := by ring
  by_cases hn : n = 0
  · subst n
    norm_num
  have hi : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  exact (hstrong n (by omega)).trans (by linarith)

/-- The complementary-divisor expression factors out the cube of the original integer. -/
theorem sigma_three_eq_mul_sum_inv_cube (n : ℕ) :
    (ArithmeticFunction.sigma 3 n : ℝ) =
      (n : ℝ) ^ 3 * ∑ d ∈ n.divisors, ((d : ℝ) ^ 3)⁻¹ := by
  rw [ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_pow, Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0,
    div_pow, div_eq_mul_inv]

/-- The divisor-restricted cubic reciprocal sum has an explicit constant at most three halves. -/
theorem sum_divisors_inv_cube_le {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, ((d : ℝ) ^ 3)⁻¹ ≤ (3 / 2 : ℝ) := by
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩
  rw [← Finset.sum_erase_add _ _ h1]
  have hsub : n.divisors.erase 1 ⊆ Icc 2 n := by
    intro d hd
    obtain ⟨hd1, hdn⟩ := Finset.mem_erase.mp hd
    exact Finset.mem_Icc.mpr ⟨by have := Nat.pos_of_mem_divisors hdn; omega,
      Nat.divisor_le hdn⟩
  have hsum : ∑ d ∈ n.divisors.erase 1, ((d : ℝ) ^ 3)⁻¹ ≤ (1 / 2 : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans
      (sum_Icc_inv_cube_le n)
  norm_num only [Nat.cast_one, one_pow, inv_one]
  linarith

/-- Cubic divisor sums have an explicit all-index growth bound, including zero. -/
theorem sigma_three_le_three_halves_cube (n : ℕ) :
    (ArithmeticFunction.sigma 3 n : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ 3 := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [sigma_three_eq_mul_sum_inv_cube]
  exact (mul_le_mul_of_nonneg_left (sum_divisors_inv_cube_le hn) (by positivity)).trans_eq
    (mul_comm _ _)

/-- The original integer itself supplies the leading cubic term of its divisor sum. -/
theorem cube_le_sigma_three {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) ^ 3 ≤ (ArithmeticFunction.sigma 3 n : ℝ) := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩
  have hn : n ^ 3 ≤ ArithmeticFunction.sigma 3 n := by
    rw [ArithmeticFunction.sigma_apply]
    exact Finset.single_le_sum (f := fun d : ℕ ↦ d ^ 3) (fun _ _ ↦ Nat.zero_le _) hmem
  exact_mod_cast hn

end TauCeti
