/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Lower bounds for sums of cosines with a small frequency

For a real `x` with `|x| * L ≤ π / 2`, every term of `∑ k < L, cos (k x)` has an argument in
`[-π / 2, π / 2]`, and Jordan's inequality `1 - (2 / π) |y| ≤ cos y` gives the lower bound `L / 2`
for the sum. With Dirichlet's approximation theorem this gives, for every point `z` of the unit
circle and every `L ≥ 1`, a step `1 ≤ d ≤ 4 L - 1` such that the sum `∑ k < L, z ^ (k d)` has
norm at least `L / 2`.

## Main statements

* `Real.div_two_le_sum_range_cos_mul`: `L / 2 ≤ ∑ k < L, cos (k x)` when `|x| * L ≤ π / 2`.
* `Complex.exists_div_two_le_norm_sum_range_pow_mul`: for `‖z‖ = 1` and `0 < L`, some
  `0 < d < 4 L` has `L / 2 ≤ ‖∑ k < L, z ^ (k d)‖`.
-/

public section

open Finset Real

/-- For `|x| * L ≤ π / 2`, the sum of `cos (k x)` over `k < L` is at least `L / 2`. -/
theorem Real.div_two_le_sum_range_cos_mul {x : ℝ} {L : ℕ} (hx : |x| * L ≤ π / 2) :
    (L : ℝ) / 2 ≤ ∑ k ∈ range L, Real.cos (k * x) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hterm : ∀ k ∈ range L, 1 - (k : ℝ) / L ≤ Real.cos (k * x) := by
    intro k hk
    have hk : (k : ℝ) + 1 ≤ L := by exact_mod_cast mem_range.1 hk
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hkx : |(k : ℝ) * x| ≤ π / 2 := by
      rw [abs_mul, Nat.abs_cast]
      nlinarith [abs_nonneg x, hk0]
    have hcos := Real.one_sub_mul_le_cos (abs_nonneg _) hkx
    rw [Real.cos_abs] at hcos
    have h2 : 2 / π * |(k : ℝ) * x| ≤ k / L := by
      rw [abs_mul, Nat.abs_cast, div_mul_eq_mul_div, div_le_div_iff₀ Real.pi_pos hLpos]
      nlinarith [abs_nonneg x, hk0]
    linarith
  have hsum : (∑ k ∈ range L, (k : ℝ)) / L ≤ L / 2 := by
    have h' : (∑ i ∈ range L, i) * 2 ≤ L * L :=
      (sum_range_id_mul_two L).trans_le (Nat.mul_le_mul_left L (Nat.sub_le L 1))
    have h'' : (∑ i ∈ range L, (i : ℝ)) * 2 ≤ L * L := by
      have := (Nat.cast_le (α := ℝ)).2 h'
      push_cast at this
      exact this
    rw [div_le_iff₀ hLpos]
    linarith
  calc (L : ℝ) / 2 ≤ ∑ k ∈ range L, (1 - (k : ℝ) / L) := by
        rw [sum_sub_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul, mul_one]
        linarith
    _ ≤ _ := sum_le_sum hterm

/-- For a point `z` of the unit circle and `0 < L`, some `0 < d < 4 L` has
`L / 2 ≤ ‖∑ k < L, z ^ (k d)‖`. -/
theorem Complex.exists_div_two_le_norm_sum_range_pow_mul {z : ℂ} (hz : ‖z‖ = 1) {L : ℕ}
    (hL : 0 < L) :
    ∃ d, 0 < d ∧ d < 4 * L ∧ (L : ℝ) / 2 ≤ ‖∑ k ∈ range L, z ^ (k * d)‖ := by
  obtain ⟨t, rfl⟩ := (Complex.norm_eq_one_iff z).1 hz
  have hD : (((4 * L - 1 : ℕ) : ℝ) + 1) = 4 * L := by
    have h : 4 * L - 1 + 1 = 4 * L := by omega
    exact_mod_cast h
  obtain ⟨j, k, hk0, hkD, hjk⟩ :=
    Real.exists_int_int_abs_mul_sub_le (t / (2 * π)) (n := 4 * L - 1) (by omega)
  rw [hD] at hjk
  lift k to ℕ using hk0.le
  push_cast at hjk
  refine ⟨k, by exact_mod_cast hk0, by omega, ?_⟩
  set φ : ℝ := k * t - j * (2 * π) with hφ
  have hφL : |φ| * L ≤ π / 2 := by
    have h1 : φ = 2 * π * ((k : ℝ) * (t / (2 * π)) - j) := by
      rw [hφ]
      field_simp
    have h2 : |φ| = 2 * π * |(k : ℝ) * (t / (2 * π)) - j| := by
      rw [h1, abs_mul, abs_of_pos (by positivity)]
    rw [h2]
    have h3 : |(k : ℝ) * (t / (2 * π)) - j| * L ≤ 1 / 4 := by
      calc |(k : ℝ) * (t / (2 * π)) - j| * L ≤ 1 / (4 * L) * L := by gcongr
        _ = 1 / 4 := by field_simp
    nlinarith [Real.pi_pos]
  refine (Real.div_two_le_sum_range_cos_mul hφL).trans (le_trans (le_of_eq ?_) (re_le_norm _))
  rw [re_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← Complex.exp_natCast_mul, show ((m * k : ℕ) : ℂ) * (t * I) = ((m * k * t : ℝ) : ℂ) * I by
    push_cast; ring, exp_ofReal_mul_I_re, ← Real.cos_add_int_mul_two_pi _ (m * j)]
  congr 1
  rw [hφ]
  push_cast
  ring
