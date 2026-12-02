/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# Cost of completing a near-full-rank family

Even though the auxiliary vectors may have large squared-norm bounds, only a fraction
`4 / b²` of the dimension must be supplied by them. At the separated cutoffs of admissible
data, this pays for both their squared lengths and their height of denominators.

This is the completion budget of `New.Data.mul_completion_cost_le` in
[lsernau/grh-lean, `New/Determinant/Twist/LongForms.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

namespace TauCeti.OneSidedBound.AdmissibleData

/-- Completing `n` independent vectors in dimension `d`, with log squared-norm budget
`2 * x₁² * b²` and denominator-height budget `b` per added vector, costs at most `d * b`
provided the family already covers a fraction `1 - 4 / b²` of the dimension. -/
theorem mul_completion_cost_le {P : Parameters} {vacuumBound : NNReal} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) {n d : ℕ}
    (hrank : (1 - 4 / (D.b : ℝ) ^ 2) * d ≤ (n : ℝ)) :
    ((d : ℝ) - n) * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) ≤ (d : ℝ) * D.b := by
  have hL : 2 ≤ Real.log (D.b : ℝ) := (by norm_num : (2 : ℝ) ≤ 64).trans D.sixty_four_le_log_b
  have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
  have hb₁ : (1 : ℝ) ≤ D.b := Nat.one_le_cast.mpr D.b_pos
  have hx : (2 : ℝ) ≤ x := calc
    _ ≤ Real.log (D.b : ℝ) := hL
    _ ≤ Real.log (D.b : ℝ) ^ 100 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ Real.log (D.b : ℝ))
        (by decide : 1 ≤ 100)
    _ ≤ x := D.log_b_pow_le
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) _).trans D.pow_x_le_x₁
  have hx₁ : (2 : ℝ) ≤ D.x₁ := hx.trans (Nat.cast_le.mpr hxx₁)
  have hlarge : 12 * (D.x₁ : ℝ) ^ 2 ≤ D.b := calc
    _ ≤ (D.x₁ : ℝ) ^ 2 * (D.x₁ : ℝ) ^ 4 := by
      rw [mul_comm 12]
      gcongr
      exact (by norm_num : (12 : ℝ) ≤ 2 ^ 4).trans (by gcongr)
    _ = (D.x₁ : ℝ) ^ 6 := by ring
    _ ≤ (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ) := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ D.b := by exact_mod_cast D.pow_x₁_le_b
  have hmissing : (d : ℝ) - n ≤ 4 / (D.b : ℝ) ^ 2 * d := by linarith only [hrank]
  have hcost : (D.b : ℝ) ≤ (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 := by
    have hb' : (D.b : ℝ) ≤ (D.b : ℝ) ^ 2 := by
      nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hb₁)]
    calc
      _ ≤ (D.b : ℝ) ^ 2 := hb'
      _ = 1 * (D.b : ℝ) ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith)) (sq_nonneg _)
  calc
    _ ≤ (4 / (D.b : ℝ) ^ 2 * d) * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) :=
      mul_le_mul_of_nonneg_right hmissing (by positivity)
    _ ≤ (4 / (D.b : ℝ) ^ 2 * d) * (3 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2) := by
      gcongr
      linarith only [hcost]
    _ = (d : ℝ) * (12 * (D.x₁ : ℝ) ^ 2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg d)

end TauCeti.OneSidedBound.AdmissibleData
