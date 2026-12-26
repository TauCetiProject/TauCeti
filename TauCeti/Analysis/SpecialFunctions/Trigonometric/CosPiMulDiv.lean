/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The numbers `2 - 2 cos (π j / n)`

The numbers `2 - 2 cos (π j / n)`, `j = 0, …, n - 1`, are the eigenvalues of the second difference
matrix on `n` sites with free ends. This file proves that they increase strictly with `j ≤ n`
(`Real.strictMonoOn_two_sub_two_mul_cos`), so that they are distinct.
-/

public section

namespace Real

/-- The numbers `2 - 2 cos (π j / n)` are strictly increasing in `j ≤ n`, since
`cos` is strictly antitone on `[0, π]`. -/
theorem strictMonoOn_two_sub_two_mul_cos (n : ℕ) :
    StrictMonoOn (fun j : ℕ ↦ 2 - 2 * cos (π * j / n)) (Set.Iic n) := by
  intro a ha b hb hab
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hab).trans_le hb
  have hI : ∀ k : ℕ, k ≤ n → π * k / n ∈ Set.Icc 0 π := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn0]
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    exact (mul_le_mul_iff_right₀ pi_pos).2 hk'
  have hangle : π * a / n < π * b / n := by
    rw [div_lt_div_iff_of_pos_right hn0]
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    exact (mul_lt_mul_iff_right₀ pi_pos).2 hab'
  have hcos := Real.strictAntiOn_cos (hI a ha) (hI b hb) hangle
  linarith

end Real
