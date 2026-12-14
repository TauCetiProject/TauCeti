/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Normalized complex exponents

Restricting the real part of `r` to `[0, 1)` gives a unique solution to `exp(2πi r) = z`
for each nonzero complex number `z`.
-/

public section

open Real

namespace Complex

/-- A nonzero complex number `z` is `exp(2πi r)` for a unique complex `r` with real part
in `[0, 1)`. -/
theorem existsUnique_re_mem_Ico_exp_two_pi_I_mul_eq {z : ℂ} (hz : z ≠ 0) :
    ∃! r : ℂ, r.re ∈ Set.Ico 0 1 ∧ exp (2 * π * I * r) = z := by
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
  set r₀ := log z / (2 * π * I)
  refine ⟨r₀ - ⌊r₀.re⌋, ⟨?_, ?_⟩, fun r ⟨hr, hrz⟩ ↦ ?_⟩
  · simp only [sub_re, intCast_re]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · rw [mul_sub, Complex.exp_sub, mul_div_cancel₀ _ hπ, exp_log hz, mul_comm _ (⌊r₀.re⌋ : ℂ),
      exp_int_mul_two_pi_mul_I, div_one]
  -- The integer shift from `r₀` to `r` is determined by the real part of `r`.
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (hrz.trans (by
    rw [mul_div_cancel₀ _ hπ, exp_log hz] : z = exp (2 * π * I * r₀)))
  have hr' : r = r₀ + n := by
    apply mul_left_cancel₀ hπ
    rw [hn]
    ring
  rw [hr'] at hr ⊢
  simp only [add_re, intCast_re] at hr
  have : ⌊r₀.re⌋ = -n := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hr.1, hr.2]
  rw [this]
  push_cast
  ring

end Complex
