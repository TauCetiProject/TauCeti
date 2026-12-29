/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Geometric comparison for sublinear exponents

A geometric sequence with a smaller base stays below a constant multiple of the
larger one even after a geometric correction with a sublinear exponent.
-/

public section

open Filter

namespace TauCeti

/-- If `0 < a < b`, `0 < r`, `0 < c` and `L * d j ≤ j` eventually for each `L : ℕ`,
then some `ε > 0` satisfies `ε * a ^ j ≤ c * b ^ j * r ^ d j` for every `j`. -/
theorem exists_pos_mul_pow_le_mul_pow_of_sublinear {a b r c : ℝ} (ha : 0 < a) (hab : a < b)
    (hr : 0 < r) (hc : 0 < c) {d : ℕ → ℕ} (hd : ∀ L : ℕ, ∀ᶠ j in atTop, L * d j ≤ j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, ε * a ^ j ≤ c * b ^ j * r ^ d j := by
  have hb := ha.trans hab
  have hut : a / b < 1 := (div_lt_one hb).mpr hab
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hr hut
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hd L)
  let u (j : ℕ) := c * b ^ j * r ^ d j / a ^ j
  obtain ⟨k, -, hk⟩ := (Finset.range (N + 1)).exists_min_image u (by simp)
  have hpos : 0 < u k := by unfold u; positivity
  refine ⟨min c (u k), lt_min hc hpos, fun j ↦ ?_⟩
  rcases le_or_gt N j with hj | hj
  · have hpow : (a / b) ^ j ≤ r ^ d j := calc
      _ ≤ (a / b) ^ (L * d j) := pow_le_pow_of_le_one (by positivity) hut.le (hN j hj)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hL.le _
    rw [div_pow, div_le_iff₀ (by positivity), mul_comm] at hpow
    rw [mul_assoc c]
    exact mul_le_mul (min_le_left _ _) hpow (by positivity) hc.le
  · rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (hk j (Finset.mem_range.mpr (by omega)))

end TauCeti
