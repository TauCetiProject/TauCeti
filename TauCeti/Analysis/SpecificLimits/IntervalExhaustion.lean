/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exhausting an open half-line by compact intervals

The compact intervals `[c - (k + 1), c - 1 / (k + 1)]`, for natural numbers `k`, exhaust the
half-line `(-∞, c)`: a real `t` is in all but finitely many of them if `t < c`, and in none
otherwise.
-/

public section

open Filter Set

namespace TauCeti

/-- For all large `k`, a real `t` belongs to `[c - (k + 1), c - 1 / (k + 1)]` exactly when
`t < c`. -/
theorem eventually_mem_Icc_sub_iff_mem_Iio (c t : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      (t ∈ Icc (c - ((k : ℝ) + 1)) (c - 1 / ((k : ℝ) + 1)) ↔ t ∈ Iio c) := by
  by_cases ht : t < c
  · have h₁ : ∀ᶠ k : ℕ in atTop, c - t ≤ (k : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (c - t)
    have h₂ : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < c - t :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (sub_pos.2 ht)
    filter_upwards [h₁, h₂] with k hk₁ hk₂
    exact iff_of_true ⟨by linarith, by linarith⟩ ht
  · refine Eventually.of_forall fun k ↦ iff_of_false (fun h ↦ ht ?_) ht
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have h' : t ≤ c - 1 / ((k : ℝ) + 1) := h.2
    linarith

end TauCeti
