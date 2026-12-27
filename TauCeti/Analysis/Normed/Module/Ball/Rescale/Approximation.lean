/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module

/-!
# Rescaling an approximation into a closed ball

Let `x` be a vector of norm at most `r` in a real seminormed space and `z` a `δ`-approximation of
`x`, `δ > 0`. Then `z` may have norm up to `r + δ`, but rescaling it by `r / (r + δ)` brings it into
the closed ball of radius `r` about `0` while keeping it within `2 δ` of `x`
(`TauCeti.norm_smul_sub_le_and_norm_smul_le`). Applied pointwise, this turns a uniform
approximation of a function bounded by `r` into one with the same bound.
-/

public section

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rescaling a `δ`-approximation `z` of a vector `x` of norm at most `r` by `r / (r + δ)` gives a
`2δ`-approximation of `x` of norm at most `r`. -/
theorem norm_smul_sub_le_and_norm_smul_le {x z : E} {r δ : ℝ} (hδ : 0 < δ) (hx : ‖x‖ ≤ r)
    (hz : ‖z - x‖ ≤ δ) :
    ‖(r / (r + δ)) • z - x‖ ≤ δ + δ ∧ ‖(r / (r + δ)) • z‖ ≤ r := by
  have hr₀ : 0 ≤ r := (norm_nonneg _).trans hx
  set c := r / (r + δ) with hc
  have hrδ : 0 < r + δ := by positivity
  have hc₀ : 0 ≤ c := by positivity
  have hc₁ : c ≤ 1 := (div_le_one hrδ).2 (by linarith)
  constructor
  · have h1 : c • z - x = c • (z - x) - (1 - c) • x := by module
    have h2 : (1 - c) * r ≤ δ := by
      have : 1 - c = δ / (r + δ) := by
        rw [hc]
        field_simp
        ring
      rw [this, div_mul_eq_mul_div, div_le_iff₀ hrδ]
      nlinarith
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₀, Real.norm_of_nonneg (by linarith)]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hc₁).trans hz)
      ((mul_le_mul_of_nonneg_left hx (by linarith)).trans h2)
  · have h1 : ‖z‖ ≤ r + δ := by
      have := norm_le_norm_add_norm_sub' z x
      linarith
    rw [norm_smul, Real.norm_of_nonneg hc₀]
    exact (mul_le_mul_of_nonneg_left h1 hc₀).trans_eq (div_mul_cancel₀ _ hrδ.ne')

end TauCeti
