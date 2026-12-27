/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Measure density from an inner ball

For an additive Haar measure on a real normed space of finite dimension `n`, a set that contains a
ball of radius `c r` has measure at least `cⁿ` times that of any ball of radius `r`. This turns a
corkscrew condition, which provides a ball of radius `c r` inside `B(x, r) ∩ Ω`, into a lower bound
for the density of `Ω` in `B(x, r)`.

## Main statements

* `MeasureTheory.Measure.ofReal_pow_mul_addHaar_ball_le`: the bound
  `cⁿ μ(B(x, r)) ≤ μ(S)` for a set `S` that contains a ball of radius `c r`.
-/

public section

open Metric Module

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A set `S` that contains a ball of radius `c r` when `r > 0` has measure at least `cⁿ` times that
of any ball of radius `r`, for an additive Haar measure on a real normed space of dimension `n`. -/
theorem ofReal_pow_mul_addHaar_ball_le {S : Set E} {c r : ℝ} {x : E} (hc : 0 < c)
    (h : 0 < r → ∃ y, ball y (c * r) ⊆ S) :
    ENNReal.ofReal (c ^ finrank ℝ E) * μ (ball x r) ≤ μ S := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  obtain ⟨y, hy⟩ := h hr
  rw [addHaar_ball_center μ x, ← addHaar_ball_mul_of_pos μ y hc]
  exact measure_mono hy

end MeasureTheory.Measure
