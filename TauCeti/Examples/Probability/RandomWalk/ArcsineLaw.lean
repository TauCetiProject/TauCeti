/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Probability.RandomWalk.ArcsineLaw

/-!
# Values of the arcsine laws

In the limit, the last zero of a simple random walk falls in the first half of the time interval
with probability `1 / 2`, but already in the first quarter with probability `1 / 3`, more than the
`1 / 4` a uniform law would give. The time spent positive has the same limits.
-/

open Filter MeasureTheory TauCeti.Probability
open scoped Topology

namespace TauCeti.Examples.RandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- In the limit, the last zero is in the first half of the time interval with probability `1/2`. -/
example (h : IsSimpleRandomWalk P ξ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (lastZero ξ (2 * n) ω : ℝ) ≤ 2 * n * (1 / 2)}) atTop
      (𝓝 (1 / 2)) := by
  have hsqrt : √(1 / 2 : ℝ) = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hval : 2 / Real.pi * Real.arcsin √(1 / 2) = 1 / 2 := by
    rw [hsqrt, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    field_simp
    norm_num
  have hlim := h.tendsto_measureReal_lastZero_le (1 / 2)
  rwa [hval] at hlim

/-- In the limit, the last zero is in the first quarter of the time interval with probability
`1/3`, and the walk is positive for at most a quarter of the time with the same probability. -/
example (h : IsSimpleRandomWalk P ξ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (lastZero ξ (2 * n) ω : ℝ) ≤ 2 * n * (1 / 4)}) atTop
      (𝓝 (1 / 3)) ∧
    Tendsto (fun n : ℕ ↦ P.real {ω | (timePositive ξ (2 * n) ω : ℝ) ≤ 2 * n * (1 / 4)}) atTop
      (𝓝 (1 / 3)) := by
  have hsqrt : √(1 / 4 : ℝ) = Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  have hval : 2 / Real.pi * Real.arcsin √(1 / 4) = 1 / 3 := by
    rw [hsqrt, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    field_simp
    norm_num
  have hlast := h.tendsto_measureReal_lastZero_le (1 / 4)
  have hpos := h.tendsto_measureReal_timePositive_le (1 / 4)
  rw [hval] at hlast hpos
  exact ⟨hlast, hpos⟩

end TauCeti.Examples.RandomWalk
