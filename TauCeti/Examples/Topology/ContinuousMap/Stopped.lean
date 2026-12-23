/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Stopped
import Mathlib.Tactic.IntervalCases
import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

/-!
# Example: the grid points that determine a stopped interpolation

By `TauCeti.stopAt_interpolate_congr` the interpolation at speed `n` stopped at `a` depends only on
the values at the grid points `k ≤ ⌈n a⌉`. The values at `k ≤ ⌊n a⌋` do not suffice. For `n = 3` and
`a = ½` the Łukasiewicz paths `0, 0, -1, -1` and `0, 0, 0, -1` of the words `[1, 0, 1]` and
`[1, 1, 0]` agree up to `⌊3 / 2⌋ = 1`, while their interpolations take the values `-½` and `0` at
time `½`.
-/

public section

open unitInterval (half)

namespace TauCeti.Examples.StoppedInterpolation

/-- The time `3 / 2` of the unscaled path lies between the grid points `1` and `2`. -/
theorem natCast_three_mul_half_mem_Icc :
    ((3 : ℕ) : ℝ) * half ∈ Set.Icc ((1 : ℕ) : ℝ) ((1 : ℕ) + 1) := by
  norm_num [half]

/-- The two paths agree up to time `1 = ⌊3 / 2⌋`. -/
example : ⌊((3 : ℕ) : ℝ) * half⌋₊ = 1 ∧
    ∀ k ≤ 1, [1, 0, 1].lukasiewiczPath k = [1, 1, 0].lukasiewiczPath k := by
  refine ⟨(Nat.floor_eq_iff (by norm_num [half])).2
    ⟨natCast_three_mul_half_mem_Icc.1, by norm_num [half]⟩, fun k hk ↦ ?_⟩
  interval_cases k <;> simp

/-- The interpolations stopped at `½` differ at time `½`. -/
example :
    stopAt half (interpolate 3 fun k ↦ [1, 0, 1].lukasiewiczPath k) half = -1 / 2 ∧
      stopAt half (interpolate 3 fun k ↦ [1, 1, 0].lukasiewiczPath k) half = 0 := by
  rw [stopAt_apply, stopAt_apply, min_self,
    interpolate_apply_of_mem_Icc _ natCast_three_mul_half_mem_Icc,
    interpolate_apply_of_mem_Icc _ natCast_three_mul_half_mem_Icc]
  norm_num [half]

end TauCeti.Examples.StoppedInterpolation
