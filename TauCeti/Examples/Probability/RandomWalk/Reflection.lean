/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Reflection

/-!
# Examples: the killed simple random walk

The walk killed at `-1` goes from `1` back to `1` in two steps with probability `1 / 2`, through `2`
or through `0`. From `0` back to `0` the probability is `1 / 4`, through `1` only. Moved up by one,
this is the walk killed at `0`, which goes from `1` back to `1` through `2` only.
-/

public section

open MeasureTheory TauCeti.Probability

namespace TauCeti.Examples.RandomWalk.Reflection

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- Killed at `-1`, the walk goes from `1` back to `1` in two steps with probability `1 / 2`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P.real {ω | (∀ j ≤ 2, 0 ≤ (1 : ℤ) + partialSum ξ j ω) ∧ (1 : ℤ) + partialSum ξ 2 ω = 1} =
      1 / 2 := by
  have hk := h.measureReal_forall_nonneg_and_add_partialSum_eq 2 1 1
  simp only [Nat.cast_one] at hk
  rw [hk, measureReal_def, measureReal_def, h.measure_partialSum_eq, h.measure_partialSum_eq]
  norm_num [Nat.choose]

/-- Killed at `-1`, the walk goes from `0` back to `0` in two steps with probability `1 / 4`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P.real {ω | (∀ j ≤ 2, 0 ≤ (0 : ℤ) + partialSum ξ j ω) ∧ (0 : ℤ) + partialSum ξ 2 ω = 0} =
      1 / 4 := by
  have hk := h.measureReal_forall_nonneg_and_add_partialSum_eq 2 0 0
  simp only [Nat.cast_zero] at hk
  rw [hk, measureReal_def, measureReal_def, h.measure_partialSum_eq, h.measure_partialSum_eq]
  norm_num [Nat.choose, show Even (4 : ℤ) by decide]

end TauCeti.Examples.RandomWalk.Reflection
