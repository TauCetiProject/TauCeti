/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Reflection

/-!
# Examples: the reflection principle and killed simple random walk

Numerical checks of the reflection principle, the law of the maximum, and the killed simple random
walk on the integers:

* Up to time four, the walk reaches level `1` and ends at `0` with probability `1 / 4`, the same
  as ending at `2`; its maximum up to time four is at least `1` with probability `5 / 8`, twice
  the probability `5 / 16` of ending at or above `1` (or strictly above `1`).
* The walk killed at `-1` goes from `1` back to `1` in two steps with probability `1 / 2`, through
  `2` or through `0`. From `0` back to `0` the probability is `1 / 4`, through `1` only. Moved up
  by one, this is the walk killed at `0`, which goes from `1` back to `1` through `2` only.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9, Theorem 4.9.1.
-/

public section

open MeasureTheory TauCeti.Probability

namespace TauCeti.Examples.RandomWalk.Reflection

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- The walk ends at `2` at time four with probability `1 / 4`. -/
theorem measure_partialSum_four_eq_two (h : IsSimpleRandomWalk P ξ) :
    P {ω | partialSum ξ 4 ω = 2} = 1 / 4 := by
  have hraw := h.measure_partialSum_eq_sub_two_mul 4 1
  rw [show ((4 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) = 2 by norm_num] at hraw
  refine hraw.trans ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div, Nat.choose]

/-- Up to time four, reaching level `1` and ending at `0` has probability `1 / 4`, equal to the
probability of ending at the reflected point `2`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | (∃ k ≤ 4, (1 : ℤ) ≤ partialSum ξ k ω) ∧ partialSum ξ 4 ω = 0} = 1 / 4 ∧
      P {ω | partialSum ξ 4 ω = 2} = 1 / 4 := by
  have h2 := measure_partialSum_four_eq_two h
  refine ⟨?_, h2⟩
  have hrefl := h.measure_exists_le_partialSum_and_partialSum_eq 4 1 (b := 0) (by omega)
  rw [Nat.cast_one, mul_one, sub_zero] at hrefl
  exact hrefl.trans h2

/-- Up to time four, the maximum of the walk is at least `1` with probability `5 / 8`, the sum of
the probabilities `5 / 16` of ending at or above `1` and strictly above `1`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | ∃ k ≤ 4, (1 : ℤ) ≤ partialSum ξ k ω} = 5 / 8 ∧
      P {ω | (1 : ℤ) ≤ partialSum ξ 4 ω} = 5 / 16 ∧
      P {ω | (1 : ℤ) < partialSum ξ 4 ω} = 5 / 16 := by
  have h2 := measure_partialSum_four_eq_two h
  have h4 : P {ω | partialSum ξ 4 ω = 4} = 1 / 16 := by
    have hraw := h.measure_partialSum_eq_sub_two_mul 4 0
    rw [show ((4 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) = 4 by norm_num] at hraw
    refine hraw.trans ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.choose]
  have hunion : P ({ω | partialSum ξ 4 ω = 2} ∪ {ω | partialSum ξ 4 ω = 4}) = 5 / 16 := by
    have hnull : NullMeasurableSet {ω | partialSum ξ 4 ω = 2} P :=
      (h.aemeasurable_partialSum 4).nullMeasurable (measurableSet_singleton 2)
    have hdisj : Disjoint {ω | partialSum ξ 4 ω = 2} {ω | partialSum ξ 4 ω = 4} :=
      Set.disjoint_left.2 fun ω hω2 hω4 ↦ by
        simp only [Set.mem_ofPred_eq] at hω2 hω4
        omega
    rw [measure_union₀' hnull hdisj.aedisjoint, h2, h4,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]
  obtain ⟨hge, hgt⟩ : P {ω | (1 : ℤ) ≤ partialSum ξ 4 ω} = 5 / 16 ∧
      P {ω | (1 : ℤ) < partialSum ξ 4 ω} = 5 / 16 := by
    refine ⟨?_, ?_⟩
    all_goals
      rw [← hunion]
      refine measure_congr ?_
      filter_upwards [h.ae_exists_partialSum_eq_sub_two_mul 4] with ω ⟨j, hj, hS⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      omega
  refine ⟨?_, hge, hgt⟩
  have hmax := h.measure_exists_le_partialSum 4 1
  rw [Nat.cast_one] at hmax
  rw [hmax, hge, hgt, ENNReal.div_add_div_same,
    ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div]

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
