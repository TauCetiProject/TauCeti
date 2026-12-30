/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Reflection

/-!
# Examples: the reflection principle and the killed walk

Of the six paths of length `4` that end at `0`, four touch level `1`: all but `− − + +` and
`− + − +`. Reflecting the steps after the first visit to `1` sends them to the four paths that end
at `2`, so both events have probability `1 / 4`. The hypothesis `b ≤ a` of the reflection
principle is needed: the walk touches `1` and ends at `2` with probability `1 / 4`, while it ends
at the reflected point `0` with probability `3 / 8`. The maximum up to time `4` is at least `1` on
ten of the sixteen paths, with probability `5 / 8 = P(S 4 ≥ 1) + P(S 4 > 1) = 5 / 16 + 5 / 16`.

The walk killed at `-1` goes from `1` back to `1` in two steps with probability `1 / 2`, through `2`
or through `0`. From `0` back to `0` the probability is `1 / 4`, through `1` only. Moved up by one,
this is the walk killed at `0`, which goes from `1` back to `1` through `2` only.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, 2019, Theorem 4.9.1.
-/

public section

open MeasureTheory TauCeti.Probability

namespace TauCeti.Examples.RandomWalk.Reflection

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- The walk touches `1` by time `4` and ends at `0` with probability `1 / 4`, the probability that
it ends at the reflected point `2`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | (∃ k ≤ 4, (1 : ℤ) ≤ partialSum ξ k ω) ∧ partialSum ξ 4 ω = 0} = 1 / 4 ∧
      P {ω | partialSum ξ 4 ω = 2} = 1 / 4 := by
  have h2 : P {ω | partialSum ξ 4 ω = 2} = 1 / 4 := by
    rw [h.measure_partialSum_eq, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.choose, Int.even_iff]
  have hr := h.measure_exists_le_partialSum_and_partialSum_eq 4 1 (b := 0) (by norm_num)
  norm_num at hr
  exact ⟨hr.trans h2, h2⟩

/-- Above the level the reflection principle fails: the walk touches `1` by time `4` and ends at
`2` with probability `1 / 4`, but it ends at the reflected point `0` with probability `3 / 8`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | (∃ k ≤ 4, (1 : ℤ) ≤ partialSum ξ k ω) ∧ partialSum ξ 4 ω = 2} = 1 / 4 ∧
      P {ω | partialSum ξ 4 ω = 0} = 3 / 8 := by
  -- Ending at `2` already reaches `1`.
  have hset : {ω | (∃ k ≤ 4, (1 : ℤ) ≤ partialSum ξ k ω) ∧ partialSum ξ 4 ω = 2} =
      {ω | partialSum ξ 4 ω = 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun hω ↦ ⟨4, le_rfl, by omega⟩
  rw [hset]
  constructor <;>
  · rw [h.measure_partialSum_eq, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.choose, Int.even_iff]

/-- The maximum of the walk up to time `4` is at least `1` with probability `5 / 8`, the sum of
`P(S 4 ≥ 1) = 5 / 16` and `P(S 4 > 1) = 5 / 16`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | ∃ k ≤ 4, (1 : ℤ) ≤ partialSum ξ k ω} = 5 / 8 ∧
      P {ω | (1 : ℤ) ≤ partialSum ξ 4 ω} = 5 / 16 ∧
      P {ω | (1 : ℤ) < partialSum ξ 4 ω} = 5 / 16 := by
  -- A property of the endpoint that holds at `4` and `2` and fails at the other possible
  -- endpoints `0`, `-2`, `-4` has probability `P(S 4 = 4) + P(S 4 = 2) = 1 / 16 + 4 / 16`.
  have hval (p : ℤ → Prop) (hp4 : p 4) (hp2 : p 2) (hp : ∀ x ≤ 0, ¬ p x) :
      P {ω | p (partialSum ξ 4 ω)} = 5 / 16 := by
    have hae : {ω | p (partialSum ξ 4 ω)} =ᵐ[P]
        {ω | partialSum ξ 4 ω = 4} ∪ {ω | partialSum ξ 4 ω = 2} := by
      filter_upwards [h.ae_exists_partialSum_eq_sub_two_mul 4] with ω ⟨j, hj, hω⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hpω
        rcases j with _ | _ | j
        · left; omega
        · right; omega
        · exact absurd hpω (hp _ (by omega))
      · rintro (h4 | h2)
        · rwa [h4]
        · rwa [h2]
    rw [measure_congr hae, measure_union₀ (t := {ω | partialSum ξ 4 ω = 2})
      ((h.aemeasurable_partialSum 4).nullMeasurableSet_preimage (measurableSet_singleton _))
      (Disjoint.aedisjoint (Set.disjoint_left.2 fun ω h4 h2 ↦ by simp_all)),
      h.measure_partialSum_eq, h.measure_partialSum_eq,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.choose, Int.even_iff]
  have h1 := hval (1 ≤ ·) (by norm_num) (by norm_num) fun x hx ↦ by omega
  have h2 := hval (1 < ·) (by norm_num) (by norm_num) fun x hx ↦ by omega
  have hmax := h.measure_exists_le_partialSum 4 1
  rw [Nat.cast_one, h1, h2] at hmax
  refine ⟨hmax.trans ?_, h1, h2⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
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
