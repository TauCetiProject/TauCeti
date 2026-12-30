/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.RandomWalk.Ballot
import TauCeti.Probability.RandomWalk.Endpoints

/-!
# Examples: the ballot theorem

A walk of length `5` that ends at `k` stays positive at times `1, …, 5` with conditional
probability `k / 5`. Of the ten paths that end at `1`, two stay positive (`+ + − + −` and
`+ + + − −`); of the five paths that end at `3`, three do (those whose down-step comes third,
fourth or fifth).

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, 2019, Theorem 4.9.2.
-/

open Finset MeasureTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.RandomWalk.Ballot

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- The walk is positive at times `1, …, 5` and ends at `1` with probability `1 / 16`, a fifth of
the probability `5 / 16` that it ends at `1`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | (∀ j ∈ Icc 1 5, 0 < partialSum ξ j ω) ∧ partialSum ξ 5 ω = 1} = 1 / 16 ∧
      P {ω | partialSum ξ 5 ω = 1} = 5 / 16 := by
  have h1 : P {ω | partialSum ξ 5 ω = 1} = 5 / 16 := by
    rw [h.measure_partialSum_eq, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.choose, Int.even_iff]
  refine ⟨?_, h1⟩
  have := h.indep.isProbabilityMeasure
  have hb := congrArg ENNReal.toReal (h.natCast_mul_measure_forall_pos_and_partialSum_eq 5 1)
  rw [Nat.cast_one, h1] at hb
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div] at hb ⊢
  linarith

/-- The walk is positive at times `1, …, 5` and ends at `3` with probability `3 / 32`, three fifths
of the probability `5 / 32` that it ends at `3`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | (∀ j ∈ Icc 1 5, 0 < partialSum ξ j ω) ∧ partialSum ξ 5 ω = 3} = 3 / 32 ∧
      P {ω | partialSum ξ 5 ω = 3} = 5 / 32 := by
  have h3 : P {ω | partialSum ξ 5 ω = 3} = 5 / 32 := by
    rw [h.measure_partialSum_eq, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.choose, Int.even_iff]
  refine ⟨?_, h3⟩
  have := h.indep.isProbabilityMeasure
  have hb := congrArg ENNReal.toReal (h.natCast_mul_measure_forall_pos_and_partialSum_eq 5 3)
  push_cast at hb
  rw [h3] at hb
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div] at hb ⊢
  linarith

end TauCeti.Examples.RandomWalk.Ballot
