/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

import TauCeti.Probability.RandomWalk.Endpoints
import TauCeti.Probability.RandomWalk.FirstReturn

/-!
# Examples: fluctuations of the simple random walk

Numerical checks of the fluctuation identities for a simple random walk `S n = partialSum ξ n` on
the integers:

* The return probabilities after two, four and six steps are `1 / 2`, `3 / 8` and `5 / 16`.
* The walk avoids zero at times `1, ..., 4` with probability `3 / 8`.
* The first three possible excursion lengths are two, four and six. Their probabilities are the
  successive differences of the return probabilities `1`, `1 / 2`, `3 / 8` and `5 / 16`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9, (4.9.1)–(4.9.2) and Lemma 4.9.3.
-/

open Finset MeasureTheory TauCeti.Probability

namespace TauCeti.Examples.RandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- The return probabilities after two, four and six steps are `1 / 2`, `3 / 8` and `5 / 16`; the
walk avoids zero at times `1, ..., 4` with probability `3 / 8`; and the first return times `2`, `4`
and `6` have probabilities `1 / 2`, `1 / 8` and `1 / 16`. -/
example (h : IsSimpleRandomWalk P ξ) :
    let R := fun ω ↦ Function.hittingAfter (partialSum ξ · ω) {0} 1
    (P {ω | partialSum ξ 2 ω = 0} = 1 / 2 ∧
      P {ω | partialSum ξ 4 ω = 0} = 3 / 8 ∧
      P {ω | partialSum ξ 6 ω = 0} = 5 / 16) ∧
    P {ω | ∀ j ∈ Icc 1 4, partialSum ξ j ω ≠ 0} = 3 / 8 ∧
    (P {ω | R ω = 2} = 1 / 2 ∧ P {ω | R ω = 4} = 1 / 8 ∧ P {ω | R ω = 6} = 1 / 16) := by
  have ⟨h2, h4, h6⟩ :
      P {ω | partialSum ξ 2 ω = 0} = 1 / 2 ∧
        P {ω | partialSum ξ 4 ω = 0} = 3 / 8 ∧
        P {ω | partialSum ξ 6 ω = 0} = 5 / 16 := by
    refine ⟨(h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div 1).trans ?_,
      (h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div 2).trans ?_,
      (h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div 3).trans ?_⟩
    all_goals
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      norm_num [ENNReal.toReal_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose]
  have h0 : P {ω | partialSum ξ 0 ω = 0} = 1 := by
    simpa using h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div 0
  refine ⟨⟨h2, h4, h6⟩, (h.measure_forall_ne_zero_eq 2).trans h4,
    (h.measure_hittingAfter_zero_eq_two_mul 1).trans ?_,
    (h.measure_hittingAfter_zero_eq_two_mul 2).trans ?_,
    (h.measure_hittingAfter_zero_eq_two_mul 3).trans ?_⟩
  all_goals
    simp only [Nat.reduceSub, Nat.reduceMul, mul_zero, mul_one, h0, h2, h4, h6]
    refine ENNReal.sub_eq_of_eq_add (by finiteness) ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]

end TauCeti.Examples.RandomWalk
