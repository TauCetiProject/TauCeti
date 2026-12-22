/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

import TauCeti.Probability.RandomWalk.Endpoints
import TauCeti.Probability.RandomWalk.FirstReturn

/-!
# First returns of the simple random walk

The first three possible excursion lengths are two, four and six. Their probabilities
are the successive differences of the return probabilities `1`, `1/2`, `3/8` and `5/16`.
-/

open MeasureTheory TauCeti.Probability

namespace TauCeti.Examples.RandomWalk

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}
    (h : IsSimpleRandomWalk P ξ) :
    let R := fun ω ↦ Function.hittingAfter (partialSum ξ · ω) {0} 1
    P {ω | R ω = 2} = 1 / 2 ∧ P {ω | R ω = 4} = 1 / 8 ∧ P {ω | R ω = 6} = 1 / 16 := by
  refine ⟨(h.measure_hittingAfter_zero_eq_two_mul 1).trans ?_,
    (h.measure_hittingAfter_zero_eq_two_mul 2).trans ?_,
    (h.measure_hittingAfter_zero_eq_two_mul 3).trans ?_⟩
  all_goals
    simp only [h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div]
    refine ENNReal.sub_eq_of_eq_add (by finiteness) ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose]

end TauCeti.Examples.RandomWalk
