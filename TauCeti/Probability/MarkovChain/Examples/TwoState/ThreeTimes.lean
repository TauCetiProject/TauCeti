/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.TwoState
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.MeasureTheory.Measure.Real

/-!
# The first three states of a two-state chain

Let `x₀, x₁, x₂` be the first three states of the chain on `{false, true}` that moves from `false`
to `true` with probability `a` and back with probability `b`, started from a finite measure `ν`.
This file computes the mass of every event about the three states as a sum over the eight paths, and
from it the masses of visits to `true` at one and at two of the three times.

## Main statements

* `MeasureTheory.Measure.markovChainLaw_twoStateChain_map_three_real_apply`: the mass of an event
  about the three states.
* `MeasureTheory.Measure.markovChainLaw_twoStateChain_map_three_real_zero`, and the same with `one`
  and `two`: the mass of a visit to `true` at one time.
* `MeasureTheory.Measure.markovChainLaw_twoStateChain_map_three_real_zero_and_one`, and the same
  with `one_and_two` and `zero_and_two`: the mass of visits to `true` at two times.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Theorem 1.1.1 and Example 1.1.4.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable (ν : Measure Bool) [IsFiniteMeasure ν] (a b : unitInterval)

/-- The mass of an event about the first three states is the sum, over the paths in the event, of
the products of the initial mass and the transition probabilities. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_twoStateChain_map_three_real_apply
    (s : Set (Fin 3 → Bool)) :
    ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).real s =
      ∑ x, ∑ y, ∑ z, s.indicator 1 ![x, y, z] *
        (ν.real {x} * ((twoStateChain a b x).real {y} * (twoStateChain a b y).real {z})) := by
  have hpath (x : Fin 3 → Bool) :
      ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).real {x} =
        ν.real {x 0} * ((twoStateChain a b (x 0)).real {x 1} *
          (twoStateChain a b (x 1)).real {x 2}) := by
    rw [measureReal_def, markovChainLaw_map_prefix_apply_singleton]
    simp [Fin.prod_univ_two, measureReal_def]
  rw [Measure.measureReal_eq_sum_indicator_one_mul, Fintype.sum_finThreeArrow]
  simp only [hpath, Matrix.cons_val]

/-- The mass of a visit to `true` at time `0`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_twoStateChain_map_three_real_zero :
    ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).real
        {x | x 0 = true} =
      ν.real {true} := by
  rw [Measure.markovChainLaw_twoStateChain_map_three_real_apply]
  simp [Set.indicator_apply]
  ring

/-- The mass of a visit to `true` at time `1`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_twoStateChain_map_three_real_one :
    ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).real
        {x | x 1 = true} =
      a * ν.real {false} + (1 - b) * ν.real {true} := by
  rw [Measure.markovChainLaw_twoStateChain_map_three_real_apply]
  simp [Set.indicator_apply]
  ring

/-- The mass of a visit to `true` at time `2`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_twoStateChain_map_three_real_two :
    ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).real
        {x | x 2 = true} =
      a * ((1 - a) * ν.real {false} + b * ν.real {true}) +
        (1 - b) * (a * ν.real {false} + (1 - b) * ν.real {true}) := by
  rw [Measure.markovChainLaw_twoStateChain_map_three_real_apply]
  simp [Set.indicator_apply]
  ring

/-- The mass of visits to `true` at times `0` and `1`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_twoStateChain_map_three_real_zero_and_one :
    ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).real
        {x | x 0 = true ∧ x 1 = true} =
      ν.real {true} * (1 - b) := by
  rw [Measure.markovChainLaw_twoStateChain_map_three_real_apply]
  simp [Set.indicator_apply]
  ring

/-- The mass of visits to `true` at times `1` and `2`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_twoStateChain_map_three_real_one_and_two :
    ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).real
        {x | x 1 = true ∧ x 2 = true} =
      (a * ν.real {false} + (1 - b) * ν.real {true}) * (1 - b) := by
  rw [Measure.markovChainLaw_twoStateChain_map_three_real_apply]
  simp [Set.indicator_apply]
  ring

/-- The mass of visits to `true` at times `0` and `2`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_twoStateChain_map_three_real_zero_and_two :
    ((markovChainLaw ν (twoStateChain a b)).map fun ω (i : Fin 3) ↦ ω i).real
        {x | x 0 = true ∧ x 2 = true} =
      ν.real {true} * (b * a + (1 - b) ^ 2) := by
  rw [Measure.markovChainLaw_twoStateChain_map_three_real_apply]
  simp [Set.indicator_apply]
  ring

end TauCeti.Probability
