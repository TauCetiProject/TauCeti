/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Poisson.MeanMass

/-!
# The fair law on `{0, 2}` and the Poisson law with mean `1`

Several counts with mean `1` are `0` or `2` with probability `1/2` each: the number of fixed points
of a uniform permutation of two letters, the number of successes of two equal fair indicators, and
the number of isolated vertices of a random graph on two vertices with edge probability `1/2`. Their
law is at distance `2 - 3 e^(-1)` from `Po(1)`.

## Main statements

* `TauCeti.Examples.tvDist_poissonMeasure_one_of_real_singleton_eq_half`: the distance.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples

/-- A probability measure on `ℕ` that gives `0` and `2` the mass `1/2` each is at distance
`2 - 3 e^(-1)` from `Po(1)`. -/
theorem tvDist_poissonMeasure_one_of_real_singleton_eq_half {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h0 : μ.real {0} = 1 / 2) (h2 : μ.real {2} = 1 / 2) :
    tvDist μ (poissonMeasure 1) = 2 - 3 * Real.exp (-1) := by
  have hhi := Real.exp_neg_one_lt_half
  -- the first law has the larger mass exactly at `0` and `2`
  rw [tvDist_eq_two_mul_sum_measureReal_sub_of_forall_singleton_le (by simp) (s := {0, 2}) ?_ ?_]
  · rw [Finset.sum_pair (by norm_num), h0, h2]
    simp only [poissonMeasure_one_real_singleton]
    norm_num [Nat.factorial]
    ring
  · intro k hk
    rw [poissonMeasure_one_real_singleton]
    fin_cases hk <;> norm_num [h0, h2, Nat.factorial] <;> linarith
  · intro k hk
    -- `0` and `2` carry the whole mass
    have hsum := sum_measureReal_singleton (μ := μ) (insert k {0, 2})
    rw [Finset.sum_insert hk, Finset.sum_pair (by norm_num), h0, h2] at hsum
    have hle : μ.real ↑(insert k ({0, 2} : Finset ℕ)) ≤ 1 := measureReal_le_one
    exact (by linarith : μ.real {k} ≤ 0).trans measureReal_nonneg

end TauCeti.Examples
