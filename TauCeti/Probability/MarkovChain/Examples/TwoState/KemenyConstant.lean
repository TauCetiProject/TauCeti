/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Probability.MarkovChain.KemenyConstant.Basic
import TauCeti.Probability.MarkovChain.Examples.TwoState.AsymptoticVariance
import TauCeti.Probability.MarkovChain.Examples.TwoState.SpectralGap

/-!
# Kemeny's constant of the two-state chain

The chain `twoStateChain a b` on `Bool` moves from `false` to `true` with probability `a` and back
with probability `b`. Its eigenvalues are `1` and `1 - a - b`, so unless it is the identity, the
trace of its fundamental matrix `Z = (1 - P + Π)⁻¹ - Π` is `1 / (a + b)`, whatever the probability
measure `π` whose mass vector is the row of `Π`
(`TauCeti.Probability.twoStateChain_trace_fundamentalMatrix`). This includes the reducible chains
with exactly one of `a`, `b` zero. For the identity `a = b = 0` the matrix `1 - P + Π` is singular,
and the trace is `-1`.

## References

* J. J. Hunter, *The role of Kemeny's constant in properties of Markov chains*, Comm. Statist.
  Theory Methods 43 (2014), 1309–1321 (arXiv:1208.4716).
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable (a b : unitInterval)

/-- **Kemeny's constant of the two-state chain.** For the chain that moves from `false` to `true`
with probability `a` and back with probability `b`, not both zero, and any probability measure `π`,
invariant or not, the trace of the fundamental matrix is `1 / (a + b)`. -/
theorem twoStateChain_trace_fundamentalMatrix (hab : (a : ℝ) + b ≠ 0) (π : Measure Bool)
    [IsProbabilityMeasure π] :
    ((twoStateChain a b).fundamentalMatrix π).trace = 1 / (a + b) := by
  have h := Kernel.trace_fundamentalMatrix_eq_sum_roots_of_isUnit (π := π)
    ((isUnit_one_sub_transitionMatrix_twoStateChain_add_stationaryMatrix_iff a b).2 hab)
  rw [twoStateChain_aroots_charpoly_transitionMatrix, Multiset.insert_eq_cons,
    Multiset.erase_cons_head, Multiset.map_singleton, Multiset.sum_singleton] at h
  have hsub : (1 : ℂ) - ((1 - a - b : ℝ) : ℂ) = ((a + b : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsub] at h
  rw [one_div]
  exact_mod_cast h

end TauCeti.Probability
