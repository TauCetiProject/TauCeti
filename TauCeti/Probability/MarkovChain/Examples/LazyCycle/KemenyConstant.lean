/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.MarkovChain.FundamentalMatrix
import TauCeti.Probability.MarkovChain.KemenyConstant.Basic
import TauCeti.Probability.MarkovChain.MeanHittingTime.FundamentalMatrix

/-!
# Kemeny's constant of the symmetric walk on the cycle

The trace of the fundamental matrix of the symmetric nearest-neighbour walk on the cycle `ZMod n`
is `(n² - 1) / 6` (`TauCeti.Probability.trace_fundamentalMatrix_cycleStep`).

By the random target lemma it is the mean time `∑ y, π(y) E_x τ_y` to hit a uniform target `y`.
Since `E_x τ_y` is symmetric in `x` and `y`, this is also the mean time `E_π τ_x` to hit `x` from
the uniform law, which is `TauCeti.Probability.meanHittingTime_uniformOn_cycleStep`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Lemma 10.1 for the random target lemma.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti.Probability

/-- **Kemeny's constant of the symmetric walk on the cycle.** For the nearest-neighbour walk on
`ZMod n` with uniform steps and any probability measure `π`, the trace of the fundamental matrix is
`(n² - 1) / 6`. -/
theorem trace_fundamentalMatrix_cycleStep {n : ℕ} [NeZero n] {p : I} (hp : (p : ℝ) = 1 / 2)
    (π : Measure (ZMod n)) [IsProbabilityMeasure π] :
    ((cycleStep n p).fundamentalMatrix π).trace = ((n : ℝ) ^ 2 - 1) / 6 := by
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 NeZero.one_le
  have hsymm (y : ZMod n) : (cycleStep n p).meanHittingTime (Measure.dirac 0) {y} =
      (cycleStep n p).meanHittingTime (Measure.dirac y) {0} := by
    rw [meanHittingTime_dirac_cycleStep hp, meanHittingTime_dirac_cycleStep hp, zero_sub, sub_zero]
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have : NeZero y := ⟨hy⟩
      rw [ZMod.val_neg_of_ne_zero, Nat.sub_sub_self y.val_lt.le, mul_comm]
  have h := Kernel.sum_mul_meanHittingTime_eq_trace (cycleStep_invariant_uniformOn (n := n) p) 0
  have h' := meanHittingTime_uniformOn_cycleStep (n := n) hp 0
  rw [Kernel.meanHittingTime_uniformOn_univ, Finset.mul_sum] at h'
  simp only [hsymm, uniformOn_univ, Measure.count_singleton] at h
  rw [Kernel.trace_fundamentalMatrix_congr _ π (uniformOn Set.univ)]
  refine (ENNReal.ofReal_eq_ofReal_iff ?_ (by nlinarith)).1 (h.symm.trans ?_)
  · refine le_trans ?_ Kernel.card_sub_one_div_two_le_trace_fundamentalMatrix
    rw [ZMod.card]
    linarith
  · simpa using h'

end TauCeti.Probability
