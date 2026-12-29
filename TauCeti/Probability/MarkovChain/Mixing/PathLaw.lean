/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Map

/-!
# Distance to stationarity of path laws

Two Markov chains with the same kernel are as far apart in total variation as their initial laws:
the path law is the image of the initial law under a Markov kernel, and the initial law is the
image of the path law under the coordinate at time `0`.

The path of a chain after time `r` is a chain started from the time-`r` law. So, after a burn-in of
`r` steps from a state `x`, the probability that the future path lies in a measurable set of paths
is within the distance to stationarity `d(r) = Kernel.tvToStationary κ π r` of its probability for
the chain started from a probability measure `π`. No finiteness of the state space is needed.

## Main declarations

* `ProbabilityTheory.Kernel.tvDist_markovChainLaw`: the total variation distance between the path
  laws of two chains with the same kernel is that of their initial laws.
* `ProbabilityTheory.Kernel.abs_measureReal_preimage_shift_iterate_sub_le_tvToStationary`: after
  a burn-in of `r` steps, path probabilities are within `d(r)` of those of the chain started from
  `π`.
* `ProbabilityTheory.Kernel.tvDist_map_shift_iterate_markovChainKernel_le`: after `r` steps, the
  laws of the future paths from two states are at distance at most twice the distance between
  starts `Kernel.tvBetweenStarts κ r`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, proof of Theorem 12.21.
-/

public section

noncomputable section

open MeasureTheory

namespace ProbabilityTheory.Kernel

open TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] (κ : Kernel α α) [IsMarkovKernel κ]

/-- The total variation distance between the path laws of two chains with the same kernel is the
total variation distance between their initial laws: the path law is the image of the initial law
under a Markov kernel, and the initial law is the image of the path law under the coordinate at
time `0`. -/
theorem tvDist_markovChainLaw (μ ν : Measure α) :
    tvDist (markovChainLaw μ κ) (markovChainLaw ν κ) = tvDist μ ν := by
  refine le_antisymm ?_ ?_
  · rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp]
    exact Measure.tvDist_comp_le _ μ ν
  · calc tvDist μ ν = tvDist ((markovChainLaw μ κ).map fun ω => ω 0)
          ((markovChainLaw ν κ).map fun ω => ω 0) := by
          rw [markovChainLaw_map_eval_zero, markovChainLaw_map_eval_zero]
      _ ≤ tvDist (markovChainLaw μ κ) (markovChainLaw ν κ) :=
          tvDist_map_le _ _ (measurable_pi_apply 0)

/-- The laws of the path from time `r` on, for the chain started at two states, are at distance at
most twice the distance between starts after `r` steps. -/
theorem tvDist_map_shift_iterate_markovChainKernel_le (r : ℕ) (x y : α) :
    tvDist ((κ.markovChainKernel x).map (shift α)^[r])
      ((κ.markovChainKernel y).map (shift α)^[r]) ≤ 2 * κ.tvBetweenStarts r := by
  rw [markovChainKernel_apply, markovChainKernel_apply,
    Measure.markovChainLaw_map_shift_iterate, Measure.markovChainLaw_map_shift_iterate,
    tvDist_markovChainLaw, Measure.dirac_bind (Kernel.measurable _),
    Measure.dirac_bind (Kernel.measurable _)]
  linarith [κ.tvDist_pow_apply_div_two_le_tvBetweenStarts_of_isFiniteKernel (t := r) x y]

variable {κ} {π : Measure α} [IsProbabilityMeasure π]

/-- **Burn-in.** After `r` steps from a state `x`, the probability that the future path lies in a
measurable set `B` of paths differs from the probability of `B` for the chain started from `π` by
at most the distance to stationarity `d(r) = Kernel.tvToStationary κ π r`. -/
theorem abs_measureReal_preimage_shift_iterate_sub_le_tvToStationary {B : Set (ℕ → α)}
    (hB : MeasurableSet B) (x : α) (r : ℕ) :
    |(markovChainLaw (Measure.dirac x) κ).real ((shift α)^[r] ⁻¹' B) -
        (markovChainLaw π κ).real B| ≤ κ.tvToStationary π r := by
  rw [← map_measureReal_apply (measurable_shift_iterate r) hB,
    Measure.markovChainLaw_map_shift_iterate, Measure.dirac_bind (Kernel.measurable _)]
  calc _ ≤ tvDist (markovChainLaw ((κ ^ r) x) κ) (markovChainLaw π κ) / 2 :=
        abs_measureReal_sub_le_tvDist_div_two (by simp) B
    _ = tvDist ((κ ^ r) x) π / 2 := by rw [tvDist_markovChainLaw]
    _ ≤ κ.tvToStationary π r := κ.tvDist_pow_apply_div_two_le_tvToStationary_of_isFiniteKernel x

end ProbabilityTheory.Kernel
