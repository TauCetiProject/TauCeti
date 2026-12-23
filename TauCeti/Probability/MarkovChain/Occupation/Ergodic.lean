/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.Occupation

/-!
# Occupation frequencies of irreducible Markov chains

Let `κ` be an irreducible Markov kernel (for the counting measure) with an invariant probability
measure `π`. Started from any initial measure `ν`, almost every path of the chain spends a
fraction of its time at each state `y` that converges to `π {y}`. The chain need not be aperiodic
or reversible, and need not start from `π`: the law at time `n` may fail to converge while its
occupation frequencies do. The time averages of general integrable observables are treated by
the strong law `ProbabilityTheory.Kernel.Invariant.ae_tendsto_inv_smul_sum_range_markovChainLaw`.

The occupation limit combines three facts about irreducible chains with an invariant probability
measure: every state is positive recurrent, hence hit almost surely from every initial law
(`ProbabilityTheory.Kernel.IsRecurrent.ae_hittingAfter_ne_top_of_isIrreducible`); once hit, the
frequency of the visits to `y` converges to the reciprocal mean return time
(`MeasureTheory.Measure.ae_tendsto_visitCount_div_markovChainLaw`); and that reciprocal is
`π {y}` by Kac's formula
(`ProbabilityTheory.Kernel.Invariant.apply_singleton_eq_inv_meanReturnTime`).

## Main results

* `ProbabilityTheory.Kernel.Invariant.ae_tendsto_visitCount_div_markovChainLaw`: almost surely,
  for every state `y`, the fraction of the times `0, …, n - 1` spent at `y` tends to `π {y}`.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Theorem C.1.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.10, Theorem 1.10.2.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open TauCeti TauCeti.Probability

namespace ProbabilityTheory.Kernel.Invariant

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {κ : Kernel α α} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
  {π : Measure α} [IsProbabilityMeasure π]

/-- **Occupation frequencies of an irreducible chain.** If `π` is an invariant probability
measure of an irreducible chain, then from any initial measure, almost surely, the fraction of the
times `0, …, n - 1` spent at each state `y` converges to `π {y}`. -/
theorem ae_tendsto_visitCount_div_markovChainLaw (hπ : κ.Invariant π) (ν : Measure α) :
    ∀ᵐ ω ∂markovChainLaw ν κ, ∀ y,
      Tendsto (fun n : ℕ => (visitCount ω y n : ℝ) / n) atTop (𝓝 (π.real {y})) := by
  have := countable_of_isIrreducible_count (κ := κ)
  refine ae_all_iff.mpr fun y => ?_
  filter_upwards [Measure.ae_tendsto_visitCount_div_markovChainLaw ν κ y,
    (hπ.isPositiveRecurrent y).isRecurrent.ae_hittingAfter_ne_top_of_isIrreducible ν y]
    with ω hω hhit
  simp only [ne_eq, hhit, not_false_eq_true, ↓reduceIte] at hω
  rw [← hπ.apply_singleton_eq_inv_meanReturnTime y, ← measureReal_def,
    ← funext (shift_apply ω), ← Function.iterate_one (shift α)] at hω
  exact (tendsto_visitCount_shift_iterate_div_iff ω y 1 _).mp hω

end ProbabilityTheory.Kernel.Invariant
