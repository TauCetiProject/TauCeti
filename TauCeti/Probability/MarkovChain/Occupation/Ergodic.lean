/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.Occupation

/-!
# The ergodic theorem for irreducible Markov chains

Let `κ` be an irreducible Markov kernel (for the counting measure) with an invariant probability
measure `π`. Started from any initial measure `ν`, almost every path of the chain spends a
fraction of its time at each state `y` that converges to `π {y}`; on a finite state space the
time averages `n⁻¹ • ∑ k < n, f (ω k)` of every observable `f` therefore converge almost surely
to the space average `∫ x, f x ∂π`. The chain need not be aperiodic or reversible, and need not
start from `π`: the law at time `n` may fail to converge while its time averages do.

The occupation limit combines three facts about irreducible chains with an invariant probability
measure: every state is positive recurrent, hence hit almost surely from every initial law
(`ProbabilityTheory.Kernel.IsRecurrent.ae_hittingAfter_ne_top_of_isIrreducible`); once hit, the
frequency of the visits to `y` converges to the reciprocal mean return time
(`MeasureTheory.Measure.ae_tendsto_visitCount_div_markovChainLaw`); and that reciprocal is
`π {y}` by Kac's formula
(`ProbabilityTheory.Kernel.Invariant.apply_singleton_eq_inv_meanReturnTime`).
On a finite state space the time average is the finite sum `∑ y, (V_y(n) / n) • f y` over the
occupation counts `V_y(n)`, and the ergodic theorem follows termwise.

## Main results

* `ProbabilityTheory.Kernel.Invariant.ae_tendsto_visitCount_div_markovChainLaw`: almost surely,
  for every state `y`, the fraction of the times `0, …, n - 1` spent at `y` tends to `π {y}`.
* `ProbabilityTheory.Kernel.Invariant.ae_tendsto_inv_smul_sum_range_markovChainLaw`: the
  **ergodic theorem**: on a finite state space, almost surely
  `n⁻¹ • ∑ k ∈ Finset.range n, f (ω k) → ∫ x, f x ∂π` for every `f` with values in a real Banach
  space.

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
    ← funext (shift_apply ω)] at hω
  exact (tendsto_visitCount_shift_iterate_div_iff ω y 1 _).mp hω

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The ergodic theorem for finite Markov chains.** If `π` is an invariant probability measure
of an irreducible chain on a finite state space, then from any initial measure, almost surely, the
time averages `n⁻¹ • ∑ k < n, f (ω k)` of every observable `f` converge to its mean
`∫ x, f x ∂π`. -/
theorem ae_tendsto_inv_smul_sum_range_markovChainLaw [Finite α] (hπ : κ.Invariant π)
    (ν : Measure α) (f : α → E) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f (ω k)) atTop
        (𝓝 (∫ x, f x ∂π)) := by
  classical
  have := Fintype.ofFinite α
  filter_upwards [hπ.ae_tendsto_visitCount_div_markovChainLaw ν] with ω hω
  -- The time average is the occupation-weighted sum `∑ y, (V_y(n) / n) • f y`.
  have hsum (n : ℕ) : (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f (ω k) =
      ∑ y, ((visitCount ω y n : ℝ) / n) • f y := by
    rw [← Finset.sum_fiberwise (Finset.range n) ω, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl fun k hk => congrArg f (Finset.mem_filter.mp hk).2,
      Finset.sum_const, visitCount_eq_count, Nat.count_eq_card_filter_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_eq_div]
  rw [integral_fintype Integrable.of_finite]
  simp_rw [hsum]
  exact tendsto_finsetSum _ fun y _ => (hω y).smul_const (f y)

end ProbabilityTheory.Kernel.Invariant
