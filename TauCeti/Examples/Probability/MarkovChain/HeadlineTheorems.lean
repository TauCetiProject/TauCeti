/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.MarkovChain.Convergence
public import TauCeti.Probability.MarkovChain.Equilibrium
public import TauCeti.Probability.MarkovChain.Occupation

/-!
# Examples: the main theorems on countable Markov chains in elementary form

The library states its theorems on homogeneous Markov chains through named notions: the mean
return time `ProbabilityTheory.Kernel.meanReturnTime`, positive recurrence, and visit counts
`TauCeti.visitCount`. This file restates the main theorems with every such notion written out by
hand, in the form a textbook gives them, and checks that each follows from the library.

Throughout, `κ` is a Markov kernel on a countable state space `S` with measurable singletons, and
`markovChainLaw ν κ` is the law on `S^ℕ` of the chain started from `ν`. The first return time to
`x` is `Function.hittingAfter w {x} 1`, the first time `n ≥ 1` with `w n = x`, or `⊤`; the mean
return time `m_x` is its expectation under `markovChainLaw (dirac x) κ`, read in `ℝ≥0∞`, a path
that never returns contributing `⊤`.

* The ergodic theorem for occupation frequencies: for every chain, every initial law `ν` and
  every state `y`, the fraction of the times `1, …, n` spent at `y` tends almost surely to
  `m_y⁻¹` (zero when `m_y = ∞`) on the event that `y` is reached, and to zero off it.
* Detailed balance on a countable space is the singleton test
  `π {x} κ(x, {y}) = π {y} κ(y, {x})`; here `κ` may be any kernel, Markov or not.
* An irreducible chain has an invariant probability exactly when every mean return time is
  finite; it then gives each state `x` the mass `m_x⁻¹` (Kac's formula), without aperiodicity.
* An irreducible chain on a finite nonempty state space has exactly one invariant probability.
* An irreducible aperiodic chain with an invariant probability converges to it in total variation
  from every initial law; without one, the mass at each state tends to zero.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.5–§1.10.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.Examples.MarkovChainHeadlineTheorems

/-- The number of visits to `y` at the times `1, …, n`, written as a sum of indicators, is the
library's visit count of the path shifted by one step. -/
private theorem sum_Icc_indicator_eq_visitCount {S : Type*} (w : ℕ → S) (y : S) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ({y} : Set S).indicator (fun _ => (1 : ℝ)) (w k) =
      visitCount (fun k => w (k + 1)) y n := by
  rw [cast_visitCount_eq_sum_indicator, Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun k => ({y} : Set S).indicator 1 (w k)) 0 n 1, zero_add,
    Finset.Ico_add_one_right_eq_Icc, Pi.one_def]

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  (κ : Kernel S S) [IsMarkovKernel κ]

omit [MeasurableSingletonClass S] in
/-- The mean return time written out by hand, with the first return time read in `WithTop ℕ` and
a missing return counted as `⊤`, is the library's `ProbabilityTheory.Kernel.meanReturnTime`. -/
theorem lintegral_hittingAfter_eq_meanReturnTime (x : S) :
    ∫⁻ w, (if h : Function.hittingAfter w {x} 1 = ⊤ then ⊤
        else ((Function.hittingAfter w {x} 1).untop h : ℝ≥0∞))
      ∂markovChainLaw (Measure.dirac x) κ = κ.meanReturnTime x := by
  rw [Kernel.meanReturnTime_def]
  refine lintegral_congr fun w => ?_
  generalize Function.hittingAfter w {x} 1 = t
  split_ifs with h
  · exact h ▸ ENat.toENNReal_top.symm
  · obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp h
    exact (ENat.toENNReal_coe n).symm

/-- **The ergodic theorem for occupation frequencies.** For every Markov chain on a countable
state space, every initial measure `ν` and every state `y`, almost surely the fraction of the
times `1, …, n` spent at `y` tends to `m_y⁻¹`, read as a real number, on the event that the chain
reaches `y`, and to zero off it. No irreducibility or aperiodicity is assumed. -/
example [Countable S] (ν : Measure S) (y : S) :
    ∀ᵐ w ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ =>
          (∑ k ∈ Finset.Icc 1 n, ({y} : Set S).indicator (fun _ => (1 : ℝ)) (w k)) / n)
        atTop
        (𝓝 (if Function.hittingAfter w {y} 0 = ⊤ then 0
          else (∫⁻ w, (if h : Function.hittingAfter w {y} 1 = ⊤ then ⊤
              else ((Function.hittingAfter w {y} 1).untop h : ℝ≥0∞))
            ∂markovChainLaw (Measure.dirac y) κ)⁻¹.toReal)) := by
  filter_upwards [Measure.ae_tendsto_visitCount_div_markovChainLaw ν κ y] with w hw
  simp only [sum_Icc_indicator_eq_visitCount, lintegral_hittingAfter_eq_meanReturnTime]
  by_cases hy : Function.hittingAfter w {y} 0 = ⊤ <;> simpa [hy] using hw

omit [IsMarkovKernel κ] in
/-- **Detailed balance on a countable state space.** A measure `π` satisfies Mathlib's
detailed-balance predicate for `κ` exactly when the flux from `x` to `y` equals the flux from `y`
to `x` for every pair of states. -/
example [Countable S] (π : Measure S) :
    κ.IsReversible π ↔ ∀ x y : S, π {x} * κ x {y} = π {y} * κ y {x} :=
  Kernel.isReversible_iff_singleton

/-- **Positive recurrence and invariant probabilities.** An irreducible chain on a countable state
space has an invariant probability exactly when every state has finite mean return time. -/
example [Nonempty S] [Kernel.IsIrreducible Measure.count κ] :
    (∃ π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π) ↔
      ∀ x, ∫⁻ w, (if h : Function.hittingAfter w {x} 1 = ⊤ then ⊤
          else ((Function.hittingAfter w {x} 1).untop h : ℝ≥0∞))
        ∂markovChainLaw (Measure.dirac x) κ < ⊤ := by
  simpa only [lintegral_hittingAfter_eq_meanReturnTime, Kernel.isPositiveRecurrent_iff] using
    κ.exists_invariant_probability_iff_forall_isPositiveRecurrent

/-- **Kac's formula.** An invariant probability of an irreducible chain gives each state the
reciprocal of its mean return time; no aperiodicity hypothesis is needed. -/
example (π : Measure S) [IsProbabilityMeasure π] [Kernel.IsIrreducible Measure.count κ]
    (hπ : κ.Invariant π) (x : S) :
    π {x} = (∫⁻ w, (if h : Function.hittingAfter w {x} 1 = ⊤ then ⊤
        else ((Function.hittingAfter w {x} 1).untop h : ℝ≥0∞))
      ∂markovChainLaw (Measure.dirac x) κ)⁻¹ := by
  rw [lintegral_hittingAfter_eq_meanReturnTime]
  exact hπ.apply_singleton_eq_inv_meanReturnTime x

/-- An irreducible chain on a finite nonempty state space has exactly one invariant
probability. -/
example [Finite S] [Nonempty S] [Kernel.IsIrreducible Measure.count κ] :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π :=
  Kernel.existsUnique_invariant_probability κ

/-- **Convergence to equilibrium.** For an irreducible aperiodic chain with an invariant
probability `π`, the law at time `n` from any initial probability converges to `π` in Mathlib's
total variation distance. -/
example [Kernel.IsIrreducible Measure.count κ] (hκ : κ.IsAperiodic)
    (π : Measure S) [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ => tvDist ((κ ^ n) ∘ₘ ν) π) atTop (𝓝 0) :=
  hπ.tendsto_tvDist_pow_comp hκ ν

/-- **The null recurrent and transient cases.** For an irreducible aperiodic chain with no
invariant probability, the probability of being at any fixed state at time `n` tends to zero,
from any initial probability. -/
example [Kernel.IsIrreducible Measure.count κ] (hκ : κ.IsAperiodic)
    (hπ : ¬ ∃ π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] (y : S) :
    Tendsto (fun n : ℕ => ((κ ^ n) ∘ₘ ν) {y}) atTop (𝓝 0) :=
  κ.tendsto_pow_comp_apply_singleton_of_not_exists_invariant hκ hπ ν y

end TauCeti.Examples.MarkovChainHeadlineTheorems
