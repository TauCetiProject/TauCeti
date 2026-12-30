/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Combinatorics.Enumerative.SuccessorArray
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Communication
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Invariant
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Recurrence
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.ReturnMean
import TauCeti.Probability.MarkovChain.Occupation
import TauCeti.Probability.MarkovChain.RatioLimit

/-!
# The ratio limit theorem for the symmetric integer walk

The symmetric walk on `ℤ` is irreducible and null recurrent, and counting measure is invariant for
it. The ratio limit theorem for infinite invariant measures therefore applies: for summable `f` and
`g` with `∑ g ≠ 0`, from every initial measure, almost surely

```text
(∑_{k < n} f (X_k)) / (∑_{k < n} g (X_k))  →  (∑ f) / (∑ g).
```

In particular the walk visits any two integers equally often in the limit,
`N_n(y) / N_n(z) → 1`, although the fraction of time `N_n(y) / n` that it spends at each integer
tends to `0`. The second statement holds for the biased walks too.

## Main results

* `TauCeti.Probability.integerWalk_ae_tendsto_sum_div_sum`: the ratio limit theorem for the
  symmetric walk.
* `TauCeti.Probability.integerWalk_ae_tendsto_visitCount_div_visitCount`: the numbers of visits to
  two integers have ratio tending to `1`.
* `TauCeti.Probability.integerWalk_ae_tendsto_visitCount_div`: every integer walk has zero
  occupation frequency at every integer.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 5.6.7.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §§1.6, 1.7 and 1.10.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TauCeti.Probability

/-- The symmetric integer walk is irreducible. -/
private theorem integerWalk_isIrreducible_of_eq_half {p : unitInterval} (hp : (p : ℝ) = 1 / 2) :
    Kernel.IsIrreducible Measure.count (integerWalk p) :=
  (integerWalk_isIrreducible_iff p).2 (by rw [hp]; norm_num)

/-- **The ratio limit theorem for the symmetric integer walk.** For summable `f : ℤ → ℝ` and
`g : ℤ → ℝ` with nonzero sum, from every initial measure, almost surely
`(∑_{k < n} f (X_k)) / (∑_{k < n} g (X_k)) → (∑ f) / (∑ g)`. -/
theorem integerWalk_ae_tendsto_sum_div_sum {p : unitInterval} (hp : (p : ℝ) = 1 / 2) {f g : ℤ → ℝ}
    (hf : Summable f) (hg : ∑' y, g y ≠ 0) (ν : Measure ℤ) :
    ∀ᵐ ω ∂markovChainLaw ν (integerWalk p),
      Tendsto (fun n => (∑ k ∈ range n, f (ω k)) / ∑ k ∈ range n, g (ω k)) atTop
        (𝓝 ((∑' y, f y) / ∑' y, g y)) := by
  have := integerWalk_isIrreducible_of_eq_half hp
  have hfi : Integrable f Measure.count := integrable_count_iff.2 hf.norm
  have hgs : Summable g := by
    by_contra h
    exact hg (tsum_eq_zero_of_not_summable h)
  have hgi : Integrable g Measure.count := integrable_count_iff.2 hgs.norm
  rw [← integral_count_eq_tsum hfi, ← integral_count_eq_tsum hgi]
  exact (integerWalk_invariant_count p).ae_tendsto_sum_div_sum
    ((integerWalk_isRecurrent_iff p 0).2 hp) hfi (by rwa [integral_count_eq_tsum hgi]) ν

/-- **The symmetric integer walk visits all integers equally often in the limit.** From every
initial measure, almost surely, for all integers `y` and `z`, the ratio of the numbers of visits to
`y` and to `z` before time `n` tends to `1`. -/
theorem integerWalk_ae_tendsto_visitCount_div_visitCount {p : unitInterval}
    (hp : (p : ℝ) = 1 / 2) (ν : Measure ℤ) :
    ∀ᵐ ω ∂markovChainLaw ν (integerWalk p), ∀ y z,
      Tendsto (fun n => (visitCount ω y n : ℝ) / visitCount ω z n) atTop (𝓝 1) := by
  have := integerWalk_isIrreducible_of_eq_half hp
  simpa using (integerWalk_invariant_count p).ae_tendsto_visitCount_div_visitCount
    ((integerWalk_isRecurrent_iff p 0).2 hp) (by simp) ν

/-- **The integer walks have zero occupation frequencies.** For every `p` and every initial measure,
almost surely, for every integer `y`, the fraction of the times before `n` spent at `y` tends to
`0`. -/
theorem integerWalk_ae_tendsto_visitCount_div (p : unitInterval) (ν : Measure ℤ) :
    ∀ᵐ ω ∂markovChainLaw ν (integerWalk p), ∀ y,
      Tendsto (fun n : ℕ => (visitCount ω y n : ℝ) / n) atTop (𝓝 0) := by
  refine ae_all_iff.2 fun y => ?_
  filter_upwards [Measure.ae_tendsto_visitCount_div_markovChainLaw ν (integerWalk p) y] with ω hω
  have hshift : (shift ℤ)^[1] ω = fun k => ω (k + 1) := by
    ext k
    simp [shift_apply]
  refine (tendsto_visitCount_shift_iterate_div_iff ω y 1 0).1 ?_
  rw [hshift]
  simpa using hω

end TauCeti.Probability
