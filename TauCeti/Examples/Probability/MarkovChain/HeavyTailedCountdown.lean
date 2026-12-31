/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Zipf.Moments
public import TauCeti.Probability.Renewal.Countdown.RegenerativeVariance

/-!
# The moment hypotheses for the regenerative variance: examples

From `0` let a chain on `ℕ` jump to `j ≥ 1` with probability `j ^ (-s) / ζ(s)`, and then descend
`j → j - 1 → ⋯ → 0`. This is the countdown chain whose reset law is the Zipf law with exponent `s`.
It is irreducible, and for `s > 2` it has an invariant probability `π`. For the indicator `f` of `0`
and the reference state `0`:

* the sum of `|f - π {0}|` over a return cycle is square integrable exactly when `s > 3`;
* the first-entrance solution of the Poisson equation is square integrable for `π` exactly when
  `s > 4`.

For `s = 3` the regenerative variance therefore takes the junk value `0`, although `f - π {0}` is
not a coboundary along the transitions: the vanishing criterion for the regenerative variance needs
its moment hypothesis. For `s = 4` the moment hypothesis of the central limit theorem holds, but the
first-entrance solution is not square integrable, which the formula for the regenerative variance as
a sum of autocovariances has to assume separately.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel.Invariant

variable {s : ℝ} [IsProbabilityMeasure (zipfMeasure s)] {π : Measure ℕ} [SigmaFinite π]
  [NeZero π]

/-- For a nonzero σ-finite invariant measure of the descending chain, the moment hypothesis of the
central limit theorem for the visits to `0` holds exactly when `s > 3`. -/
theorem memLp_two_cycleSum_abs_indicator_singleton_zero_sub_integral_countdownKernel_zipfMeasure_iff
    (hπ : (zipfMeasure s).countdownKernel.Invariant π) :
    MemLp (cycleSum 0 fun z => |({0} : Set ℕ).indicator (1 : ℕ → ℝ) z -
        ∫ u, ({0} : Set ℕ).indicator (1 : ℕ → ℝ) u ∂π|) 2
        (markovChainLaw (Measure.dirac 0) (zipfMeasure s).countdownKernel) ↔ 3 < s := by
  rw [Measure.memLp_cycleSum_abs_indicator_singleton_zero_sub_integral_countdownKernel_iff _ hπ]
  convert memLp_natCast_zipfMeasure_iff (isProbabilityMeasure_zipfMeasure_iff.1 ‹_›) 2 using 2
  norm_num

/-- The value of `poissonSolution` for the visits to `0` is square integrable for a nonzero σ-finite
invariant measure of the descending chain exactly when `s > 4`. It is the first-entrance solution of
the Poisson equation when the measure is a probability. -/
theorem memLp_two_poissonSolution_indicator_singleton_zero_countdownKernel_zipfMeasure_iff
    (hπ : (zipfMeasure s).countdownKernel.Invariant π) :
    MemLp ((zipfMeasure s).countdownKernel.poissonSolution π
      (({0} : Set ℕ).indicator (1 : ℕ → ℝ)) 0) 2 π ↔ 4 < s := by
  refine (Measure.memLp_poissonSolution_indicator_singleton_zero_countdownKernel_iff _ hπ 2).trans
    ((memLp_natCast_zipfMeasure_iff (isProbabilityMeasure_zipfMeasure_iff.1 ‹_›) 3).trans ?_)
  norm_num

end ProbabilityTheory.Kernel.Invariant

namespace TauCeti.Examples.MarkovChain

variable {s : ℝ}

/-- The Zipf law has unbounded support, so the descending chain is irreducible on `ℕ`. -/
private theorem isIrreducible_countdownKernel_zipfMeasure (hs : 1 < s) :
    Kernel.IsIrreducible Measure.count (zipfMeasure s).countdownKernel := by
  have := isProbabilityMeasure_zipfMeasure hs
  refine (Measure.isIrreducible_countdownKernel_iff _).2 fun j => ?_
  have hpos := pos_iff_ne_zero.2 ((zipfMeasure_singleton_ne_zero_iff hs (j + 1)).2 j.succ_ne_zero)
  exact hpos.trans_le (measure_mono (Set.singleton_subset_iff.2 (Set.mem_Ici.2 j.le_succ)))

/-- For `s > 2` the descending chain has an invariant probability. -/
private theorem exists_invariant_countdownKernel_zipfMeasure (hs : 2 < s) :
    ∃ π : Measure ℕ, IsProbabilityMeasure π ∧ (zipfMeasure s).countdownKernel.Invariant π := by
  have := isProbabilityMeasure_zipfMeasure (one_lt_two.trans hs)
  have hint : Integrable (fun j : ℕ => (j : ℝ)) (zipfMeasure s) := by
    simpa [memLp_one_iff_integrable] using
      (memLp_natCast_zipfMeasure_iff (one_lt_two.trans hs) 1).2 (by norm_num; exact hs)
  refine ⟨_, (Measure.isProbabilityMeasure_inv_mean_smul_countdownInvariantMeasure_iff _).2 ?_,
    Measure.invariant_inv_mean_smul_countdownInvariantMeasure _⟩
  have hfin := (hint.add (integrable_const 1)).lintegral_lt_top
  refine ne_of_eq_of_ne (lintegral_congr fun j => ?_) hfin.ne
  rw [Pi.add_apply, ENNReal.ofReal_add j.cast_nonneg zero_le_one]
  simp

/-- **The vanishing criterion for the regenerative variance needs its moment hypothesis.** For the
descending chain with jump probabilities `j⁻³ / ζ(3)` and the indicator `f` of `0`, which is
integrable for the invariant probability `π`, the cycle sum of `f - ∫ f ∂π` is not square
integrable, the regenerative variance takes the junk value `0`, and `f - ∫ f ∂π` is not a coboundary
along the transitions. -/
example : ∃ (κ : Kernel ℕ ℕ) (_ : IsMarkovKernel κ) (π : Measure ℕ) (f : ℕ → ℝ),
    Kernel.IsIrreducible Measure.count κ ∧ IsProbabilityMeasure π ∧ κ.Invariant π ∧
    Integrable f π ∧
    ¬ MemLp (cycleSum 0 fun z => f z - ∫ u, f u ∂π) 2 (markovChainLaw (Measure.dirac 0) κ) ∧
    κ.regenerativeVariance π f 0 = 0 ∧
    ¬ ∃ u : ℕ → ℝ, ∀ y z, 0 < κ y {z} → f y - ∫ v, f v ∂π = u y - u z := by
  have hs : (1 : ℝ) < 3 := by norm_num
  have := isProbabilityMeasure_zipfMeasure hs
  obtain ⟨π, hπ, hinv⟩ := exists_invariant_countdownKernel_zipfMeasure (s := 3) (by norm_num)
  have hL2 : ¬ MemLp (fun j : ℕ => (j : ℝ)) 2 (zipfMeasure 3) := fun h => by
    have := (memLp_natCast_zipfMeasure_iff hs 2).1 h
    norm_num at this
  refine ⟨(zipfMeasure 3).countdownKernel, inferInstance, π, ({0} : Set ℕ).indicator 1,
    isIrreducible_countdownKernel_zipfMeasure hs, hπ, hinv,
    (integrable_const 1).indicator (measurableSet_singleton 0), ?_, ?_, ?_⟩
  · rwa [Measure.memLp_cycleSum_indicator_singleton_zero_sub_integral_countdownKernel_iff _ hinv]
  · rw [Measure.regenerativeVariance_indicator_singleton_zero_countdownKernel _ hinv,
      variance_of_not_memLp .of_discrete hL2, mul_zero]
  · have hpos {k : ℕ} (hk : k ≠ 0) : 0 < zipfMeasure 3 {k} :=
      pos_iff_ne_zero.2 ((zipfMeasure_singleton_ne_zero_iff hs k).2 hk)
    exact Measure.not_exists_indicator_singleton_zero_sub_eq_sub_countdownKernel _ π
      (i := 1) (j := 2) (by norm_num) (hpos one_ne_zero) (hpos two_ne_zero)

/-- **The moment hypothesis of the central limit theorem does not make the first-entrance solution
square integrable.** For the descending chain with jump probabilities `j⁻⁴ / ζ(4)` and the indicator
`f` of `0`, the cycle sum of `|f - ∫ f ∂π|` is square integrable, but the first-entrance solution of
the Poisson equation is not in `L²(π)`. -/
example : ∃ (κ : Kernel ℕ ℕ) (_ : IsMarkovKernel κ) (π : Measure ℕ) (f : ℕ → ℝ),
    Kernel.IsIrreducible Measure.count κ ∧ IsProbabilityMeasure π ∧ κ.Invariant π ∧
    MemLp (cycleSum 0 fun z => |f z - ∫ u, f u ∂π|) 2 (markovChainLaw (Measure.dirac 0) κ) ∧
    ¬ MemLp (κ.poissonSolution π f 0) 2 π := by
  have hs : (1 : ℝ) < 4 := by norm_num
  have := isProbabilityMeasure_zipfMeasure hs
  obtain ⟨π, hπ, hκ⟩ := exists_invariant_countdownKernel_zipfMeasure (s := 4) (by norm_num)
  have hcycle :=
    hκ.memLp_two_cycleSum_abs_indicator_singleton_zero_sub_integral_countdownKernel_zipfMeasure_iff
  have hpoisson :=
    hκ.memLp_two_poissonSolution_indicator_singleton_zero_countdownKernel_zipfMeasure_iff
  exact ⟨(zipfMeasure 4).countdownKernel, inferInstance, π, ({0} : Set ℕ).indicator 1,
    isIrreducible_countdownKernel_zipfMeasure hs, hπ, hκ, hcycle.2 (by norm_num),
    fun h => lt_irrefl _ (hpoisson.1 h)⟩

end TauCeti.Examples.MarkovChain
