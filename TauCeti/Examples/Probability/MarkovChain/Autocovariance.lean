/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Tactic.NormNum
import TauCeti.Probability.MarkovChain.Examples.TwoState.AsymptoticVariance
import TauCeti.Probability.MarkovChain.Examples.TwoState.Autocovariance
import TauCeti.Probability.Moments.Variance

/-!
# Examples: a divergent series of autocovariances

For the two-state chain that switches at every step and `f = (1, -1)` the covariances are
`1, -1, 1, -1, …`. Their series diverges, although the asymptotic variance is defined and equal to
`0`: the aperiodicity in
`ProbabilityTheory.Kernel.Invariant.hasSum_covariance` cannot be dropped.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open scoped Matrix

namespace TauCeti.Examples.Autocovariance

/-- For the switching chain the series of autocovariances of `f = (1, -1)` diverges, while the
asymptotic variance is `0`. -/
theorem not_summable_covariance_switchingChain :
    ¬ Summable (fun k : ℕ ↦ 2 * cov[fun ω : ℕ → Bool ↦ bif ω 0 then (-1 : ℝ) else 1,
        fun ω ↦ bif ω (k + 1) then (-1 : ℝ) else 1;
        markovChainLaw (twoStateEquilibrium 1 1) (twoStateChain 1 1)]) ∧
      (twoStateChain 1 1).asymptoticVariance (twoStateEquilibrium 1 1)
        (fun x ↦ bif x then -1 else 1) = 0 := by
  constructor
  · intro hs
    have hvar : Var[fun x : Bool ↦ bif x then (-1 : ℝ) else 1; twoStateEquilibrium 1 1] = 1 := by
      rw [variance_fintype, integral_fintype .of_finite]
      simp
      norm_num
    have hterm (k : ℕ) : 2 * cov[fun ω : ℕ → Bool ↦ bif ω 0 then (-1 : ℝ) else 1,
        fun ω ↦ bif ω (k + 1) then (-1 : ℝ) else 1;
        markovChainLaw (twoStateEquilibrium 1 1) (twoStateChain 1 1)] = 2 * (-1) ^ (k + 1) := by
      rw [covariance_twoStateChain 1 1 (by norm_num) (fun x ↦ bif x then (-1 : ℝ) else 1) (k + 1),
        hvar]
      norm_num
    have h0 := (hs.congr hterm).tendsto_atTop_zero.norm
    simp at h0
  · rw [twoStateChain_asymptoticVariance]
    norm_num

end TauCeti.Examples.Autocovariance
