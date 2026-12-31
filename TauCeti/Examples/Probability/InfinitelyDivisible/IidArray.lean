/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.IidArray
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.InfinitelyDivisible.SizeConstraints

/-!
# Checks: limits of sums of independent identically distributed rows

In `TauCeti.Probability.InfinitelyDivisible.IidArray`, the number of draws in a row has to tend to
infinity: a single draw from the fair Bernoulli law converges in distribution, but its law is not
infinitely divisible.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

public section

namespace TauCeti.Examples.IidArray

/-- With `k n = 1` draw from the fair Bernoulli law in every row, the sums converge in distribution,
but the limit is not infinitely divisible: it has bounded support and is not a point mass. So the
hypothesis `k n → ∞` of `MeasureTheory.TendstoInDistribution.isInfinitelyDivisible_of_iid` cannot be
dropped. -/
example :
    TendstoInDistribution (fun _ (x : Fin 1 → ℝ) ↦ ∑ i, x i) atTop id
        (fun _ : ℕ ↦ Measure.pi fun _ ↦ Ber((1 : ℝ), 0, unitInterval.half))
        Ber((1 : ℝ), 0, unitInterval.half) ∧
      ¬ IsInfinitelyDivisible Ber((1 : ℝ), 0, unitInterval.half) := by
  refine ⟨(Eventually.of_forall fun _ ↦ iidSumLaw_one _).tendstoInDistribution_iid, fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := isDegenerate_iff.1 <| h.isDegenerate_of_measure_compl_Icc (R := 1) (by
    rw [bernoulliMeasure_apply_of_notMem_of_notMem] <;> simp)
  -- both `1` and `0` are charged, so both are equal to `c`
  have h1 : Ber((1 : ℝ), 0, unitInterval.half) {1} ≠ 0 :=
    Probability.bernoulliMeasure_singleton_left_ne_zero (by simp)
  have h0 : Ber((1 : ℝ), 0, unitInterval.half) {0} ≠ 0 :=
    Probability.bernoulliMeasure_singleton_right_ne_zero (by norm_num)
  simp_all

end TauCeti.Examples.IidArray
