/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Topology.Closure

/-!
# Weak limits in the usual stochastic order

`MeasureTheory.Measure.cdf_le_of_tendsto` shows that weak limits preserve the usual stochastic
order of real probability measures, written `∀ x, cdf ν x ≤ cdf μ x`. This complements
`MeasureTheory.ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt`: the limiting inequality
holds at every threshold, including atoms. For sequences, termwise stochastic order suffices.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 1.A.3(c).
-/

public section

open Filter ProbabilityTheory Set
open scoped Topology

namespace MeasureTheory.Measure

/-- The usual stochastic order is preserved under weak convergence of probability measures
on `ℝ`. At each threshold, it suffices that the CDF inequality hold frequently along the
convergence filter (cf. Shaked–Shanthikumar, Theorem 1.A.3(c)). -/
theorem cdf_le_of_tendsto {ι : Type*} {l : Filter ι}
    {μs νs : ι → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν))
    (h : ∀ y, ContinuousAt (cdf (μ : Measure ℝ)) y →
      ContinuousAt (cdf (ν : Measure ℝ)) y →
      ∃ᶠ i in l, cdf (νs i : Measure ℝ) y ≤ cdf (μs i : Measure ℝ) y) (x : ℝ) :
    cdf (ν : Measure ℝ) x ≤ cdf (μ : Measure ℝ) x := by
  have hd : Dense {y | ContinuousAt (cdf (μ : Measure ℝ)) y ∧
      ContinuousAt (cdf (ν : Measure ℝ)) y} := by
    have hc : Set.Countable ({y | ¬ ContinuousAt (cdf (μ : Measure ℝ)) y} ∪
        {y | ¬ ContinuousAt (cdf (ν : Measure ℝ)) y}) :=
      (cdf (μ : Measure ℝ)).mono.countable_not_continuousAt.union
        (cdf (ν : Measure ℝ)).mono.countable_not_continuousAt
    simpa only [← ofPred_or, compl_ofPred, not_or, not_not] using hc.dense_compl ℝ
  have hright : 𝓝[>] x ≤ 𝓝[Ici x] x := nhdsWithin_mono x Ioi_subset_Ici_self
  have hμright : Tendsto (cdf (μ : Measure ℝ)) (𝓝[>] x) (𝓝 (cdf (μ : Measure ℝ) x)) :=
    ((cdf (μ : Measure ℝ)).right_continuous x).tendsto.mono_left hright
  have hνright : Tendsto (cdf (ν : Measure ℝ)) (𝓝[>] x) (𝓝 (cdf (ν : Measure ℝ) x)) :=
    ((cdf (ν : Measure ℝ)).right_continuous x).tendsto.mono_left hright
  refine le_of_tendsto_of_tendsto_of_frequently hνright hμright ?_
  exact (hd.frequently_mem_nhdsWithin isOpen_Ioi).mono fun y ⟨hyμ, hyν⟩ ↦
    le_of_tendsto_of_tendsto_of_frequently
      (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hν hyν)
      (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hμ hyμ) (h y hyμ hyν)

end MeasureTheory.Measure
