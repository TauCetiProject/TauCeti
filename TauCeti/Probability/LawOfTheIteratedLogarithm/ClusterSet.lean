/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecificLimits.QuotientIncrements
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.Instances.Real.ClusterPt

/-!
# The cluster set of normalised sums of identically distributed variables

Let `X 0, X 1, …` be real random variables with a common law with finite `p`-th moment, and let
`S n = ∑ i < n, X i` be their partial sums. For a normalising sequence `a` with `n ≤ |a n| ^ p`
eventually and `a n / a (n + 1) → 1`, such as `a n = √(2 n log log n)` with `p = 2` in the law of
the iterated logarithm, the normalised sums `S n / a n` move by vanishing steps along almost every
path on which they stay bounded: `X n / a (n + 1) → 0` almost surely by the first Borel–Cantelli
lemma, since `∑ n P(|X 0| ^ p > ε ^ p n)` is finite when `E[|X 0| ^ p]` is. Their set of cluster
points is then the whole interval between their lower and upper limits.

In the law of the iterated logarithm for independent, identically distributed summands with mean
`0` and variance `σ²`, the lower and upper limits of `S n / √(2 n log log n)` are `-σ` and `σ`, and
the theorem here turns this into the statement that the cluster set is `[-σ, σ]`. No independence
is assumed here.

## Main results

* `TauCeti.Probability.ae_mapClusterPt_sum_div_iff_of_identDistrib`: almost surely, if the lower
  and upper limits of `S n / a n` in `EReal` are finite, then `c` is a cluster point of `S n / a n`
  if and only if it lies between them.

## References

* Rick Durrett, *Probability: Theory and Examples*, 5th ed., Exercise 8.5.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace TauCeti.Probability

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ}

/-- **The cluster set of normalised sums is an interval.** Let `X i` be real random variables with
a common law (on another space) with finite `p`-th moment, and let `a` be a normalising sequence
with `n ≤ |a n| ^ p` eventually and `a n / a (n + 1) → 1`. Then almost surely, whenever the lower
and upper limits of `S n / a n`, taken in `EReal`, are finite, where `S n = ∑ i < n, X i`, a real
number `c` is a cluster point of `S n / a n` if and only if it lies between these limits. The
variables need not be independent; the law of the iterated logarithm uses the case `p = 2`. -/
theorem ae_mapClusterPt_sum_div_iff_of_identDistrib (hX : ∀ i, IdentDistrib (X i) Y P Q)
    {p : ℝ≥0} (hY : MemLp Y p Q) {a : ℕ → ℝ} (ha : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ |a n| ^ (p : ℝ))
    (hratio : Tendsto (fun n ↦ a n / a (n + 1)) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P,
      limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) / a n : ℝ) : EReal)) atTop ≠ ⊤ →
      liminf (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) / a n : ℝ) : EReal)) atTop ≠ ⊥ →
      ∀ c : ℝ, MapClusterPt c atTop (fun n ↦ (∑ i ∈ Finset.range n, X i ω) / a n) ↔
        liminf (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) / a n : ℝ) : EReal)) atTop ≤ c ∧
          (c : EReal) ≤
            limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) / a n : ℝ) : EReal)) atTop := by
  filter_upwards [ae_tendsto_div_add_one_of_identDistrib hX hY ha] with ω hω
  intro hsup hinf c
  have hS : Tendsto (fun n ↦ ((∑ i ∈ Finset.range (n + 1), X i ω) -
      ∑ i ∈ Finset.range n, X i ω) / a (n + 1)) atTop (𝓝 0) := by
    simpa only [Finset.sum_range_succ, add_sub_cancel_left] using hω
  exact mapClusterPt_atTop_iff_of_tendsto_sub
    (tendsto_div_add_one_sub_div (S := fun n ↦ ∑ i ∈ Finset.range n, X i ω) hS hratio
      (EReal.isBoundedUnder_abs_of_limsup_ne_top_of_liminf_ne_bot hsup hinf))

end TauCeti.Probability
