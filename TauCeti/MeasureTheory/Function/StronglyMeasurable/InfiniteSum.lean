/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Measurability of totalized series

For a countable family of strongly measurable functions in a complete normed additive group,
the locus of unconditional summability is measurable. Consequently the sum, set to zero outside
that locus, is strongly measurable without a pointwise summability hypothesis. This includes orbit
sums that converge only almost everywhere.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

/-- The locus where a countable family of strongly measurable functions is unconditionally
summable is measurable. -/
theorem measurableSet_summable {X ι E : Type*} [MeasurableSpace X] [Countable ι]
    [NormedAddCommGroup E] [CompleteSpace E]
    {f : ι → X → E} (hf : ∀ i, StronglyMeasurable (f i)) :
    MeasurableSet {x | Summable fun i ↦ f i x} := by
  classical
  let S (s : Finset ι) : X → E := ∑ i ∈ s, f i
  have hS (s : Finset ι) : StronglyMeasurable (S s) :=
    Finset.stronglyMeasurable_sum s fun i _ ↦ hf i
  have heq : {x | Summable fun i ↦ f i x} =
      ⋂ n : ℕ, ⋃ a : Finset ι, ⋂ b ≥ a, ⋂ c ≥ a,
        {x | dist (S b x) (S c x) < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, summable_iff_cauchySeq_finset,
      Metric.cauchySeq_iff, S, Finset.sum_apply]
    refine ⟨fun h n ↦ h _ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨a, ha⟩ := h n
    exact ⟨a, fun b hb c hc ↦ (ha b hb c hc).trans hn⟩
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun c ↦ MeasurableSet.iInter fun _ ↦
    ((hS b).dist (hS c)).measurableSet_lt stronglyMeasurable_const

/-- A countable unconditional sum of strongly measurable functions into a complete normed
additive group is strongly measurable, with value zero where the series is not summable. -/
theorem MeasureTheory.StronglyMeasurable.tsum_of_countable {X ι E : Type*}
    [MeasurableSpace X] [Countable ι] [NormedAddCommGroup E] [CompleteSpace E]
    {f : ι → X → E} (hf : ∀ i, StronglyMeasurable (f i)) :
    StronglyMeasurable fun x ↦ ∑' i, f i x := by
  classical
  let A := {x | Summable fun i ↦ f i x}
  refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset ι))
    (f := fun s ↦ A.indicator (∑ i ∈ s, f i)) (fun s ↦ ?_) ?_
  · exact (Finset.stronglyMeasurable_sum s fun i _ ↦ hf i).indicator (measurableSet_summable hf)
  · rw [tendsto_pi_nhds]
    intro x
    by_cases hx : x ∈ A
    · simpa only [indicator_of_mem hx, Finset.sum_apply, HasSum,
        SummationFilter.unconditional_filter] using
        (mem_ofPred.mp hx).hasSum
    · simpa only [indicator_of_notMem hx, tsum_eq_zero_of_not_summable hx] using
        (tendsto_const_nhds (x := (0 : E)) (f := (atTop : Filter (Finset ι))))
