/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.InformationTheory.LabelEntropy
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Continuity of finite-label entropy under weak convergence

Entropy of a finite label is continuous at probability laws whose mass vanishes on the
frontiers of the fibres. Under an invariant law this criterion passes to itinerary labels.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Weak convergence gives convergence of entropy for any finite label whose atom boundaries
are null for the limiting law. -/
theorem tendsto_labelEntropy_of_null_frontier [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [Fintype ι] {β : Type*} {l : Filter β} {νs : β → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} (hν : Tendsto νs l (𝓝 ν)) (a : X → ι)
    (ha : ∀ i, (ν : Measure X) (frontier (a ⁻¹' {i})) = 0) :
    Tendsto (fun j ↦ labelEntropy (νs j : Measure X) a) l
      (𝓝 (labelEntropy (ν : Measure X) a)) := by
  simp only [labelEntropy_def]
  refine tendsto_finsetSum _ fun i _ ↦ Real.continuous_negMulLog.continuousAt.tendsto.comp ?_
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν (ha i)
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- For a continuous measure-preserving map, each fibre of an itinerary label has null
frontier if the original label has null-frontier fibres. -/
theorem null_frontier_preimage_iteratedPartitionLabel [BorelSpace X]
    {μ : Measure X} {T : X → X} (hT : Continuous T) (hμ : MeasurePreserving T μ μ)
    {a : X → ι} (ha : ∀ i, μ (frontier (a ⁻¹' {i})) = 0)
    {n : ℕ} (w : Fin n → ι) :
    μ (frontier (iteratedPartitionLabel T a n ⁻¹' {w})) = 0 := by
  let E (j : Fin n) := T^[j.val] ⁻¹' (a ⁻¹' {w j})
  have hE (j : Fin n) : μ (frontier (E j)) = 0 := by
    apply measure_mono_null ((hT.iterate j.val).frontier_preimage_subset _)
    rw [(hμ.iterate j.val).measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet]
    exact ha _
  have hf : iteratedPartitionLabel T a n ⁻¹' {w} = ⋂ j, E j := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, E, funext_iff,
      iteratedPartitionLabel_apply]
  rw [hf]
  have hu : (⋂ j ∈ (Finset.univ : Finset (Fin n)), E j) = ⋂ j, E j := by simp
  rw [← hu]
  have hfin (s : Finset (Fin n)) : μ (frontier (⋂ j ∈ s, E j)) = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s _ ih =>
      rw [Finset.set_biInter_insert]
      exact null_frontier_inter (hE j) ih
  exact hfin _

end TauCeti
