/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.InformationTheory.LabelEntropy
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Continuity of finite-label entropy under weak convergence

Finite-label entropy is continuous at probability laws whose mass vanishes on every atom
frontier.
-/

public section

open Filter MeasureTheory Set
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

end TauCeti
