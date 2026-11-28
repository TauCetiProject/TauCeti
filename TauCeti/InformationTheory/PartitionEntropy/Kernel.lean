/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Defs
public import TauCeti.InformationTheory.PartitionEntropy

/-!
# Measurability of partition entropy along a kernel

The entropy of a countable label with measurable atoms is a measurable function of the input
of a kernel. This applies without Markov or finiteness assumptions on the kernel.
-/

public section

open MeasureTheory Real TauCeti

namespace ProbabilityTheory.Kernel

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable ι]

/-- A kernel's input determines the partition entropy of its output measure measurably. -/
theorem measurable_countablePartitionEntropy (κ : Kernel X Y) {a : Y → ι}
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    Measurable fun x ↦ countablePartitionEntropy (κ x) a := by
  simp only [countablePartitionEntropy_def, measureReal_def]
  exact Measurable.tsum fun i ↦
    (continuous_negMulLog.measurable.comp (κ.measurable_coe (ha i)).ennreal_toReal).ennreal_ofReal

end ProbabilityTheory.Kernel
