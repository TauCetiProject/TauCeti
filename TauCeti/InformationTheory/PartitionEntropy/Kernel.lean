/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Basic
public import TauCeti.InformationTheory.PartitionEntropy

/-!
# Measurability of kernel partition entropy

The entropy of a measurable countable label is measurable in the parameter of a kernel.
-/

public section

open MeasureTheory TauCeti Real
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S X ι : Type*} [MeasurableSpace S] [MeasurableSpace X]

/-- The entropy of a measurable countable label is a measurable function of the kernel parameter. -/
theorem measurable_countablePartitionEntropy (κ : Kernel S X) [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {a : X → ι} (ha : Measurable a) :
    Measurable fun s ↦ countablePartitionEntropy (κ s) a := by
  simp only [countablePartitionEntropy_def, measureReal_def]
  exact Measurable.tsum fun i ↦
    (ENNReal.measurable_ofReal.comp continuous_negMulLog.measurable).comp
      ((κ.measurable_coe (ha (measurableSet_singleton i))).ennreal_toReal)

end ProbabilityTheory.Kernel
