/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.Mass
public import TauCeti.InformationTheory.ConditionalLabelEntropy.Countable
public import TauCeti.InformationTheory.CondExpPartitionEntropy.Kernel
import TauCeti.InformationTheory.PartitionEntropy.Kernel

/-!
# Conditional entropy given the sigma algebra of a label

For a countable observation and an arbitrary measurable conditioning
label, the entropy given that label equals the entropy defined by
conditional expectation on the sigma algebra that it generates.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y Z : Type*} [MeasurableSpace X] [mY : MeasurableSpace Y]
  [MeasurableSpace Z] {μ : Measure X} [IsFiniteMeasure μ] {a : X → Y} {b : X → Z}

variable [StandardBorelSpace X] [Nonempty X]

variable [StandardBorelSpace Z] [Nonempty Z]

/-- Conditional entropy of a countable observation given an arbitrary
measurable label equals the entropy given its sigma algebra. -/
theorem conditionalLabelEntropy_eq_condExpCountablePartitionEntropy
    [Countable Z] [MeasurableSingletonClass Z]
    [MeasurableEq Y] (hb : Measurable b) (ha : Measurable a) :
    conditionalLabelEntropy μ b a =
      TauCeti.condExpCountablePartitionEntropy μ (mY.comap a) b := by
  rw [TauCeti.condExpCountablePartitionEntropy_comap_eq_lintegral_condDistrib ha hb,
    lintegral_map ((condDistrib id a μ).measurable_countablePartitionEntropy hb) ha,
    conditionalLabelEntropy_eq_lintegral_mass ha hb, ← lintegral_conditionalMeasure ha
      (f := fun x ↦ atomInformation (conditionalMass μ b a x))
      (measurable_atomInformation.comp (measurable_conditionalMass hb ha))]
  apply lintegral_congr_ae
  filter_upwards [ae_ae_conditionalMeasure_eq ha μ] with x hx
  rw [← factorDisintegration_def, ← conditionalMeasure_def,
    ← lintegral_atomInformation_eq_countablePartitionEntropy hb]
  apply lintegral_congr_ae
  filter_upwards [hx] with y hy
  rw [conditionalMass_def, conditionalMeasure_congr hy]

end TauCeti
