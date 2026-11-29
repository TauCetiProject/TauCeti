/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

/-!
# Measurability of invariant probabilities

For measurable maps on countably generated spaces, the invariant probabilities form a
measurable set in the Giry measurable space of probability measures.
-/

public section

open MeasureTheory MeasurableSpace

namespace TauCeti

/-- The invariant probabilities of a measurable map on a countably generated space form a
measurable set. -/
theorem measurableSet_invariantProbabilities {X : Type*} [MeasurableSpace X]
    [CountablyGenerated X] {T : X → X} (hT : Measurable T) :
    MeasurableSet (invariantProbabilities T) := by
  have hF : Measurable (fun ν : ProbabilityMeasure X ↦ ν.map T) := by
    let f (ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
      ⟨(ν : Measure X).map T, (Measure.isProbabilityMeasure_map_iff
        (μ := (ν : Measure X)) hT.aemeasurable).2 inferInstance⟩
    have hm : Measurable f := ((Measure.measurable_map T hT).comp measurable_subtypeVal).subtype_mk
    have heq : (fun ν : ProbabilityMeasure X ↦ ν.map T) = f := funext fun ν ↦
      ProbabilityMeasure.toMeasure_injective (ProbabilityMeasure.toMeasure_map ν)
    exact heq.symm ▸ hm
  rw [invariantProbabilities_eq_setOf_map_eq hT]
  let u := TauCeti.MeasureTheory.probabilityMeasureCode (α := X)
  have heq : {ν : ProbabilityMeasure X | ν.map T = ν} = {ν | u (ν.map T) = u ν} :=
    Set.ext fun _ ↦ TauCeti.MeasureTheory.probabilityMeasureCode_injective.eq_iff.symm
  rw [heq]
  exact measurableSet_eq_fun
    (TauCeti.MeasureTheory.measurable_probabilityMeasureCode.comp hF)
    TauCeti.MeasureTheory.measurable_probabilityMeasureCode

end TauCeti
