/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.EssSup.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Essential supremum norms on the support of a law

A continuous observable of a random variable has essential supremum norm equal to the
supremum of its extended norm on the support of the variable's law, when that support is conull.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace Continuous

/-- The essential supremum norm of a continuous observable of an almost everywhere measurable
random variable is its supremum on the support of the law, provided that support is conull. -/
theorem eLpNorm_comp_top_eq_iSup_support
    {Ω Y E : Type*} [MeasurableSpace Ω] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [TopologicalSpace E] [PseudoMetrizableSpace E]
    [ContinuousENorm E] [SecondCountableTopologyEither Y E]
    {μ : Measure Ω} {R : Ω → Y} {S : Y → E}
    (hS : Continuous S) (hR : AEMeasurable R μ) (hμ : (μ.map R).support ∈ ae (μ.map R)) :
    eLpNorm (S ∘ R) ∞ μ = ⨆ y ∈ (μ.map R).support, ‖S y‖ₑ := by
  rw [← eLpNorm_map_measure hS.aestronglyMeasurable hR,
    eLpNorm_exponent_top hS.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  exact TauCeti.essSup_eq_iSup_support _ hS.eNorm.lowerSemicontinuous hμ

end Continuous
