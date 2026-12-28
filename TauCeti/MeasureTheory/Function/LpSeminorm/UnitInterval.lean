/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Functions with values in the unit interval are in every `Lᵖ`

An almost everywhere measurable function with values in `[0, 1]`, such as a random success
probability, is bounded, so as a real function it is in `Lᵖ(μ)` for every exponent `p` and every
finite measure `μ`.

## Main statements

* `AEMeasurable.memLp_coe_unitInterval`: the statement above.
-/

public section

open MeasureTheory
open scoped ENNReal unitInterval

/-- An almost everywhere measurable function with values in `[0, 1]` is, as a real function, in
`Lᵖ(μ)` for every exponent `p` and every finite measure `μ`. -/
theorem AEMeasurable.memLp_coe_unitInterval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {q : Ω → I} (hq : AEMeasurable q μ) {p : ℝ≥0∞} :
    MemLp (fun ω ↦ (q ω : ℝ)) p μ :=
  memLp_of_bounded (ae_of_all _ fun ω ↦ (q ω).property)
    (measurable_subtypeVal.comp_aemeasurable hq).aestronglyMeasurable p
