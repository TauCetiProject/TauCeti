/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Count

/-!
# The fair bit probability space

This file defines `TauCeti.Examples.fairBit`, the uniform probability measure on `Bool`, together
with its singleton measure formula, probability-measure instance, and the fact that `Bool.not`
preserves it (`TauCeti.Examples.measurePreserving_not_fairBit`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Examples

/-- The fair bit: the uniform probability on `Bool`. -/
noncomputable abbrev fairBit : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

/-- Each singleton `{b}` has real measure `1 / 2` under `fairBit`. -/
theorem fairBit_real_singleton (b : Bool) : fairBit.real {b} = 1 / 2 := by
  simp [Measure.real]

instance instIsProbabilityMeasureFairBit : IsProbabilityMeasure fairBit :=
  ⟨by
    rw [smul_apply, Measure.count_univ]
    simp [ENNReal.inv_mul_cancel]⟩

/-- The two-point flip preserves the fair bit. -/
theorem measurePreserving_not_fairBit : MeasurePreserving not fairBit fairBit := by
  refine ⟨measurable_of_finite _, Measure.ext_iff_singleton.mpr fun b ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
  cases b <;> simp [Set.preimage]

end TauCeti.Examples
