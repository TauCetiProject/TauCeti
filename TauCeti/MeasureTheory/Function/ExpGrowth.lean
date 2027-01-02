/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability of upper exponential growth
-/

public section

open MeasureTheory
open scoped ENNReal

/-- The upper exponential growth rate of a sequence of almost everywhere measurable functions
is almost everywhere measurable. -/
theorem AEMeasurable.expGrowthSup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : ℕ → Ω → ℝ≥0∞} (hu : ∀ n, AEMeasurable (u n) μ) :
    AEMeasurable (fun x ↦ ExpGrowth.expGrowthSup fun n ↦ u n x) μ := by
  simp only [ExpGrowth.expGrowthSup]
  refine .limsup fun n ↦ ?_
  exact (EReal.monotone_div_right_of_nonneg (by positivity)).measurable.comp_aemeasurable
    (ENNReal.log_monotone.measurable.comp_aemeasurable (hu n))
