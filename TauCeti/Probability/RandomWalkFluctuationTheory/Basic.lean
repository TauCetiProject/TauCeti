/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# The fair-sign law on the integers

The step law `signLaw` for the simple symmetric random walk assigns half the mass
to each of `1` and `-1`. Its image in the reals is the existing `rademacherMeasure`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- The fair-sign law on `ℤ`, given by half the sum of the Dirac measures at `1` and `-1`. -/
noncomputable def signLaw : Measure ℤ :=
  (1 / 2 : ℝ≥0) • (Measure.dirac 1 + Measure.dirac (-1))

/-- The mass of a set under `signLaw` is half the number of signs it contains. -/
@[simp] theorem signLaw_apply {s : Set ℤ} :
    signLaw s = (2 : ℝ≥0∞)⁻¹ * (s.indicator 1 (1 : ℤ) + s.indicator 1 (-1)) := by
  rw [signLaw]
  simp only [Measure.coe_nnreal_smul_apply, add_apply, Measure.dirac_apply]
  norm_num

/-- The integer fair-sign law has total mass `1`. -/
instance isProbabilityMeasure_signLaw : IsProbabilityMeasure signLaw := by
  constructor
  rw [signLaw_apply]
  norm_num [ENNReal.inv_mul_cancel]

/-- Casting the integer fair-sign law to `ℝ` gives the Rademacher law. -/
@[simp] theorem map_intCast_signLaw : signLaw.map (Int.cast : ℤ → ℝ) = rademacherMeasure := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  rw [signLaw, Measure.map_smul _ hcast.aemeasurable, Measure.map_add _ _ hcast]
  rw [Measure.map_dirac' hcast, Measure.map_dirac' hcast]
  push_cast
  rw [smul_add, rademacherMeasure_eq]
  exact add_comm _ _

end TauCeti.Probability
