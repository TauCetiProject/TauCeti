/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.OfDigits
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lebesgue measure of digit cylinders
-/

public section
open Set MeasureTheory
namespace TauCeti.NormalDigits

variable {b k : ℕ}

/-- A finite word determines a measurable half-open interval. -/
theorem measurableSet_cylinder (w : Fin k → Fin b) : MeasurableSet (cylinder w) := by
  rw [cylinder_def]
  exact measurableSet_Ico

/-- Each length-k digit cylinder has length the reciprocal of the k-th power of the base. -/
theorem volume_real_cylinder (w : Fin k → Fin b) :
    volume.real (cylinder w) = ((b : ℝ) ^ k)⁻¹ := by
  rw [cylinder_def, Real.volume_real_Ico_of_le (by simp)]
  abel

end TauCeti.NormalDigits
