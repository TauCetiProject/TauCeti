/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Power integrals for the unit interval with its volume measure
-/

public section

open MeasureTheory
open scoped unitInterval

namespace unitInterval

/-- The integral of a shifted natural power over the unit interval. -/
theorem integral_sub_pow (c : ℝ) (n : ℕ) :
    (∫ x : I, ((x : ℝ) - c) ^ n) = ((1 - c) ^ (n + 1) - (-c) ^ (n + 1)) / (n + 1) := by
  rw [unitInterval.measurePreserving_subtypeVal.integral_comp
    unitInterval.measurableEmbedding_subtypeVal (fun x ↦ (x - c) ^ n),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ n) c,
    integral_pow]
  simp

/-- The integral of the `n`th power of a uniform coordinate is `1 / (n + 1)`. -/
theorem integral_pow_coe (n : ℕ) :
    (∫ x : I, (x : ℝ) ^ n) = 1 / (n + 1) := by
  simpa using integral_sub_pow 0 n


end unitInterval
