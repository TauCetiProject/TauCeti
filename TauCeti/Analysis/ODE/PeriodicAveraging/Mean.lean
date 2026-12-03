/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage

/-!
# The mean over a period

`PeriodicAveraging.mean` specializes Mathlib's normalized interval average to the interval
from zero to a period. `PeriodicAveraging.mean_eq_smul_integral` gives its Bochner integral
formula, and `PeriodicAveraging.mean_const` computes the mean of a constant.
-/

public section

namespace TauCeti.PeriodicAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean of `f` over one period `P`, taken as the normalized average from `0` to `P`.
The definition does not require `f` to be periodic. -/
noncomputable def mean (P : ℝ) (f : ℝ → E) : E :=
  ⨍ t in (0 : ℝ)..P, f t

@[simp]
theorem mean_def (P : ℝ) (f : ℝ → E) : mean P f = ⨍ t in (0 : ℝ)..P, f t := by
  rfl

/-- The mean over `P` is the oriented Bochner interval integral scaled by `P⁻¹`. -/
theorem mean_eq_smul_integral (P : ℝ) (f : ℝ → E) : mean P f = P⁻¹ • ∫ t in 0..P, f t := by
  rw [mean_def, interval_average_eq, sub_zero]

/-- The mean of a constant `c` over a nonzero period in a real Banach space is `c`. -/
theorem mean_const [CompleteSpace E] {P : ℝ} (hP : P ≠ 0) (c : E) : mean P (fun _ => c) = c := by
  have hconst : (∫ _ in 0..P, c) = P • c := by
    rw [intervalIntegral.integral_const, sub_zero]
  rw [mean_eq_smul_integral, hconst, smul_smul, inv_mul_cancel₀ hP, one_smul]

end TauCeti.PeriodicAveraging
