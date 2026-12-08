/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Exponent

/-!
# Scaling a Lévy–Khintchine triplet

For `c : ℝ≥0` and a triplet `T = (b, σ², ν)`, the triplet `c • T = (c b, c σ², c ν)` is again a
triplet: `c ν` has no atom at `0`, and `∫ min 1 x² d(c ν) = c ∫ min 1 x² dν` is finite. Its
Lévy–Khintchine exponent is `c ψ`, where `ψ` is the exponent of `T`, by linearity of the
integral. This is the triplet of the law at time `c` of a Lévy process whose law at time `1` has
triplet `T`.

## Main definitions

* `TauCeti.LevyTriplet.instMulAction`: the action of `ℝ≥0` on triplets.

## Main results

* `TauCeti.LevyTriplet.exponent_smul`: the exponent of `c • T` is `c` times the exponent of `T`.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ENNReal NNReal

namespace TauCeti.LevyTriplet

/-- The triplet `c • T = (c b, c σ², c ν)` of a nonnegative multiple. -/
instance : SMul ℝ≥0 LevyTriplet where
  smul c T :=
    { drift := c * T.drift
      gaussVar := c * T.gaussVar
      levyMeasure := c • T.levyMeasure
      measure_zero := by simp [T.measure_zero]
      lintegral_min_lt_top := by
        rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top T.lintegral_min_lt_top }

variable (c : ℝ≥0) (T : LevyTriplet)

/-- The drift of `c • T` is `c` times the drift of `T`. -/
@[simp]
theorem smul_drift : (c • T).drift = c * T.drift :=
  (rfl)

/-- The Gaussian variance of `c • T` is `c` times the Gaussian variance of `T`. -/
@[simp]
theorem smul_gaussVar : (c • T).gaussVar = c * T.gaussVar :=
  (rfl)

/-- The Lévy measure of `c • T` is `c` times the Lévy measure of `T`. -/
@[simp]
theorem smul_levyMeasure : (c • T).levyMeasure = c • T.levyMeasure :=
  (rfl)

/-- Nonnegative reals act on triplets componentwise. -/
instance instMulAction : MulAction ℝ≥0 LevyTriplet where
  one_smul T := by ext <;> simp
  mul_smul c d T := by ext <;> simp [mul_assoc, mul_smul]

/-- **The exponent of a scaled triplet.** The Lévy–Khintchine exponent of `c • T` is `c` times
the exponent of `T`. -/
@[simp]
theorem exponent_smul (u : ℝ) : (c • T).exponent u = c * T.exponent u := by
  simp only [exponent_def, smul_drift, smul_gaussVar, smul_levyMeasure,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  push_cast
  ring

end TauCeti.LevyTriplet
