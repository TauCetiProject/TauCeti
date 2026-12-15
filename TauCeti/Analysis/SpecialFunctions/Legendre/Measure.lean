/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Legendre measure

The Legendre polynomials are orthogonal for Lebesgue measure on `[-1, 1]`, here named
`TauCeti.legendreMeasure`. It is finite, carried by `[-1, 1]`, and integration against it is the
interval integral `∫ t in (-1)..1, f t`.

## Main definitions

* `TauCeti.legendreMeasure`: Lebesgue measure restricted to `[-1, 1]`.

## Main results

* `TauCeti.ae_mem_Icc_legendreMeasure`: almost every point lies in `[-1, 1]`.
* `TauCeti.integral_legendreMeasure`: integration against the measure is the interval integral.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

/-- Lebesgue measure on `[-1, 1]`, the orthogonality measure of the Legendre polynomials. -/
def legendreMeasure : Measure ℝ := volume.restrict (Icc (-1) 1)

/-- The defining formula of `TauCeti.legendreMeasure`. -/
theorem legendreMeasure_def : legendreMeasure = volume.restrict (Icc (-1) 1) := (rfl)

instance : IsFiniteMeasure legendreMeasure := by
  rw [legendreMeasure_def]
  exact isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

/-- `legendreMeasure` is carried by `[-1, 1]`. -/
theorem ae_mem_Icc_legendreMeasure : ∀ᵐ t ∂legendreMeasure, t ∈ Icc (-1 : ℝ) 1 := by
  rw [legendreMeasure_def]
  exact ae_restrict_mem measurableSet_Icc

/-- Integration against `legendreMeasure` is the interval integral over `[-1, 1]`. -/
theorem integral_legendreMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ t, f t ∂legendreMeasure = ∫ t in (-1 : ℝ)..1, f t := by
  rw [legendreMeasure_def, intervalIntegral.integral_of_le (by norm_num),
    integral_Icc_eq_integral_Ioc]

end TauCeti
