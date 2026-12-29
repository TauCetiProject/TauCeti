/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integrals of Haar measures of balls

For a finite-dimensional real normed space, the measure of a ball of half a positive radius
scales as the dimension-th power of the radius. The same identity holds when integrated over
a set of positive radii.

* `MeasureTheory.Measure.setLIntegral_measure_ball_half`: the integral scaling identity.
* `MeasureTheory.Measure.half_pow_mul_measure_ball_one_mul_ofReal_pow_le_measure_univ`:
  the scaled expression is bounded by the total measure, including dimension zero.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a Haar measure `m` in dimension `d`, the balls of radius `ρ / 2` about the origin,
integrated over a set of radii `ρ > 0`, give `2⁻ᵈ m (ball 0 1)` times the integral of `ρ ^ d`. -/
theorem setLIntegral_measure_ball_half (m : Measure E) [m.IsAddHaarMeasure] (ν : Measure ℝ)
    {s : Set ℝ} (hpos : ∀ ρ ∈ s, 0 < ρ) :
    ∫⁻ ρ in s, m (ball 0 (ρ / 2)) ∂ν =
      2⁻¹ ^ finrank ℝ E * m (ball 0 1) * ∫⁻ ρ in s, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν := by
  rw [← lintegral_const_mul _ (by fun_prop)]
  have hae : ∀ᵐ ρ ∂ν.restrict s, 0 < ρ :=
    (ae_restrict_iff measurableSet_Ioi).2 (ae_of_all _ hpos)
  refine lintegral_congr_ae (hae.mono fun ρ hρ0 ↦ ?_)
  beta_reduce
  rw [addHaar_ball_of_pos m 0 (half_pos hρ0), ENNReal.ofReal_pow (by positivity), div_eq_inv_mul,
    ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]
  ring

/-- The dimension-scaled ball measure is bounded by the total Haar measure, even in
dimension zero and for nonpositive radii. -/
theorem half_pow_mul_measure_ball_one_mul_ofReal_pow_le_measure_univ
    (m : Measure E) [m.IsAddHaarMeasure] (ρ : ℝ) :
    2⁻¹ ^ finrank ℝ E * m (ball 0 1) * ENNReal.ofReal ρ ^ finrank ℝ E ≤ m univ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simpa [Module.finrank_zero_of_subsingleton] using
      (measure_mono (μ := m) (subset_univ (ball (0 : E) 1)))
  · rw [measure_univ_of_isAddLeftInvariant m]
    exact le_top

end MeasureTheory.Measure
