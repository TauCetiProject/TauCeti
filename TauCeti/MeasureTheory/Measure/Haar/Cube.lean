/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.InnerProductSpace.Cube
-- `TauCeti.MeasureTheory.Integral.Average` and `TauCeti.MeasureTheory.Measure.Haar.Average` are
-- imported privately: they supply `TauCeti.setLAverage_le_div_mul_setLAverage_of_subset` and
-- `TauCeti.addHaar_closedBall_mul_eq_mul_addHaar_ball`, used only in proofs.
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.Average

/-!
# The Haar measure of oriented cubes

For an orthonormal basis `b` of a finite-dimensional real inner product space `E` of dimension
`d`, the open cubes `b.cube c r` (`OrthonormalBasis.cube`) are measurable, and cubes of positive
half-side have finite positive measure (`OrthonormalBasis.measure_cube_lt_top`,
`OrthonormalBasis.measure_cube_pos`). An additive Haar measure scales cubes like balls,
`μ (b.cube c r) = r ^ d μ (b.cube 0 1)` for `r > 0` (`OrthonormalBasis.addHaar_cube`).

Since a cube of half-side `r` contains the open ball of radius `r` about its centre and lies in the
concentric closed ball of radius `√d r`, whose measure is `√d ^ d` times that of the open ball of
radius `r`, the measure of the cube is at most `√d ^ d` times that of its inscribed ball. The
averages over a cube and over a concentric ball therefore bound each other, up to the factor
`√d ^ d`. In positive dimension the cube lies in the open ball of radius `√d r`, which is the ball
used for the average bounding the average over the cube.

## Main declarations

* `OrthonormalBasis.addHaar_cube`: the scaling of the measure of a cube.
* `OrthonormalBasis.addHaar_cube_le_mul_addHaar_ball`: `μ (b.cube c r) ≤ √d ^ d μ (ball c r)`.
* `TauCeti.setLAverage_cube_le_mul_setLAverage_ball`,
  `TauCeti.setLAverage_ball_le_mul_setLAverage_cube`: an average over a cube and an average over a
  concentric ball bound each other, up to the factor `√d ^ d`.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal

namespace OrthonormalBasis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : OrthonormalBasis ι ℝ E) {r : ℝ}

theorem measurableSet_cube [MeasurableSpace E] [OpensMeasurableSpace E] (c : E) (r : ℝ) :
    MeasurableSet (b.cube c r) :=
  (b.isOpen_cube c r).measurableSet

/-- A cube has finite measure for every measure that is finite on compact sets. -/
theorem measure_cube_lt_top [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (c : E) (r : ℝ) : μ (b.cube c r) < ∞ :=
  have := Module.Finite.of_basis b.toBasis
  (measure_mono (b.cube_subset_closedBall c r)).trans_lt measure_closedBall_lt_top

/-- A cube of positive half-side has positive measure for every measure that is positive on
nonempty open sets. -/
theorem measure_cube_pos [MeasurableSpace E] (μ : Measure E) [μ.IsOpenPosMeasure] (c : E)
    (hr : 0 < r) : 0 < μ (b.cube c r) :=
  (measure_ball_pos μ c hr).trans_le (measure_mono (b.ball_subset_cube c r))

section Haar

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- An additive Haar measure scales cubes like balls: a cube of half-side `r > 0` has `r ^ d`
times the measure of the cube of half-side one with the same orientation. -/
theorem addHaar_cube (c : E) (hr : 0 < r) :
    μ (b.cube c r) = ENNReal.ofReal (r ^ finrank ℝ E) * μ (b.cube 0 1) := by
  have := Module.Finite.of_basis b.toBasis
  rw [← measure_preimage_add μ c, preimage_add_cube, b.cube_zero_eq_smul hr, Measure.addHaar_smul,
    abs_of_pos (pow_pos hr _)]

/-- The measure of a cube of half-side `r` is at most `√d ^ d` times the measure of its inscribed
ball of radius `r`, where `d` is the dimension. -/
theorem addHaar_cube_le_mul_addHaar_ball (c : E) (r : ℝ) :
    μ (b.cube c r) ≤ ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * μ (ball c r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [b.cube_eq_empty.2 hr]
  have := Module.Finite.of_basis b.toBasis
  calc μ (b.cube c r) ≤ μ (closedBall c (√(finrank ℝ E) * r)) :=
        measure_mono (b.cube_subset_closedBall c r)
    _ = _ := TauCeti.addHaar_closedBall_mul_eq_mul_addHaar_ball c (Real.sqrt_nonneg _) hr

end Haar

end OrthonormalBasis

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **An average over a cube is at most `√d ^ d` times the average over the concentric ball of
radius `√d` times its half-side**, for an additive Haar measure on a space of positive dimension
`d`. -/
theorem setLAverage_cube_le_mul_setLAverage_ball [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) (g : E → ℝ≥0∞) (c : E) (r : ℝ) :
    ⨍⁻ z in b.cube c r, g z ∂μ ≤ ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E *
      ⨍⁻ z in ball c (√(finrank ℝ E) * r), g z ∂μ := by
  have := Module.Finite.of_basis b.toBasis
  rcases le_or_gt r 0 with hr | hr
  · simp [b.cube_eq_empty.2 hr]
  calc ⨍⁻ z in b.cube c r, g z ∂μ
      ≤ μ (ball c (√(finrank ℝ E) * r)) / μ (b.cube c r) *
          ⨍⁻ z in ball c (√(finrank ℝ E) * r), g z ∂μ :=
        setLAverage_le_div_mul_setLAverage_of_subset (b.cube_subset_ball c r)
          measure_ball_lt_top.ne
    _ ≤ μ (closedBall c (√(finrank ℝ E) * r)) / μ (ball c r) *
          ⨍⁻ z in ball c (√(finrank ℝ E) * r), g z ∂μ := by
        gcongr
        · exact ball_subset_closedBall
        · exact b.ball_subset_cube c r
    _ = _ := by
        rw [addHaar_closedBall_mul_eq_mul_addHaar_ball c (Real.sqrt_nonneg _) hr,
          ENNReal.mul_div_cancel_right (measure_ball_pos μ c hr).ne' measure_ball_lt_top.ne]

/-- **An average over a ball is at most `√d ^ d` times the average over a concentric cube of
half-side equal to its radius**, in any orientation, for an additive Haar measure on a space of
dimension `d`. -/
theorem setLAverage_ball_le_mul_setLAverage_cube (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : OrthonormalBasis ι ℝ E) (g : E → ℝ≥0∞) (c : E) (r : ℝ) :
    ⨍⁻ z in ball c r, g z ∂μ ≤
      ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * ⨍⁻ z in b.cube c r, g z ∂μ := by
  calc ⨍⁻ z in ball c r, g z ∂μ ≤ μ (b.cube c r) / μ (ball c r) * ⨍⁻ z in b.cube c r, g z ∂μ :=
        setLAverage_le_div_mul_setLAverage_of_subset (b.ball_subset_cube c r)
          (b.measure_cube_lt_top (μ := μ) c r).ne
    _ ≤ _ := by
        gcongr
        exact ENNReal.div_le_of_le_mul (b.addHaar_cube_le_mul_addHaar_ball μ c r)

end TauCeti
