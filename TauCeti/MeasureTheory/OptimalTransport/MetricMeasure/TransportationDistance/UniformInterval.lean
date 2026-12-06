/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.TransportationDistance.Point
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Probability.Distributions.Uniform.Moments
import TauCeti.Probability.Distributions.Uniform.Affine

/-!
# Quadratic Sturm distance from a uniform interval to a point

Reflecting the interval around its midpoint gives the exact distance to a singleton:
its length divided by the square root of twelve.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

/-- The L² Sturm distance from a nondegenerate uniform interval to a point is its standard
deviation, the interval length divided by the square root of twelve. -/
theorem sturmEDist_two_uniformMeasure_dirac_unit {a b : ℝ} (hab : a < b) :
    sturmEDist 2 (uniformMeasure a b) (dirac ()) =
      (ENNReal.ofReal ((b - a) ^ 2 / 12)) ^ (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  have hR := measurePreserving_add_sub_uniformMeasure a b
  have hreflect (c : ℝ) : ⇑(AffineIsometryEquiv.pointReflection ℝ c) = fun x ↦ 2 * c - x := by
    funext x
    rw [AffineIsometryEquiv.pointReflection_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    ring
  rw [sturmEDist_dirac_unit_of_measurePreserving_pointReflection (c := (a + b) / 2) (by norm_num)
    (by simpa only [hreflect, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hR),
    ← eLpNorm_edist_add_div_two_two_uniformMeasure_sq hab.le, ← ENNReal.rpow_natCast_mul]
  norm_num

/-- The L² Sturm distance from the uniform probability on the unit interval to the one-point
probability is the square root of one twelfth. -/
@[simp] theorem sturmEDist_two_uniformMeasure_zero_one_dirac_unit :
    sturmEDist 2 (uniformMeasure 0 1) (dirac ()) = (1 / 12 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
  simpa [ENNReal.ofReal_div_of_pos] using sturmEDist_two_uniformMeasure_dirac_unit zero_lt_one

/-- The canonical probability measure on the metric space $[0,1]$ is at L² Sturm distance
$1/\sqrt{12}$ from the one-point probability space. -/
@[simp] theorem sturmEDist_two_volume_unitInterval_dirac_unit :
    sturmEDist 2 (volume : Measure unitInterval) (dirac ()) =
      (1 / 12 : ENNReal) ^ (1 / 2 : ℝ) := by
  have hm : (volume : Measure unitInterval).map Subtype.val = uniformMeasure 0 1 := by
    rw [unitInterval.measurePreserving_subtypeVal.map_eq, uniformMeasure_zero_one_eq_restrict_Ioc,
      restrict_Ioc_eq_restrict_Icc]
  rw [← sturmEDist_map_left (T := (Subtype.val : unitInterval → ℝ))
    (by norm_num : 1 ≤ (2 : ENNReal))
    isometry_subtypeVal measurable_subtypeVal.aemeasurable, hm]
  exact sturmEDist_two_uniformMeasure_zero_one_dirac_unit

end TauCeti


