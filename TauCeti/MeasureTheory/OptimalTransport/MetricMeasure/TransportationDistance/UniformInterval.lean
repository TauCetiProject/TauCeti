/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.TransportationDistance
public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Affine
import TauCeti.Analysis.Normed.Affine.Isometry.Basic

/-!
# Sturm distance from a reflection-invariant law to a point

The distance to a point measures the spread of a probability space. For a real law invariant
under reflection about a center, its distance to a point is the centered extended Lᵖ seminorm,
for every exponent at least one. At exponent two this gives an exact normalization benchmark
for uniform intervals.

See K.-T. Sturm, *On the geometry of metric measure spaces I*, Lemma 3.5(i), for the
distance-to-a-point characterization by metric variance.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

/-- A real probability law invariant under reflection about `c` has Sturm distance to a
singleton equal to its extended Lᵖ seminorm of the distance from `c`, for `1 ≤ p`. -/
theorem sturmEDist_dirac_unit_of_measurePreserving_reflection {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ}
    (hR : MeasurePreserving (fun x ↦ 2 * c - x) μ μ) :
    sturmEDist p μ (dirac ()) = eLpNorm (fun x ↦ edist c x) p μ := by
  apply le_antisymm
  · simpa using sturmEDist_le_eLpNorm_add_eLpNorm hp c () μ (dirac ())
  rw [sturmEDist_comm]
  apply le_sturmEDist
  intro f hf π hπ
  let g : ℝ → ℝ≥0∞ := fun x ↦ f () x
  let R : ℝ → ℝ := fun x ↦ 2 * c - x
  let d : ℝ → ℝ≥0∞ := fun x ↦ edist c x
  have hg : AEStronglyMeasurable g μ :=
    (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hd : AEStronglyMeasurable d μ := (continuous_const.edist continuous_id).aestronglyMeasurable
  have hnorm : eLpNorm (g ∘ R) p μ = eLpNorm g p μ := eLpNorm_comp_measurePreserving hg hR
  rw [hπ.eLpNorm_dirac_left hf.continuous.aestronglyMeasurable]
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
  calc
    2 * eLpNorm d p μ = eLpNorm (fun x ↦ 2 * d x) p μ := (eLpNorm_const_mul_ennreal hd).symm
    _ ≤ eLpNorm (g + g ∘ R) p μ := by
      apply eLpNorm_mono_eNorm (hd.aemeasurable.const_mul (2 : ℝ≥0∞)).aestronglyMeasurable
      intro x
      simp only [eNorm_eq_self, Pi.add_apply, Function.comp_apply, d, g, R]
      have h := AffineIsometryEquiv.edist_pointReflection_self_real c x
      rw [AffineIsometryEquiv.pointReflection_apply] at h
      simp only [vsub_eq_sub, vadd_eq_add] at h
      rw [← h, two_mul, add_sub_right_comm]
      simpa only [add_comm] using hf.edist_right_le () (c - x + c) x
    _ ≤ eLpNorm g p μ + eLpNorm (g ∘ R) p μ := eLpNorm_add_le hp
    _ = 2 * eLpNorm g p μ := by rw [hnorm, two_mul]

/-- The L² Sturm distance from a nondegenerate uniform interval to a point is its standard
deviation, the interval length divided by the square root of twelve. -/
theorem sturmEDist_two_uniformMeasure_dirac_unit {a b : ℝ} (hab : a < b) :
    sturmEDist 2 (uniformMeasure a b) (dirac ()) =
      (ENNReal.ofReal ((b - a) ^ 2 / 12)) ^ (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  have hR := measurePreserving_reflection_uniformMeasure a b
  rw [sturmEDist_dirac_unit_of_measurePreserving_reflection (c := (a + b) / 2) (by norm_num)
    (by simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hR),
    ← eLpNorm_edist_midpoint_two_uniformMeasure_sq hab.le, ← ENNReal.rpow_natCast_mul]
  norm_num

/-- The L² Sturm distance from the uniform probability on the unit interval to the one-point
probability is the square root of one twelfth. -/
@[simp] theorem sturmEDist_two_uniformMeasure_zero_one_dirac_unit :
    sturmEDist 2 (uniformMeasure 0 1) (dirac ()) = (1 / 12 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
  simpa [ENNReal.ofReal_div_of_pos] using sturmEDist_two_uniformMeasure_dirac_unit zero_lt_one

end TauCeti
