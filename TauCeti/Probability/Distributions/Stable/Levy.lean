/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.Stable.Sum
public import TauCeti.Probability.Distributions.Levy.CharFun
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Lévy specializations of scalar stable laws

The fully right-skewed stable law of shape one half and positive scale `s` is the Lévy law
with location `m - s` and scale `s` (`stableMeasure_one_half_one`). The location correction is
required by Nolan's `S₀` convention: `m - s` is the location in his `S₁` convention
(`stableS1Location_one_half_one`), and the centering constants in the stability relation are
`(n - n²) (m - s)` (`stableCentering_one_half_one`). The two densities agree at every point, since
both are continuous (`stablePDFReal_one_half_one`). Full left skewness gives the reflection of a
Lévy law with location `-m - s` (`stableMeasure_one_half_neg_one`), with the corresponding `S₁`
location, centering constants and densities. The identities connect the stable
characteristic-function construction with the inverse-gamma construction of the Lévy law.

## References

* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer,
  2020, chapter 1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Probability

private theorem tan_pi_mul_two_inv_div_two : tan (π * 2⁻¹ / 2) = 1 := by
  convert tan_pi_div_four using 1; congr 1; ring

private theorem stableCharacteristicExponent_one_half_one (u : ℝ) :
    stableCharacteristicExponent 2⁻¹ 1 u =
      -Complex.sqrt (-2 * Complex.I * u) - (u : ℂ) * Complex.I := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hnorm : ‖-2 * Complex.I * (u : ℂ)‖ = 2 * |u| := by
    simp
  have hre : (-2 * Complex.I * (u : ℂ)).re = 0 := by simp
  have him : (-2 * Complex.I * (u : ℂ)).im = -2 * u := by simp
  have hdiv : 2 * |u| / 2 = |u| := by ring
  rw [stableCharacteristicExponent_of_ne_one_of_ne_zero (by norm_num) 1 hu]
  simp only [tan_pi_mul_two_inv_div_two, one_mul]
  rw [← one_div (2 : ℝ), ← sqrt_eq_rpow]
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [hnorm, hre, him, add_zero, sub_zero, hdiv]
  rcases hu.lt_or_gt with hu | hu
  · rw [sign_of_neg hu, ite_eq_left (by linarith : 0 ≤ -2 * u)]
    push_cast
    ring
  · rw [sign_of_pos hu, ite_eq_right (by linarith : ¬0 ≤ -2 * u)]
    push_cast
    ring

/-- The `S₁` location of the fully right-skewed stable law of shape one half is `m - s`, the
location of the Lévy law. -/
@[simp]
theorem stableS1Location_one_half_one (s : ℝ≥0) (m : ℝ) :
    stableS1Location 2⁻¹ 1 s m = m - s := by
  rw [stableS1Location_of_ne_one (by norm_num), tan_pi_mul_two_inv_div_two, one_mul, mul_one]

/-- The centering constants of the fully right-skewed stable law of shape one half. They vanish for
`m = s`, that is, for the Lévy laws with location `0`. -/
@[simp]
theorem stableCentering_one_half_one (s : ℝ≥0) (m : ℝ) (n : ℕ) :
    stableCentering 2⁻¹ 1 s m n = (n - (n : ℝ) ^ 2) * (m - s) := by
  rw [stableCentering_of_ne_one (by norm_num), stableS1Location_one_half_one, inv_inv, rpow_two]

/-- The `S₁` location of the fully left-skewed stable law of shape one half is `m + s`, the
reflection of the location `-m - s` of the Lévy law. -/
@[simp]
theorem stableS1Location_one_half_neg_one (s : ℝ≥0) (m : ℝ) :
    stableS1Location 2⁻¹ (-1) s m = m + s := by
  rw [stableS1Location_of_ne_one (by norm_num), tan_pi_mul_two_inv_div_two]
  ring

/-- The centering constants of the fully left-skewed stable law of shape one half. They vanish for
`m = -s`, that is, for the reflected Lévy laws with location `0`. -/
@[simp]
theorem stableCentering_one_half_neg_one (s : ℝ≥0) (m : ℝ) (n : ℕ) :
    stableCentering 2⁻¹ (-1) s m n = (n - (n : ℝ) ^ 2) * (m + s) := by
  rw [stableCentering_of_ne_one (by norm_num), stableS1Location_one_half_neg_one, inv_inv, rpow_two]

/-- A fully right-skewed stable law of shape one half is a Lévy law. Its location is
`m - s`, rather than `m`, in Nolan's `S₀` convention. -/
@[simp]
theorem stableMeasure_one_half_one {s : ℝ≥0} (hs : 0 < s) (m : ℝ) :
    stableMeasure 2⁻¹ 1 s m = levyMeasure (m - s) s := by
  let _ := isProbabilityMeasure_levyMeasure (NNReal.coe_pos.mpr hs) (m - s)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stableMeasure (by norm_num) (by norm_num),
    charFun_levyMeasure (NNReal.coe_pos.mpr hs), stableCharacteristicExponent_one_half_one]
  congr 1
  push_cast
  ring_nf

/-- The density of the fully right-skewed stable law of shape one half is the Lévy density. At scale
zero both densities vanish. -/
@[simp]
theorem stablePDFReal_one_half_one (s : ℝ≥0) (m x : ℝ) :
    stablePDFReal 2⁻¹ 1 s m x = levyPDFReal (m - s) s x := by
  rcases eq_zero_or_pos s with rfl | hs
  · rw [stablePDFReal_zero_scale, NNReal.coe_zero, levyPDFReal_of_nonpos le_rfl]
  -- Both densities are continuous and present the same law.
  refine congrFun (MeasureTheory.continuous_eq_of_withDensity_ofReal_eq (ν := volume)
    (continuous_stablePDFReal _ _ _ _) (continuous_levyPDFReal _ _)
    (stablePDFReal_nonneg _ _ _ _) (levyPDFReal_nonneg _ _) ?_) x
  rw [← stableMeasure_eq_withDensity_ofReal _ _ hs, stableMeasure_one_half_one hs,
    levyMeasure_eq_withDensity]
  exact congrArg _ (funext fun y ↦ levyPDF_eq_ofReal _ _ y)

/-- The `ℝ≥0∞`-valued density of the fully right-skewed stable law of shape one half is the Lévy
density. At scale zero both densities vanish. -/
@[simp]
theorem stablePDF_one_half_one (s : ℝ≥0) (m x : ℝ) :
    stablePDF 2⁻¹ 1 s m x = levyPDF (m - s) s x := by
  rw [stablePDF_eq_ofReal, stablePDFReal_one_half_one, levyPDF_eq_ofReal]

/-- The density of the fully left-skewed stable law of shape one half is a reflected Lévy density.
At scale zero both densities vanish. -/
@[simp]
theorem stablePDFReal_one_half_neg_one (s : ℝ≥0) (m x : ℝ) :
    stablePDFReal 2⁻¹ (-1) s m x = levyPDFReal (-m - s) s (-x) := by
  rw [stablePDFReal_neg_skew, stablePDFReal_one_half_one]

/-- The `ℝ≥0∞`-valued density of the fully left-skewed stable law of shape one half is a reflected
Lévy density. At scale zero both densities vanish. -/
@[simp]
theorem stablePDF_one_half_neg_one (s : ℝ≥0) (m x : ℝ) :
    stablePDF 2⁻¹ (-1) s m x = levyPDF (-m - s) s (-x) := by
  rw [stablePDF_eq_ofReal, stablePDFReal_one_half_neg_one, levyPDF_eq_ofReal]

/-- A fully left-skewed stable law of shape one half is the reflection of a Lévy law. -/
@[simp]
theorem stableMeasure_one_half_neg_one {s : ℝ≥0} (hs : 0 < s) (m : ℝ) :
    stableMeasure 2⁻¹ (-1) s m = (levyMeasure (-m - s) s).map Neg.neg := by
  let _ := isProbabilityMeasure_levyMeasure (NNReal.coe_pos.mpr hs) (-m - s)
  apply Measure.ext_of_charFun
  funext t
  have hmap : charFun ((levyMeasure (-m - s) s).map Neg.neg) t =
      charFun (levyMeasure (-m - s) s) (-t) := by
    simpa only [neg_one_mul] using
      (charFun_map_mul (μ := levyMeasure (-m - s) s) (-1) t)
  rw [hmap, charFun_levyMeasure (NNReal.coe_pos.mpr hs),
    charFun_stableMeasure (by norm_num) (by norm_num),
    stableCharacteristicExponent_neg_skew, stableCharacteristicExponent_one_half_one]
  congr 1
  push_cast
  ring_nf

end TauCeti.Probability
