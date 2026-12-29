/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Levy.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# The Gaussian construction of the Lévy distribution

If `Z` is a standard Gaussian variable, then `m + c / Z ^ 2` has the Lévy law with location `m`
and scale `c > 0`. The square `Z ^ 2` is chi-squared with one degree of freedom, that is, Gamma
with shape and rate `1 / 2` (`gaussianReal_map_sq`), so `1 / Z ^ 2` is inverse-gamma with shape
and scale `1 / 2`, which is the standard Lévy law; positive affine transport then gives the
general case. The value of `c / Z ^ 2` at `Z = 0` is irrelevant, since that event is null.

The densities are related accordingly: `levyPDFReal_zero_inv_eq_rpow_mul_gaussianPDFReal` writes the
Lévy density of location `0` through a centred normal density, and `levyPDFReal_zero_inv_div_sq` is
the same identity at a point of the form `x / y ^ 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti

namespace Probability

variable {m c : ℝ}

/-- **The Gaussian construction of the Lévy law.** If `Z` is standard Gaussian and `c > 0`, then
`m + c / Z ^ 2` has the Lévy law with location `m` and scale `c`. -/
theorem gaussianReal_map_add_div_sq (hc : 0 < c) (m : ℝ) :
    (gaussianReal 0 1).map (fun z ↦ m + c / z ^ 2) = levyMeasure m c := by
  have hfun : (fun z : ℝ ↦ m + c / z ^ 2) =
      (fun x ↦ m + c * x) ∘ Inv.inv ∘ fun z : ℝ ↦ z ^ 2 := by
    funext z
    simp [div_eq_mul_inv]
  have hstd : (chiSquaredMeasure 1).map Inv.inv = levyMeasure 0 1 := by
    rw [chiSquaredMeasure_eq_gammaMeasure one_pos, levyMeasure_zero_left,
      inverseGammaMeasure_of_pos one_half_pos one_half_pos]
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map measurable_inv (by fun_prop), gaussianReal_map_sq, hstd,
    ← levyMeasure_eq_map_affine_levyMeasure_zero_one hc]

/-- The Lévy density of location `0` and scale `v⁻¹` at `x > 0` is `x ^ (-3 / 2)` times the density
of the centred normal law of variance `v` at `x ^ (-1 / 2)`: for `v > 0` this Lévy law is the law of
`Z⁻²`, for `Z` normal of variance `v`. For `v = 0` both sides are `0`, and so they are for `x ≤ 0`,
by the convention `x ^ (-3 / 2) = 0` of the real power. -/
theorem levyPDFReal_zero_inv_eq_rpow_mul_gaussianPDFReal (v : ℝ≥0) (x : ℝ) :
    levyPDFReal 0 (v : ℝ)⁻¹ x = x ^ (-(3 / 2 : ℝ)) * gaussianPDFReal 0 v (√x)⁻¹ := by
  rcases le_or_gt x 0 with hx | hx
  · have h : x ^ (-(3 / 2 : ℝ)) = 0 := by
      rcases hx.eq_or_lt with rfl | hx
      · exact Real.zero_rpow (by norm_num)
      · rw [Real.rpow_def_of_neg hx, Real.cos_eq_zero_iff.2 ⟨-2, by push_cast; ring⟩, mul_zero]
    rw [levyPDFReal_of_le hx, h, zero_mul]
  have hg : gaussianPDFReal 0 v (√x)⁻¹ =
      √((v : ℝ)⁻¹ / (2 * Real.pi)) * Real.exp (-(v : ℝ)⁻¹ / (2 * x)) := by
    rw [gaussianPDFReal, sub_zero, inv_pow, Real.sq_sqrt hx.le, inv_div_left, Real.sqrt_inv]
    congr 2
    ring
  rw [levyPDFReal_of_lt hx, hg, sub_zero]
  ring

/-- For `y ≥ 0`, the Lévy density of location `0` and scale `v⁻¹` at `x / y ^ 2` is `w ^ 3` times
the density of the centred normal law of variance `v` at `w = y / √x`. For `v = 0`, for `y = 0` and
for `x ≤ 0` both sides are `0`. -/
theorem levyPDFReal_zero_inv_div_sq (v : ℝ≥0) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    levyPDFReal 0 (v : ℝ)⁻¹ (x / y ^ 2) = (y / √x) ^ 3 * gaussianPDFReal 0 v (y / √x) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [levyPDFReal_of_le (div_nonpos_of_nonpos_of_nonneg hx (sq_nonneg y)),
      Real.sqrt_eq_zero_of_nonpos hx, div_zero, zero_pow three_ne_zero, zero_mul]
  have hw : 0 ≤ y / √x := by positivity
  have hxy : x / y ^ 2 = ((y / √x) ^ 2)⁻¹ := by rw [div_pow, Real.sq_sqrt hx.le, inv_div]
  have hpow : (((y / √x) ^ 2)⁻¹) ^ (-(3 / 2 : ℝ)) = (y / √x) ^ 3 := by
    rw [Real.rpow_neg_eq_inv_rpow, inv_inv, ← Real.rpow_natCast_mul hw]
    norm_num
  rw [levyPDFReal_zero_inv_eq_rpow_mul_gaussianPDFReal, hxy, hpow, Real.sqrt_inv, Real.sqrt_sq hw,
    inv_inv]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}

/-- The random-variable form of the Gaussian construction: if `Z` is standard Gaussian and
`c > 0`, then `m + c / Z ^ 2` has the Lévy law with location `m` and scale `c`. -/
theorem hasLaw_levyMeasure_of_hasLaw_gaussianReal (hc : 0 < c) (m : ℝ)
    (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ m + c / Z ω ^ 2) (levyMeasure m c) P :=
  (HasLaw.mk (by fun_prop) (gaussianReal_map_add_div_sq hc m)).comp hZ

end Probability

end TauCeti
