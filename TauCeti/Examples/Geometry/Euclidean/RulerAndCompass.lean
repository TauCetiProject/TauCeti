/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import TauCeti.Geometry.Euclidean.RulerAndCompass
import Mathlib.RingTheory.Localization.Integral
import all TauCeti.Geometry.Euclidean.RulerAndCompass

/-!
# Tests of ruler-and-compass constructibility

* One step from `0` and `1` gives `-1`, `2` and `(1 ± √3 * I) / 2`, and all of them are in
  `constructibleField`.
* `I` is constructible, and so is the fourth root of `2`.
* A circle of radius `0` would add no point.
* The two lines of a construction step have to be distinct: every real number is on the line
  through `0` and `1`, but Liouville's number is not constructible.
-/

public section

open Complex TauCeti

namespace TauCeti.Examples.RulerAndCompass

private theorem ofReal_mem_line (x : ℝ) : (x : ℂ) ∈ line[ℝ, (0 : ℂ), 1] := by
  simpa [AffineMap.lineMap_apply] using AffineMap.lineMap_mem_affineSpan_pair x (0 : ℂ) 1

/-- **Check.** `-1` is on the line through `0` and `1` and on the circle of radius `1` around
`0`. -/
theorem isRulerCompassConstructible_neg_one : IsRulerCompassConstructible (-1) :=
  .lineCircle .zero .one .zero .zero .one zero_ne_one zero_ne_one (by simp) (by simp)

/-- **Check.** `2` is on the line through `0` and `1` and on the circle of radius `1` around
`1`. -/
theorem isRulerCompassConstructible_two : IsRulerCompassConstructible 2 :=
  .lineCircle .zero .one .one .zero .one zero_ne_one zero_ne_one
    (by simpa using ofReal_mem_line 2) (by rw [mem_sphere_iff_norm]; norm_num)

/-- **Check.** The apexes `(1 ± √3 * I) / 2` of the equilateral triangles on `0` and `1` are the
intersection points of the circles of radius `1` around `0` and `1`. -/
theorem isRulerCompassConstructible_apex {s : ℝ} (hs : s ^ 2 = 3) :
    IsRulerCompassConstructible ((1 + s * I) / 2) := by
  refine .circleCircle .zero .zero .one .one .zero .one zero_ne_one zero_ne_one
    (fun h ↦ zero_ne_one (Prod.ext_iff.1 h).1) ?_ ?_ <;>
  · rw [dist_zero_left, norm_one, mem_sphere_iff_re_im zero_le_one]
    norm_num
    linarith

/-- **Check.** The upper apex is constructible. -/
theorem isRulerCompassConstructible_one_add_sqrt_three_mul_I_div_two :
    IsRulerCompassConstructible ((1 + √3 * I) / 2) :=
  isRulerCompassConstructible_apex (Real.sq_sqrt (by norm_num))

/-- **Check.** The lower apex is constructible. -/
theorem isRulerCompassConstructible_one_sub_sqrt_three_mul_I_div_two :
    IsRulerCompassConstructible ((1 - √3 * I) / 2) := by
  simpa [sub_eq_add_neg] using
    isRulerCompassConstructible_apex (s := -√3) (by rw [neg_sq, Real.sq_sqrt (by norm_num)])

/-- **Check.** The points of the first steps are in `constructibleField`. -/
example : (-1 : ℂ) ∈ constructibleField ∧ (2 : ℂ) ∈ constructibleField ∧
    (1 + √3 * I) / 2 ∈ constructibleField ∧ (1 - √3 * I) / 2 ∈ constructibleField :=
  ⟨isRulerCompassConstructible_iff.1 isRulerCompassConstructible_neg_one,
    isRulerCompassConstructible_iff.1 isRulerCompassConstructible_two,
    isRulerCompassConstructible_iff.1 isRulerCompassConstructible_one_add_sqrt_three_mul_I_div_two,
    isRulerCompassConstructible_iff.1 isRulerCompassConstructible_one_sub_sqrt_three_mul_I_div_two⟩

/-- **Check.** `I` is constructible. -/
example : IsRulerCompassConstructible I :=
  isRulerCompassConstructible_iff.2 I_mem_constructibleField

/-- **Check.** Every fourth root of `2` is constructible, by two square roots. -/
example {z : ℂ} (hz : z ^ 4 = 2) : IsRulerCompassConstructible z := by
  rw [isRulerCompassConstructible_iff, ← sq_mem_constructibleField_iff,
    ← sq_mem_constructibleField_iff, ← pow_mul, hz]
  exact ofNat_mem _ 2

/-- **Check.** Allowing circles of radius `0` would add nothing: such a circle is its centre. -/
example {c d z : ℂ} (hc : IsRulerCompassConstructible c) (hz : z ∈ Metric.sphere c (dist d d)) :
    IsRulerCompassConstructible z := by
  rw [dist_self, Metric.sphere_zero, Set.mem_singleton_iff] at hz
  exact hz ▸ hc

/-- **Check.** Liouville's number `∑ 1 / 2 ^ n!` is not constructible, since it is
transcendental. -/
theorem not_isRulerCompassConstructible_liouvilleNumber :
    ¬ IsRulerCompassConstructible (liouvilleNumber 2) := by
  rw [isRulerCompassConstructible_iff]
  intro h
  have hQ := isAlgebraic_of_mem_constructibleField h
  rw [← Complex.coe_algebraMap, isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective,
    ← IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ] at hQ
  exact transcendental_liouvilleNumber le_rfl (by simpa using hQ)

/-- **Check.** The two lines of a construction step have to be distinct: the line through `0` and
`1` contains points that are not constructible. -/
example : ∃ z ∈ line[ℝ, (0 : ℂ), 1], ¬ IsRulerCompassConstructible z :=
  ⟨_, ofReal_mem_line _, not_isRulerCompassConstructible_liouvilleNumber⟩

end TauCeti.Examples.RulerAndCompass
