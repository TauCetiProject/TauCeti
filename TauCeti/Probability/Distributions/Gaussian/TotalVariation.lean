/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Total variation between real Gaussian laws with a common mean

For variances `v₁, v₂ ≥ 0` and a common mean `m`, the total variation distance between
`N(m, v₁)` and `N(m, v₂)` satisfies `tvDist ≤ 4 |v₁ - v₂| / max v₁ v₂`, where Mathlib's `tvDist` is
the signed-measure norm, with values in `[0, 2]`. Both variances may vanish; when both do, both
sides are `0` (the right side through `0 / 0 = 0`).

The proof takes `v₁ ≤ v₂`. If `v₂ ≤ 2 v₁`, Pinsker's inequality and the relative entropy
`(r - 1 - log r) / 2 ≤ (1 - r) ^ 2` of `N(m, v₁)` from `N(m, v₂)`, for `r = v₁ / v₂ ≥ 1 / 2`, give
`tvDist ≤ 2 (1 - r)`. Otherwise the right side is at least `2`, which bounds `tvDist`.

## Main results

* `TauCeti.tvDist_gaussianReal_le`: `tvDist N(m, v₁) N(m, v₂) ≤ 4 |v₁ - v₂| / max v₁ v₂`.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge Tracts in Mathematics 192, Cambridge University Press, 2012,
  Proposition 3.6.1, p. 69 (for positive variances, by Stein's method).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti

/-- One-sided form of `tvDist_gaussianReal_le`: for `v₁ ≤ v₂`,
`tvDist N(m, v₁) N(m, v₂) ≤ 4 (v₂ - v₁) / v₂`. -/
private theorem tvDist_gaussianReal_le_of_le (m : ℝ) {v₁ v₂ : ℝ≥0} (h : v₁ ≤ v₂) :
    tvDist (gaussianReal m v₁) (gaussianReal m v₂) ≤ 4 * ((v₂ : ℝ) - v₁) / v₂ := by
  rcases eq_or_ne v₁ v₂ with rfl | hne
  · simp [tvDist_self]
  have hv₂ : (0 : ℝ) < v₂ := by
    exact_mod_cast (zero_le (a := v₁)).trans_lt (lt_of_le_of_ne h hne)
  have h' : (v₁ : ℝ) ≤ v₂ := by exact_mod_cast h
  rcases le_or_gt (v₂ : ℝ) (2 * v₁) with hle | hlt
  swap
  · -- The right side is at least `2`, the largest value of `tvDist` between laws.
    calc tvDist (gaussianReal m v₁) (gaussianReal m v₂)
        ≤ (gaussianReal m v₁).real univ + (gaussianReal m v₂).real univ := tvDist_le_add
      _ = 2 := by simp only [probReal_univ]; norm_num
      _ ≤ 4 * ((v₂ : ℝ) - v₁) / v₂ := by rw [le_div_iff₀ hv₂]; linarith
  have hv₁ : v₁ ≠ 0 := by
    rintro rfl
    simp only [NNReal.coe_zero, mul_zero] at hle
    linarith
  set r : ℝ := v₁ / v₂ with hr_def
  have hr : 0 < r := div_pos (by positivity) hv₂
  have hr2 : 1 ≤ 2 * r := by rw [hr_def, ← mul_div_assoc, le_div_iff₀ hv₂]; linarith
  -- `r - 1 - log r ≤ r - 2 + r⁻¹ = (1 - r) ^ 2 / r ≤ 2 (1 - r) ^ 2`, since `r ≥ 1 / 2`.
  have hkl : klDiv (gaussianReal m v₁) (gaussianReal m v₂) ≤ ENNReal.ofReal ((1 - r) ^ 2) := by
    rw [Real.klDiv_gaussianReal_gaussianReal m m hv₁ (by exact_mod_cast hv₂.ne'), sub_self]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog := one_sub_inv_le_log_of_pos hr
    have hquad : r - 2 + r⁻¹ ≤ 2 * (1 - r) ^ 2 := by
      have hid : r - 2 + r⁻¹ = (1 - r) ^ 2 / r := by field_simp; ring
      rw [hid, div_le_iff₀ hr]
      nlinarith [sq_nonneg (1 - r)]
    rw [← hr_def, zero_pow two_ne_zero, zero_div, add_zero]
    linarith
  have hpin := tvDist_div_two_le_sqrt_of_klDiv_le hkl
  have hsqrt : √((1 - r) ^ 2 / 2) ≤ 1 - r := by
    rw [sqrt_le_left (by rw [hr_def, sub_nonneg, div_le_one hv₂]; exact h')]
    nlinarith [sq_nonneg (1 - r)]
  have hsub : 1 - r = ((v₂ : ℝ) - v₁) / v₂ := by rw [hr_def]; field_simp
  rw [mul_div_assoc, ← hsub]
  linarith [hpin.trans hsqrt, sqrt_nonneg ((1 - r) ^ 2 / 2)]

/-- **Total variation between Gaussian laws with a common mean.** For variances `v₁, v₂ ≥ 0`
and a common mean `m`, `tvDist N(m, v₁) N(m, v₂) ≤ 4 |v₁ - v₂| / max v₁ v₂`. Here `tvDist` takes
values in `[0, 2]`; when both variances vanish both sides are `0`. -/
theorem tvDist_gaussianReal_le {m : ℝ} (v₁ v₂ : ℝ≥0) :
    tvDist (gaussianReal m v₁) (gaussianReal m v₂) ≤
      4 * |(v₁ : ℝ) - v₂| / max (v₁ : ℝ) v₂ := by
  rcases le_total v₁ v₂ with h | h
  · have h' : (v₁ : ℝ) ≤ v₂ := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h'), max_eq_right h']
    exact tvDist_gaussianReal_le_of_le m h
  · have h' : (v₂ : ℝ) ≤ v₁ := by exact_mod_cast h
    rw [abs_of_nonneg (sub_nonneg.2 h'), max_eq_left h', tvDist_comm]
    exact tvDist_gaussianReal_le_of_le m h

end TauCeti
