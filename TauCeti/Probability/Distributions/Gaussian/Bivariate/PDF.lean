/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Analysis.Real.Sqrt

/-!
# The standard bivariate normal density

For `|ρ| < 1`, `TauCeti.Probability.bivariateNormalPDFReal` factors into the standard normal
density of the first coordinate and the conditional density of the second. We compute its
derivative in the first coordinate and show that it tends to zero at both ends of the real line.
-/

public section

noncomputable section

open Filter ProbabilityTheory
open scoped Real Topology

namespace TauCeti.Probability

/-- The density at `(h, k)` of the centred bivariate normal law with unit variances and
correlation `ρ` for `|ρ| < 1`. The formula returns zero for `1 ≤ |ρ|`. -/
def bivariateNormalPDFReal (ρ h k : ℝ) : ℝ :=
  Real.exp (-(h ^ 2 - 2 * ρ * h * k + k ^ 2) / (2 * (1 - ρ ^ 2))) /
    (2 * π * √(1 - ρ ^ 2))

/-- The explicit formula for the standard bivariate normal density. -/
theorem bivariateNormalPDFReal_def (ρ h k : ℝ) :
    bivariateNormalPDFReal ρ h k =
      Real.exp (-(h ^ 2 - 2 * ρ * h * k + k ^ 2) / (2 * (1 - ρ ^ 2))) /
        (2 * π * √(1 - ρ ^ 2)) := (rfl)

/-- The bivariate normal density is nonnegative for every correlation parameter. -/
theorem bivariateNormalPDFReal_nonneg (ρ h k : ℝ) : 0 ≤ bivariateNormalPDFReal ρ h k := by
  rw [bivariateNormalPDFReal_def]
  positivity

/-- The bivariate normal density is positive precisely for nonsingular correlations. -/
@[simp]
theorem bivariateNormalPDFReal_pos_iff {ρ h k : ℝ} :
    0 < bivariateNormalPDFReal ρ h k ↔ |ρ| < 1 := by
  rw [bivariateNormalPDFReal_def, div_pos_iff_of_pos_left (Real.exp_pos _),
    mul_pos_iff_of_pos_left (by positivity), Real.sqrt_pos, sub_pos, sq_lt_one_iff_abs_lt_one]

/-- The density vanishes exactly at and beyond the singular correlations. -/
@[simp]
theorem bivariateNormalPDFReal_eq_zero_iff {ρ h k : ℝ} :
    bivariateNormalPDFReal ρ h k = 0 ↔ 1 ≤ |ρ| := by
  rw [← (bivariateNormalPDFReal_nonneg ρ h k).not_lt_iff_eq', bivariateNormalPDFReal_pos_iff,
    not_lt]

/-- Factor the joint density into the first marginal density and the conditional density
of the second coordinate given the first. -/
theorem bivariateNormalPDFReal_eq_mul_gaussianPDFReal_div (ρ h k : ℝ) :
    bivariateNormalPDFReal ρ h k = gaussianPDFReal 0 1 h *
      gaussianPDFReal 0 1 ((k - ρ * h) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) := by
  rw [bivariateNormalPDFReal_def]
  by_cases hρ : |ρ| < 1
  · have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)
    have he : -(h ^ 2 - 2 * ρ * h * k + k ^ 2) / (2 * (1 - ρ ^ 2)) =
        -(h ^ 2 / 2) + -(((k - ρ * h) / √(1 - ρ ^ 2)) ^ 2 / 2) := by
      rw [div_pow, Real.sq_sqrt_one_sub_sq hρ.le]
      field_simp
      ring
    rw [he, Real.exp_add, exp_neg_sq_div_two_eq_mul_gaussianPDFReal,
      exp_neg_sq_div_two_eq_mul_gaussianPDFReal, mul_mul_mul_comm,
      Real.mul_self_sqrt (by positivity)]
    field_simp
  · have hd := (one_le_sq_iff_one_le_abs ρ).mpr (le_of_not_gt hρ)
    simp [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hd)]

/-- The partial derivative of the joint density in its first spatial coordinate. -/
theorem hasDerivAt_bivariateNormalPDFReal_left (ρ h k : ℝ) :
    HasDerivAt (fun x ↦ bivariateNormalPDFReal ρ x k)
      (bivariateNormalPDFReal ρ h k * ((ρ * k - h) / (1 - ρ ^ 2))) h := by
  simp only [bivariateNormalPDFReal_def]
  have hx := hasDerivAt_id' h
  have hq := ((hx.fun_pow 2).sub ((hx.const_mul (2 * ρ)).mul_const k)).add_const (k ^ 2)
  convert (hq.fun_neg.div_const (2 * (1 - ρ ^ 2))).exp.div_const
    (2 * π * √(1 - ρ ^ 2)) using 1
  simp only [Pi.sub_apply, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The joint density tends to zero as the first coordinate escapes to infinity. -/
theorem tendsto_bivariateNormalPDFReal_left_cocompact (ρ k : ℝ) :
    Tendsto (fun x ↦ bivariateNormalPDFReal ρ x k) (cocompact ℝ) (𝓝 0) := by
  simp only [bivariateNormalPDFReal_eq_mul_gaussianPDFReal_div, div_eq_mul_inv]
  apply Tendsto.zero_mul_isBoundedUnder_le
  · refine (tendsto_gaussianPDFReal_cocompact 0 1).zero_mul_isBoundedUnder_le
      (isBoundedUnder_of_eventually_le (a := gaussianPDFReal 0 1 0)
        (Eventually.of_forall fun x ↦ ?_))
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact gaussianPDFReal_le_self _ _ _
  · exact isBoundedUnder_const

end TauCeti.Probability
