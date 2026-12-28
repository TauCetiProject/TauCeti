/-
Copyright (c) 2026 Bastiaan J Braams and Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, Tau Ceti
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Image
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The sine substitution with an inverse square-root weight

On the monotone branch of sine, substituting `t = sin θ` replaces `dθ` by
`(1 - t²)^(-1/2) dt`. The integral identity and its integrability equivalence include
both endpoints `±π/2`; the resulting algebraic integrand can be singular at `±1`.
These formulas turn trigonometric elliptic integrals into algebraic integrals.

The integral identity adapts B. Braams' `Carlson.integral_legendre_eq` in
`lean-codes/Carlson/Elliptic/Standard.lean` (Apache-2.0), allowing either orientation
and arbitrary endpoints in the monotone branch. Integrability uses the same substitution.

Since `log (1 + sin θ)` is an antiderivative of `cos θ / (1 + sin θ)`, the integral of the latter
over `[0, π/2]` is `log 2` (`TauCeti.integral_cos_div_one_add_sin`).

For `k² ≠ 1`, `θ ↦ (k sin(kθ) cos θ - sin θ cos(kθ))/(k² - 1)` is an antiderivative of
`cos(kθ) cos θ`, which gives `∫ₐᵇ cos(kθ) cos θ dθ` in closed form
(`TauCeti.integral_cos_mul_mul_cos`).
-/

public section

open MeasureTheory Set Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem sin_substitution_pullback {a b : ℝ}
    (ha : |a| ≤ π / 2) (hb : |b| ≤ π / 2) (g : ℝ → E) :
    EqOn (fun θ ↦ cos θ • ((1 - sin θ ^ 2) ^ (-1 / 2 : ℝ) • g (sin θ)))
      (fun θ ↦ g (sin θ)) (uIoo a b) := by
  intro θ hθ
  have hc := cos_pos_of_mem_uIoo ha hb hθ
  dsimp only
  rw [← cos_sq', neg_div, rpow_neg (sq_nonneg _), ← sqrt_eq_rpow, sqrt_sq hc.le]
  simp [smul_smul, hc.ne']

/-- The substitution `t = sin θ`, including the singular endpoints of the inverse
square-root weight. No integrability hypothesis is needed for this identity of total integrals. -/
theorem integral_comp_sin_eq_integral_rpow {a b : ℝ}
    (ha : |a| ≤ π / 2) (hb : |b| ≤ π / 2) (g : ℝ → E) :
    (∫ θ in a..b, g (sin θ)) =
      ∫ t in sin a..sin b, (1 - t ^ 2) ^ (-1 / 2 : ℝ) • g t := by
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := a) (b := b)
    (g := fun t ↦ (1 - t ^ 2) ^ (-1 / 2 : ℝ) • g t) continuous_sin.continuousOn
    (fun θ _ ↦ hasDerivAt_sin θ) (fun θ hθ ↦ ?_)
  · simp only [Function.comp_apply] at hsub
    exact (intervalIntegral.integral_congr_uIoo (sin_substitution_pullback ha hb g)).symm.trans hsub
  · exact (cos_pos_of_mem_uIoo ha hb hθ).le

/-- Integrability under the sine substitution. The equivalence includes the endpoints
`t = ±1`, where the inverse square-root weight is singular. -/
theorem intervalIntegrable_comp_sin_iff {a b : ℝ}
    (ha : |a| ≤ π / 2) (hb : |b| ≤ π / 2) (g : ℝ → E) :
    IntervalIntegrable (fun θ ↦ g (sin θ)) volume a b ↔
      IntervalIntegrable (fun t ↦ (1 - t ^ 2) ^ (-1 / 2 : ℝ) • g t)
        volume (sin a) (sin b) := by
  have hsub := intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg (a := a) (b := b)
    (g := fun t ↦ (1 - t ^ 2) ^ (-1 / 2 : ℝ) • g t) continuous_sin.continuousOn
    (fun θ _ ↦ hasDerivAt_sin θ) (fun θ hθ ↦ ?_)
  · simp only [Function.comp_apply] at hsub
    exact (intervalIntegrable_congr_uIoo (sin_substitution_pullback ha hb g)).symm.trans hsub
  · exact (cos_pos_of_mem_uIoo ha hb hθ).le

/-- `∫₀^{π/2} cos θ / (1 + sin θ) dθ = log 2`, as `θ ↦ log (1 + sin θ)` is an antiderivative. -/
theorem integral_cos_div_one_add_sin :
    ∫ θ in (0 : ℝ)..π / 2, cos θ / (1 + sin θ) = log 2 := by
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hpos : ∀ θ ∈ uIcc 0 (π / 2), 0 < 1 + sin θ := fun θ hθ ↦ by
    rw [uIcc_of_le hpi] at hθ
    linarith [sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ ↦ log (1 + sin θ))
    (f' := fun θ ↦ cos θ / (1 + sin θ))
    (fun θ hθ ↦ by simpa using ((hasDerivAt_sin θ).const_add 1).log (hpos θ hθ).ne')
    (ContinuousOn.intervalIntegrable (continuous_cos.continuousOn.div
      (continuous_const.add continuous_sin).continuousOn fun θ hθ ↦ (hpos θ hθ).ne'))]
  norm_num

/-- For `k² ≠ 1`, `∫ₐᵇ cos(kθ) cos θ dθ = [(k sin(kθ) cos θ - sin θ cos(kθ))/(k² - 1)]ₐᵇ`. -/
theorem integral_cos_mul_mul_cos {k : ℝ} (hk : k ^ 2 ≠ 1) (a b : ℝ) :
    ∫ θ in a..b, cos (k * θ) * cos θ =
      (k * sin (k * b) * cos b - sin b * cos (k * b)) / (k ^ 2 - 1) -
        (k * sin (k * a) * cos a - sin a * cos (k * a)) / (k ^ 2 - 1) := by
  have hk' : k ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hk
  have hderiv (θ : ℝ) : HasDerivAt (fun θ ↦ (k * sin (k * θ) * cos θ - sin θ * cos (k * θ)) /
      (k ^ 2 - 1)) (cos (k * θ) * cos θ) θ := by
    have h₁ : HasDerivAt (fun θ ↦ sin (k * θ)) (cos (k * θ) * k) θ :=
      ((hasDerivAt_id θ).const_mul k).sin.congr_deriv (by simp)
    have h₂ : HasDerivAt (fun θ ↦ cos (k * θ)) (-sin (k * θ) * k) θ :=
      ((hasDerivAt_id θ).const_mul k).cos.congr_deriv (by simp)
    convert (((h₁.const_mul k).mul (hasDerivAt_cos θ)).sub
      ((hasDerivAt_sin θ).mul h₂)).div_const (k ^ 2 - 1) using 1
    field_simp
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
    (by apply Continuous.intervalIntegrable; fun_prop)

/-- The substitutions `r = sin θ` and `r = e^{-t}`:
`∫_{(0, π/2]} cos θ k(sin θ) dθ = ∫_{(0, ∞)} e^{-t} k(e^{-t}) dt`, both being `∫_{(0, 1)} k`. -/
theorem integral_cos_smul_comp_sin_eq_integral_exp_neg_smul (k : ℝ → E) :
    ∫ θ in Ioc 0 (π / 2), cos θ • k (sin θ) = ∫ t in Ioi 0, exp (-t) • k (exp (-t)) := by
  have h1 := integral_Icc_deriv_smul_of_deriv_nonneg (a := 0) (b := π / 2)
    (f := sin) (f' := cos) (g := k)
    continuous_sin.continuousOn (fun θ _ ↦ hasDerivAt_sin θ)
    (fun θ hθ ↦ cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩)
    (by positivity)
  rw [sin_zero, sin_pi_div_two, integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo] at h1
  have h2 : ∫ t in Ioi 0, exp (-t) • k (exp (-t)) = ∫ r in Ioo 0 1, k r := by
    have himg : (fun t ↦ exp (-t)) '' Ioi 0 = Ioo 0 1 := by
      simp only [Real.image_exp_neg_Ioi, neg_zero, exp_zero]
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ ((hasDerivAt_neg t).exp).hasDerivWithinAt)
      (fun s _ t _ h ↦ neg_injective (exp_injective h))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [abs_of_pos (exp_pos _)]
  rw [integral_Ioc_eq_integral_Ioo, h1, h2]

end TauCeti
