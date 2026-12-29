/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Hayman.Admissible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor

/-!
# Regression example: Hayman's theorem for the exponential function

For `G(z) = e^z` the saddle-point quantities are `a(r) = b(r) = r`. The exponential function is
Hayman-admissible with the angle `θ₀(r) = r ^ (-5/12)`: the exponent of `e^z` differs from its
quadratic approximation by at most `r |θ|³ ≤ r ^ (-1/4)` on the arc `|θ| ≤ θ₀(r)`, and
`|e^{r e^{iθ}}| = e^{r cos θ} ≤ e^{r - 2 r θ²/π²}` is much smaller than `e^r/√r` off it. The roots
of the saddle-point equation are `ζₙ = n`, and Hayman's theorem is Stirling's formula
`1/n! ∼ eⁿ/(nⁿ √(2πn))`.
-/

public section

open Complex Filter Topology Asymptotics
open scoped Real

namespace TauCeti.Examples.Hayman

/-- For `e^z`, `a(r) = r`. -/
private theorem haymanA_exp : haymanA exp = fun r ↦ r := by
  funext r
  simp [haymanA_def, Complex.deriv_exp, exp_ne_zero]

/-- For `e^z`, `b(r) = r`. -/
private theorem haymanB_exp (r : ℝ) : haymanB exp r = r := by
  simp [haymanB_def, haymanA_exp]

/-- On the arc `|θ| ≤ r ^ (-5/12)`, the exponent `r e^{iθ}` differs from its quadratic Taylor
polynomial by at most `r ^ (-1/4)`. -/
private theorem norm_mul_exp_sub_le {r θ : ℝ} (hr : 1 < r) (hθ : |θ| ≤ r ^ (-(5 / 12) : ℝ)) :
    ‖(r * (exp (θ * I) - (1 + θ * I - θ ^ 2 / 2)) : ℂ)‖ ≤ r ^ (-(1 / 4) : ℝ) := by
  have hr0 : 0 < r := by linarith
  calc _ = r * ‖exp (θ * I) - (1 + θ * I - θ ^ 2 / 2)‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
    _ ≤ r * |θ| ^ 3 := by
        gcongr
        exact (norm_exp_ofReal_mul_I_sub_le_cube θ).trans
          (div_le_self (by positivity) (by norm_num))
    _ ≤ r * (r ^ (-(5 / 12) : ℝ)) ^ 3 := by gcongr
    _ = r ^ (-(1 / 4) : ℝ) := by
        rw [← Real.rpow_mul_natCast hr0.le, ← Real.rpow_one_add' hr0.le (by norm_num)]
        norm_num

/-- Locality for `e^z` on the arc `|θ| ≤ r ^ (-5/12)`. -/
private theorem eventually_norm_exp_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ, |θ| ≤ r ^ (-(5 / 12) : ℝ) →
      ‖exp (r * exp (θ * I)) - exp r * exp (θ * r * I - θ ^ 2 * r / 2)‖ ≤
        ε * Real.exp r * Real.exp (-(θ ^ 2 * r / 2)) := by
  have hlim : Tendsto (fun r : ℝ ↦ 2 * r ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2
  filter_upwards [hlim.eventually_lt_const hε, hlim.eventually_lt_const one_pos,
    eventually_gt_atTop 1] with r hrε hr1 hr θ hθ
  have hw := norm_mul_exp_sub_le hr hθ
  set w : ℂ := r * (exp (θ * I) - (1 + θ * I - θ ^ 2 / 2))
  have hdiff : exp (r * exp (θ * I)) - exp r * exp (θ * r * I - θ ^ 2 * r / 2) =
      exp r * exp (θ * r * I - θ ^ 2 * r / 2) * (exp w - 1) := by
    rw [mul_sub_one, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring
  have hnorm : ‖exp (θ * r * I - θ ^ 2 * r / 2)‖ = Real.exp (-(θ ^ 2 * r / 2)) := by
    rw [norm_exp, show (θ * r * I - θ ^ 2 * r / 2 : ℂ) =
      ((-(θ ^ 2 * r / 2) : ℝ) : ℂ) + (θ * r : ℝ) * I by push_cast; ring]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  rw [hdiff, norm_mul, norm_mul, hnorm, norm_exp_ofReal]
  calc Real.exp r * Real.exp (-(θ ^ 2 * r / 2)) * ‖exp w - 1‖
      ≤ Real.exp r * Real.exp (-(θ ^ 2 * r / 2)) * ε := by
        gcongr
        linarith [Complex.norm_exp_sub_one_le (x := w) (by linarith)]
    _ = _ := by ring

/-- Decay for `e^z` off the arc `|θ| ≤ r ^ (-5/12)`. -/
private theorem eventually_norm_exp_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ, r ^ (-(5 / 12) : ℝ) ≤ |θ| → |θ| ≤ π →
      ‖exp (r * exp (θ * I))‖ ≤ ε * Real.exp r / √r := by
  have hlim : Tendsto (fun r : ℝ ↦ (r ^ (1 / 6 : ℝ)) ^ (3 : ℝ) *
      Real.exp (-(2 / π ^ 2) * r ^ (1 / 6 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 _ (by positivity)).comp
      (tendsto_rpow_atTop (by norm_num))
  filter_upwards [hlim.eventually_le_const hε, eventually_gt_atTop 1] with r hrε hr θ hθ hθπ
  have hr0 : 0 < r := by linarith
  have hsqrt : (r ^ (1 / 6 : ℝ)) ^ (3 : ℝ) = √r := by
    rw [← Real.rpow_mul hr0.le, Real.sqrt_eq_rpow]
    norm_num
  have hθr : r ^ (1 / 6 : ℝ) ≤ θ ^ 2 * r := by
    calc r ^ (1 / 6 : ℝ) = (r ^ (-(5 / 12) : ℝ)) ^ 2 * r := by
          rw [← Real.rpow_mul_natCast hr0.le, ← Real.rpow_add_one hr0.ne']
          norm_num
      _ ≤ |θ| ^ 2 * r := by gcongr
      _ = θ ^ 2 * r := by rw [sq_abs]
  have hcos := Real.cos_le_one_sub_mul_cos_sq hθπ
  have hre : (r * exp (θ * I) : ℂ).re = r * Real.cos θ := by
    rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  rw [norm_exp, hre, le_div_iff₀ (Real.sqrt_pos.2 hr0)]
  calc Real.exp (r * Real.cos θ) * √r
      ≤ Real.exp (r + -(2 / π ^ 2) * r ^ (1 / 6 : ℝ)) * √r := by
        gcongr
        have : 2 / π ^ 2 * r ^ (1 / 6 : ℝ) ≤ 2 / π ^ 2 * (θ ^ 2 * r) := by gcongr
        nlinarith
    _ = √r * Real.exp (-(2 / π ^ 2) * r ^ (1 / 6 : ℝ)) * Real.exp r := by
        rw [Real.exp_add]; ring
    _ ≤ ε * Real.exp r := by
        gcongr
        exact hsqrt ▸ hrε

/-- The exponential function is Hayman-admissible on the whole plane, with `θ₀(r) = r ^ (-5/12)`. -/
theorem isHaymanAdmissible_exp : IsHaymanAdmissible exp 1 ⊤ where
  differentiableOn := differentiable_exp.differentiableOn
  nonneg := zero_le_one
  lt_radius := ENNReal.ofReal_lt_top
  pos r _ _ := ⟨exp_ofReal_im r, by rw [exp_ofReal_re]; exact Real.exp_pos r⟩
  tendsto_b := by
    simp only [leftNhdsRadius_top, funext haymanB_exp]
    exact tendsto_id
  locality_decay := by
    simp only [leftNhdsRadius_top, haymanA_exp, haymanB_exp, exp_ofReal_re]
    exact ⟨fun r ↦ r ^ (-(5 / 12) : ℝ), fun r hr _ ↦ ⟨by positivity,
      (Real.rpow_le_one_of_one_le_of_nonpos hr.le (by norm_num)).trans_lt
        (by linarith [Real.pi_gt_three])⟩, fun _ ↦ eventually_norm_exp_sub_le,
      fun _ ↦ eventually_norm_exp_le⟩

-- The saddle-point equation `a(r) = x` for `e^z` has the root `x`.
example (x : ℝ) : haymanA exp x = x := by rw [haymanA_exp]

-- Hayman's theorem for `e^z`, along `ζₙ = n`, is Stirling's formula for `1/n!`.
example : (fun n : ℕ ↦ ((n.factorial : ℂ))⁻¹) ~[atTop]
    fun n ↦ exp n / ((n : ℂ) ^ n * (√(2 * π * n) : ℂ)) := by
  have h := isHaymanAdmissible_exp.coeff_isEquivalent (a := fun n ↦ ((n.factorial : ℂ))⁻¹)
    (fun z _ ↦ by simpa [div_eq_inv_mul, exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z)
    (ζ := fun n ↦ (n : ℝ)) (by simpa using tendsto_natCast_atTop_atTop)
    (.of_forall fun n ↦ by rw [haymanA_exp])
  simpa [haymanB_exp] using h

end TauCeti.Examples.Hayman
