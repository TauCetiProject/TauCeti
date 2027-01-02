/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Basic
import TauCeti.Analysis.Complex.Asymptotics
import TauCeti.Analysis.Fourier.StationaryPhase.Endpoint
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The Anger and Weber functions at argument equal to the order

As the real order `ν` tends to `+∞`,

`𝐉_ν(ν) ∼ 2^{1/3}/(3^{2/3} Γ(2/3) ν^{1/3})` (DLMF 11.11.18) and
`𝐄_ν(ν) ∼ 2^{1/3}/(3^{7/6} Γ(2/3) ν^{1/3})` (DLMF 11.11.19).

For real `ν` the two functions are the real and the imaginary part of
`π⁻¹ ∫₀^π e^{iν(θ - sin θ)} dθ`. The phase `θ - sin θ` has a nondecreasing derivative on `(0, π)`,
and `(θ - sin θ)/θ³ → 1/6` as `θ → 0`, so stationary phase at the endpoint `0`
(`TauCeti.tendsto_rpow_mul_integral_cexp_of_tendsto_div_rpow` with exponent `3`) gives the leading
term `π⁻¹ 6^{1/3} Γ(4/3) e^{πi/6} ν^{-1/3}`. The reflection formula for `Γ(1/3) Γ(2/3)` brings it to
the form above.

DLMF states the two formulas for complex `ν` in the sectors `|ph ν| ≤ π - δ`. They are proved here
for real `ν → +∞` only. Along fixed non-real rays, the term `sin(πν) 𝐀_ν(ν)` of DLMF 11.10.15
can grow exponentially.

## Main results

* `Complex.angerJ_self_isEquivalent`: DLMF 11.11.18 for real `ν → +∞`.
* `Complex.weberE_self_isEquivalent`: DLMF 11.11.19 for real `ν → +∞`.

## References

* R. Wong, *Asymptotic Approximations of Integrals*, SIAM, 2001, Ch. II, §3, Example 5, p. 82.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 3, Ex. 13.2,
  p. 103.
* NIST *Digital Library of Mathematical Functions*, §11.11(iii), <https://dlmf.nist.gov/11.11>.

The passage to the integral of `e^{iν(θ - sin θ)}` and the evaluation of the constants follow
B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
`DLMF/Struve/TurningTools.lean`.
-/

public section

open Asymptotics Filter MeasureTheory Set

open scoped Real Topology

namespace Complex

/-- The integral `∫₀^π e^{iν(θ - sin θ)} dθ`, whose real and imaginary parts are `π 𝐉_ν(ν)` and
`π 𝐄_ν(ν)` for real `ν`. -/
private noncomputable def diagonalIntegral (ν : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..π, cexp (ν * (θ - Real.sin θ : ℝ) * I)

private theorem intervalIntegrable_diagonalIntegral (ν : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ cexp (ν * (θ - Real.sin θ : ℝ) * I)) volume 0 π :=
  (by fun_prop : Continuous fun θ : ℝ ↦ cexp (ν * (θ - Real.sin θ : ℝ) * I)).intervalIntegrable _ _

private theorem angerJ_self_eq_ofReal (ν : ℝ) :
    angerJ ν ν = ((π⁻¹ * (diagonalIntegral ν).re : ℝ) : ℂ) := by
  have h := intervalIntegral.intervalIntegral_re (intervalIntegrable_diagonalIntegral ν)
  simp only [RCLike.re_to_complex] at h
  rw [angerJ_def, diagonalIntegral, ← h, ofReal_mul, ofReal_inv, ← intervalIntegral.integral_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [← ofReal_mul, exp_ofReal_mul_I_re, ofReal_cos]
  congr 1
  push_cast
  ring

private theorem weberE_self_eq_ofReal (ν : ℝ) :
    weberE ν ν = ((π⁻¹ * (diagonalIntegral ν).im : ℝ) : ℂ) := by
  have h := intervalIntegral.intervalIntegral_im (intervalIntegrable_diagonalIntegral ν)
  simp only [RCLike.im_to_complex] at h
  rw [weberE_def, diagonalIntegral, ← h, ofReal_mul, ofReal_inv, ← intervalIntegral.integral_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [← ofReal_mul, exp_ofReal_mul_I_im, ofReal_sin]
  congr 1
  push_cast
  ring

/-- The constant of the leading term, by `Γ(1/3) Γ(2/3) = 2π/√3`. -/
private theorem inv_pi_mul_rpow_mul_Gamma_eq :
    π⁻¹ * ((1 / 6 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.Gamma (1 + 1 / 3)) =
      2 * (2 ^ (1 / 3 : ℝ) / (3 ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3))) := by
  have hΓ : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h1 : Real.Gamma (1 / 3) = 2 * π / √3 / Real.Gamma (2 / 3) := by
    rw [← Real.Gamma_one_third_mul_Gamma_two_thirds, mul_div_cancel_right₀ _ hΓ]
  have h6 : (1 / 6 : ℝ) ^ (-(1 / 3 : ℝ)) = 2 ^ (1 / 3 : ℝ) * 3 ^ (1 / 3 : ℝ) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
      ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h3 : (3 : ℝ) ^ (7 / 6 : ℝ) * 3 ^ (1 / 3 : ℝ) = 3 * √3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num), ← Real.rpow_one_add' (by norm_num)
      (by norm_num)]
    norm_num
  rw [add_comm, Real.Gamma_add_one (by norm_num), h1, h6]
  field_simp
  linear_combination h3

/-- Stationary phase for `∫₀^π e^{iν(θ - sin θ)} dθ`. -/
private theorem tendsto_rpow_mul_diagonalIntegral :
    Tendsto (fun ν : ℝ ↦ ((π⁻¹ * ν ^ (1 / 3 : ℝ) : ℝ) : ℂ) * diagonalIntegral ν) atTop
      (𝓝 ((2 * (2 ^ (1 / 3 : ℝ) / (3 ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3))) : ℝ) *
        cexp ((π / 6 : ℝ) * I))) := by
  have hlim : Tendsto (fun θ : ℝ ↦ (θ - Real.sin θ) / θ ^ (3 : ℝ)) (𝓝[>] 0) (𝓝 (1 / 6)) := by
    refine (Real.tendsto_one_sub_sinc_div_sq.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    rw [Real.rpow_ofNat, ← Real.mul_sinc]
    field_simp
  have hmono : MonotoneOn (fun θ ↦ 1 - Real.cos θ) (Ioo 0 π) := fun x hx y hy hxy ↦
    sub_le_sub_left (Real.strictAntiOn_cos.antitoneOn (Ioo_subset_Icc_self hx)
      (Ioo_subset_Icc_self hy) hxy) 1
  have h := (TauCeti.tendsto_rpow_mul_integral_cexp_of_tendsto_div_rpow (μ := 3) (by norm_num)
    Real.pi_pos (by norm_num) (fun θ _ ↦ (hasDerivAt_id' θ).sub (Real.hasDerivAt_sin θ)) hmono
    hlim).const_mul ((π⁻¹ : ℝ) : ℂ)
  rw [← mul_assoc, ← mul_assoc, ← ofReal_mul, ← ofReal_mul, mul_assoc π⁻¹,
    inv_pi_mul_rpow_mul_Gamma_eq, show π / (2 * 3) = π / 6 by norm_num] at h
  refine h.congr fun ν ↦ ?_
  rw [← mul_assoc, ← ofReal_mul]
  simp only [diagonalIntegral, Pi.sub_apply]

/-- If `ν^{1/3} f(ν)` has a nonzero limit `K`, then `f(ν) ∼ K/ν^{1/3}`. -/
private theorem ofReal_isEquivalent_of_tendsto {f : ℝ → ℝ} {a K : ℝ}
    (hK : K = 2 ^ (1 / 3 : ℝ) / (3 ^ a * Real.Gamma (2 / 3)))
    (h : Tendsto (fun ν : ℝ ↦ ν ^ (1 / 3 : ℝ) * f ν) atTop (𝓝 K)) :
    (fun ν : ℝ ↦ (f ν : ℂ)) ~[atTop] fun ν ↦
      2 ^ (1 / 3 : ℂ) / (3 ^ (a : ℂ) * Gamma (2 / 3) * (ν : ℂ) ^ (1 / 3 : ℂ)) := by
  have hK0 : K ≠ 0 := by
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    rw [hK]
    positivity
  have h1 : f ~[atTop] fun ν ↦ (ν ^ (1 / 3 : ℝ))⁻¹ * K := by
    refine ((IsEquivalent.refl (u := fun ν : ℝ ↦ (ν ^ (1 / 3 : ℝ))⁻¹)).mul
      ((isEquivalent_const_iff_tendsto hK0).2 h)).congr_left ?_
    filter_upwards [eventually_gt_atTop 0] with ν hν
    exact inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hν _).ne' _
  refine (isEquivalent_ofReal.2 h1).congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with ν hν
  rw [hK, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num,
    show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num, Gamma_ofReal, ← ofReal_cpow hν.le,
    ← ofReal_ofNat 2, ← ofReal_ofNat 3, ← ofReal_cpow zero_le_two, ← ofReal_cpow zero_le_three]
  push_cast
  field_simp

/-- **DLMF 11.11.18, for real order.** `𝐉_ν(ν) ∼ 2^{1/3}/(3^{2/3} Γ(2/3) ν^{1/3})` as `ν → +∞`
through real values. -/
theorem angerJ_self_isEquivalent :
    (fun ν : ℝ ↦ angerJ ν ν) ~[atTop]
      fun ν ↦ 2 ^ (1 / 3 : ℂ) / (3 ^ (2 / 3 : ℂ) * Gamma (2 / 3) * (ν : ℂ) ^ (1 / 3 : ℂ)) := by
  have h := (continuous_re.tendsto _).comp tendsto_rpow_mul_diagonalIntegral
  rw [re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_pi_div_six] at h
  have hK : 2 * (2 ^ (1 / 3 : ℝ) / (3 ^ (7 / 6 : ℝ) * Real.Gamma (2 / 3))) * (√3 / 2) =
      2 ^ (1 / 3 : ℝ) / (3 ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)) := by
    have h3 : (3 : ℝ) ^ (7 / 6 : ℝ) = 3 ^ (2 / 3 : ℝ) * √3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]
      norm_num
    rw [h3]
    field_simp
  simp only [angerJ_self_eq_ofReal]
  simpa only [ofReal_div, ofReal_ofNat] using ofReal_isEquivalent_of_tendsto hK (h.congr fun ν ↦ by
    rw [Function.comp_apply, re_ofReal_mul, mul_right_comm, mul_comm])

/-- **DLMF 11.11.19, for real order.** `𝐄_ν(ν) ∼ 2^{1/3}/(3^{7/6} Γ(2/3) ν^{1/3})` as `ν → +∞`
through real values. -/
theorem weberE_self_isEquivalent :
    (fun ν : ℝ ↦ weberE ν ν) ~[atTop]
      fun ν ↦ 2 ^ (1 / 3 : ℂ) / (3 ^ (7 / 6 : ℂ) * Gamma (2 / 3) * (ν : ℂ) ^ (1 / 3 : ℂ)) := by
  have h := (continuous_im.tendsto _).comp tendsto_rpow_mul_diagonalIntegral
  rw [im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_pi_div_six] at h
  simp only [weberE_self_eq_ofReal]
  simpa only [ofReal_div, ofReal_ofNat] using
    ofReal_isEquivalent_of_tendsto (a := 7 / 6) (by ring) (h.congr fun ν ↦ by
      rw [Function.comp_apply, im_ofReal_mul, mul_right_comm, mul_comm])

end Complex
