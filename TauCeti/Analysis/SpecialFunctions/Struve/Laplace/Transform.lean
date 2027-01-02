/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.Complex.Sqrt
public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import Mathlib.Analysis.Complex.SqrtDeriv
import TauCeti.Analysis.Complex.Sqrt.Sector
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.ParametricIntegral
import TauCeti.Analysis.SpecialFunctions.Complex.Log.AddSqrt
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Cos.DivOneAddSqMulCosSq
import TauCeti.Analysis.SpecialFunctions.Struve.Poisson
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Laplace transforms of the Struve functions of orders zero and one

With principal square roots and logarithms, the Struve functions `𝐇₀`, `𝐇₁` have, for `Re a > 0`,
the Laplace transforms (DLMF 11.7.13, 11.7.14)

`∫₀^∞ e^{-at} 𝐇₀(t) dt = (2/(π √(1 + a²))) log ((1 + √(1 + a²))/a)`,
`∫₀^∞ e^{-at} 𝐇₁(t) dt = 2/(πa) - (2a/(π √(1 + a²))) log ((1 + √(1 + a²))/a)`,

and the modified Struve functions `𝐋₀`, `𝐋₁` have, for `Re a > 1`, the Laplace transforms
(DLMF 11.7.15, 11.7.16)

`∫₀^∞ e^{-at} 𝐋₀(t) dt = (2/(π √(a² - 1))) arcsin (1/a)`,
`∫₀^∞ e^{-at} 𝐋₁(t) dt = (2a/(π √(a² - 1))) arcsin (1/a) - 2/(πa)`,

where the principal `arcsin (1/a)` is written `-i log ((i + √(a² - 1))/a)`. All integrals converge
absolutely; the statements use `TauCeti.HasLaplace`.

These are the cases `b = 1` and `b = i` of the transforms of `𝐇₀(bt)` and `𝐇₁(bt)` for complex `b`
with `|Im b| < Re a`, which follow from Poisson's integrals over `[0, π/2]`, the transforms of
`sin (ct)` and `cos (ct)`, and the integral of `z cos θ/(1 + z² cos² θ)`.

## Main results

* `TauCeti.hasLaplace_struveH_zero_mul`, `TauCeti.hasLaplace_struveH_one_mul`: the transforms of
  `𝐇₀(bt)` and, for `b ≠ 0`, of `𝐇₁(bt)`, for `|Im b| < Re a`.
* `TauCeti.hasLaplace_struveH_zero`, `TauCeti.hasLaplace_struveH_one`: DLMF 11.7.13, 11.7.14.
* `TauCeti.hasLaplace_struveL_zero`, `TauCeti.hasLaplace_struveL_one`: DLMF 11.7.15, 11.7.16.
* `TauCeti.isEquivalent_laplace_struveH_zero`: the leading term as real `a → +∞`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov/11.7.iv>,
  11.7.13–11.7.16; 4.23.19 for the principal arcsine.
* I. S. Gradshteyn and I. M. Ryzhik, *Table of Integrals, Series, and Products*, 7th ed.,
  Academic Press, 2007, 6.821.3–6.821.4, p. 762.

The four transforms are also proved in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/Struve/Representations/IntegralRelations.lean`. The
use of Fubini's theorem with Poisson's integral follows that file; the reduction of all four
to the kernels `sin` and `cos` with a complex `b` is different.
-/

public section

noncomputable section

open MeasureTheory Set Complex
open scoped Real

namespace TauCeti

variable {a b : ℂ}

/-! ### The Laplace transforms of `𝐇₀(bt)` and `𝐇₁(bt)` -/

/-- Laplace transforms may be taken under the integral over `[0, π/2]` for kernels bounded by
`e^{βt}` with `β < Re a`. -/
private theorem hasLaplace_integral_poissonKernel {β : ℝ} (hβ : β < a.re) {F : ℝ → ℝ → ℂ}
    {L : ℝ → ℂ} (hF : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2)
    (hb : ∀ t θ : ℝ, 0 < t → ‖F t θ‖ ≤ Real.exp (β * t)) (hL : ∀ θ, HasLaplace (F · θ) a (L θ)) :
    HasLaplace (fun t ↦ ∫ θ in (0 : ℝ)..π / 2, F t θ) a (∫ θ in (0 : ℝ)..π / 2, L θ) := by
  simp only [intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
  refine hasLaplace_integral_of_norm_le hβ (integrable_const 1) hF.aestronglyMeasurable ?_
    (.of_forall hL)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
    with p hp
  simpa using hb p.1 p.2 hp

/-- For `t > 0`, `|Im (t b cos θ)| ≤ |Im b| t`. -/
private theorem abs_im_poissonKernel_arg_le (b : ℂ) (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    |(Real.cos θ * (b * t)).im| ≤ |b.im| * t := by
  rw [mul_comm]
  exact (abs_im_mul_cos_le _ θ).trans_eq (by rw [im_mul_ofReal, abs_mul, abs_of_pos ht])

/-- **The Laplace transform of `𝐇₀(bt)`**: for `|Im b| < Re a`, with principal square root and
logarithm,
`∫₀^∞ e^{-at} 𝐇₀(bt) dt = (2/(π √(a² + b²))) log ((b + √(a² + b²))/a)`, and the integral converges
absolutely. -/
theorem hasLaplace_struveH_zero_mul (h : |b.im| < a.re) :
    HasLaplace (fun t : ℝ ↦ struveH 0 (b * t)) a
      (2 / (π * sqrt (a ^ 2 + b ^ 2)) * log ((b + sqrt (a ^ 2 + b ^ 2)) / a)) := by
  have hL := (hasLaplace_integral_poissonKernel (F := fun t θ ↦ sin (Real.cos θ * (b * t))) h
    (by fun_prop)
    (fun t θ ht ↦ (norm_sin_le_exp_abs_im _).trans
      (Real.exp_le_exp.2 (abs_im_poissonKernel_arg_le b θ ht)))
    (fun θ ↦ by
      simpa only [mul_assoc, mul_left_comm b] using
        hasLaplace_sin ((abs_im_mul_cos_le b θ).trans_lt h))).const_smul (2 / π : ℂ)
  convert hL using 1
  · funext t
    rw [Pi.smul_apply, smul_eq_mul, struveH_zero_eq_integral_sin]
    simp only [mul_comm (b * t)]
  · rw [smul_eq_mul, integral_mul_cos_div_sq_add_mul_cos_sq h]
    ring

/-- **The Laplace transform of `𝐇₁(bt)`**: for `b ≠ 0` and `|Im b| < Re a`, with principal square
root and logarithm,
`∫₀^∞ e^{-at} 𝐇₁(bt) dt = 2/(πa) - (2a/(π b √(a² + b²))) log ((b + √(a² + b²))/a)`, and the
integral converges absolutely. -/
theorem hasLaplace_struveH_one_mul (hb : b ≠ 0) (h : |b.im| < a.re) :
    HasLaplace (fun t : ℝ ↦ struveH 1 (b * t)) a
      (2 / (π * a) -
        2 * a / (π * b * sqrt (a ^ 2 + b ^ 2)) * log ((b + sqrt (a ^ 2 + b ^ 2)) / a)) := by
  have hL := ((hasLaplace_one ((abs_nonneg _).trans_lt h)).sub (hasLaplace_integral_poissonKernel
    (F := fun t θ ↦ Real.cos θ * cos (Real.cos θ * (b * t))) h (by fun_prop)
    (fun t θ ht ↦ by
      rw [norm_mul, norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)).trans
        ((norm_cos_le_exp_abs_im _).trans
          (Real.exp_le_exp.2 (abs_im_poissonKernel_arg_le b θ ht))))
    (fun θ ↦ by
      simpa only [Pi.smul_def, smul_eq_mul, mul_assoc, mul_left_comm b] using
        (hasLaplace_cos ((abs_im_mul_cos_le b θ).trans_lt h)).const_smul
          (Real.cos θ : ℂ)))).const_smul (2 / π : ℂ)
  have hint : ∫ θ in (0 : ℝ)..π / 2, Real.cos θ * (a / (a ^ 2 + (b * Real.cos θ) ^ 2)) =
      a / b * (log ((b + sqrt (a ^ 2 + b ^ 2)) / a) / sqrt (a ^ 2 + b ^ 2)) := by
    rw [← integral_mul_cos_div_sq_add_mul_cos_sq h, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    field_simp
  convert hL using 1
  · funext t
    rw [Pi.smul_apply, smul_eq_mul, struveH_one_eq_integral_cos, Pi.sub_apply]
    simp only [mul_comm (b * t)]
  · rw [hint, smul_eq_mul]
    ring

/-! ### The Laplace transforms of `𝐇₀`, `𝐇₁`, `𝐋₀` and `𝐋₁` -/

/-- **The Laplace transform of `𝐇₀`** (DLMF 11.7.13): for `Re a > 0`, with principal square root
and logarithm,
`∫₀^∞ e^{-at} 𝐇₀(t) dt = (2/(π √(1 + a²))) log ((1 + √(1 + a²))/a)`, and the integral converges
absolutely. -/
theorem hasLaplace_struveH_zero (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ ↦ struveH 0 t) a
      (2 / (π * sqrt (1 + a ^ 2)) * log ((1 + sqrt (1 + a ^ 2)) / a)) := by
  have h := hasLaplace_struveH_zero_mul (b := 1) (by simpa using ha)
  rw [one_pow, add_comm (a ^ 2)] at h
  simpa only [one_mul] using h

/-- **The Laplace transform of `𝐇₁`** (DLMF 11.7.14): for `Re a > 0`, with principal square root
and logarithm,
`∫₀^∞ e^{-at} 𝐇₁(t) dt = 2/(πa) - (2a/(π √(1 + a²))) log ((1 + √(1 + a²))/a)`, and the integral
converges absolutely. -/
theorem hasLaplace_struveH_one (ha : 0 < a.re) :
    HasLaplace (fun t : ℝ ↦ struveH 1 t) a
      (2 / (π * a) - 2 * a / (π * sqrt (1 + a ^ 2)) * log ((1 + sqrt (1 + a ^ 2)) / a)) := by
  have h := hasLaplace_struveH_one_mul one_ne_zero (by simpa using ha)
  rw [one_pow, add_comm (a ^ 2)] at h
  simpa only [one_mul, mul_one] using h

/-- **The Laplace transform of `𝐋₀`** (DLMF 11.7.15): for `Re a > 1`, with principal square root
and logarithm,
`∫₀^∞ e^{-at} 𝐋₀(t) dt = (2/(π √(a² - 1))) (-i log ((i + √(a² - 1))/a))`, and the integral
converges absolutely. The last factor is the principal value of `arcsin (1/a)`. -/
theorem hasLaplace_struveL_zero (ha : 1 < a.re) :
    HasLaplace (fun t : ℝ ↦ struveL 0 t) a
      (2 / (π * sqrt (a ^ 2 - 1)) * (-I * log ((I + sqrt (a ^ 2 - 1)) / a))) := by
  have h := (hasLaplace_struveH_zero_mul (b := I) (by simpa using ha)).const_smul (-I)
  rw [I_sq, ← sub_eq_add_neg] at h
  convert (hasLaplace_congr_Ioi fun t ht ↦ ?_).1 h using 1
  · rw [smul_eq_mul]
    ring
  · simp [struveL_ofReal_eq_mul_struveH_I_mul 0 ht]

/-- **The Laplace transform of `𝐋₁`** (DLMF 11.7.16): for `Re a > 1`, with principal square root
and logarithm,
`∫₀^∞ e^{-at} 𝐋₁(t) dt = (2a/(π √(a² - 1))) (-i log ((i + √(a² - 1))/a)) - 2/(πa)`, and the
integral converges absolutely. The factor `-i log (…)` is the principal value of `arcsin (1/a)`. -/
theorem hasLaplace_struveL_one (ha : 1 < a.re) :
    HasLaplace (fun t : ℝ ↦ struveL 1 t) a
      (2 * a / (π * sqrt (a ^ 2 - 1)) * (-I * log ((I + sqrt (a ^ 2 - 1)) / a)) -
        2 / (π * a)) := by
  have h := (hasLaplace_struveH_one_mul I_ne_zero (by simpa using ha)).neg
  rw [I_sq, ← sub_eq_add_neg, neg_sub] at h
  convert (hasLaplace_congr_Ioi fun t ht ↦ ?_).1 h using 1
  · rw [← inv_I]
    ring
  · rw [struveL_ofReal_eq_mul_struveH_I_mul 1 ht, show -I * 1 * π / 2 = -π / 2 * I by ring,
      exp_neg_pi_div_two_mul_I,
      Pi.neg_apply]
    linear_combination -struveH 1 (I * t) * I_sq

open Filter Asymptotics
open scoped Topology

/-- As the real parameter tends to infinity, the transform of `𝐇₀` is asymptotic to the
transform of its leading term `2t/π`. -/
theorem isEquivalent_laplace_struveH_zero :
    (fun a : ℝ ↦ ∫ t : ℝ in Ioi 0, exp (-(a : ℂ) * t) • struveH 0 t) ~[atTop]
      (fun a : ℝ ↦ 2 / (π * (a : ℂ) ^ 2)) := by
  have hi : Tendsto (fun a : ℝ ↦ 1 / (a : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa [Function.comp_def] using
        (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop 0] with a ha
      exact div_ne_zero one_ne_zero (ofReal_ne_zero.2 ha.ne')
  have hl := (hasDerivAt_iff_tendsto_slope_zero.1
    (hasDerivAt_log_add_sqrt_one_add_sq (z := 0) (by simp))).comp hi
  simp only [Function.comp_def, zero_add, zero_pow (by decide : 2 ≠ 0), add_zero, sqrt_one,
    log_one, sub_zero, inv_one, smul_eq_mul] at hl
  have hs : Tendsto (fun a : ℝ ↦ sqrt (1 + (1 / (a : ℂ)) ^ 2)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℂ)) |>.add (hi.mono_right nhdsWithin_le_nhds |>.pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at h
    simpa [Function.comp_def] using
      (continuousAt_sqrt (z := 1) (.inl (by simp))).tendsto.comp h
  have hlim := hl.div hs one_ne_zero
  rw [div_one] at hlim
  refine isEquivalent_of_tendsto_one (hlim.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with a ha
  have ha₀ : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hroot := sqrt_one_add_div_sq (z := (a : ℂ)) (w := 1) (by simpa using ha)
  rw [one_pow, add_comm ((a : ℂ) ^ 2)] at hroot
  simp only [Pi.div_apply]
  rw [(hasLaplace_struveH_zero (a := a) ha).integral_eq, hroot, ← add_div]
  field_simp

end TauCeti
