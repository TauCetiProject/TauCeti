/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Series
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.MellinTransform.UpperTail

/-!
# Derivatives of the exponential integrals in the order

This file differentiates the generalized exponential integral `E_p(z)` (`TauCeti.expIntegralE`)
and Tricomi's function `γ*(a, z)` (`Complex.tricomiIncompleteGamma`) with respect to the order
and the parameter.

## Main results

* `TauCeti.hasDerivAt_expIntegralE_left` and `TauCeti.iteratedDeriv_expIntegralE_left`:
  DLMF 8.19.15, `∂ʲE_p(z)/∂pʲ = (−1)ʲ ∫₁^∞ (ln t)ʲ e^{−zt} t^{−p} dt` for `Re z > 0` and every
  `j`; at `j = 0` this is DLMF 8.19.3 (`TauCeti.expIntegralE_eq_integral`).
* `TauCeti.hasDerivAt_tricomiIncompleteGamma_left_zero` and
  `TauCeti.deriv_tricomiIncompleteGamma_left_zero`: DLMF 8.8.14,
  `∂γ*(a, z)/∂a = −E₁(z) − ln z` at `a = 0`, for `z ∈ slitPlane`.

The derivatives in `p` come from differentiating the Laplace-type integral 8.19.3 under the
integral sign, which is the upper Mellin tail `TauCeti.hasDerivAt_integral_mul_cpow_of_isBigO`
applied to the kernels `(ln t)ʲ e^{−zt}`. For DLMF 8.8.14, the identity
`γ*(1 − p, z) = z^{p−1} − E_p(z)/Γ(1 − p)` (`TauCeti.tricomiIncompleteGamma_one_sub`) reads
`γ*(a, z) = z^{−a} − E_{1−a}(z) · a/Γ(a + 1)`, and the factor `a/Γ(a + 1)` vanishes at `a = 0`
with derivative `1`.

## References

* NIST *Digital Library of Mathematical Functions*, §8.8 and §8.19,
  <https://dlmf.nist.gov/8.19>.
-/

public section

noncomputable section

open Complex Filter Set Asymptotics MeasureTheory
open scoped Real Topology

namespace TauCeti

/-- The kernel `(ln t)ʲ e^{−zt}` decays faster than every power of `t` when `Re z > 0`. -/
private theorem isBigO_log_pow_mul_exp_neg_mul (j : ℕ) {z : ℂ} (hz : 0 < z.re) (r : ℝ) :
    (fun t : ℝ => (Real.log t : ℂ) ^ j * cexp (-(z * t))) =O[atTop] fun t => t ^ r := by
  have hlog : (fun t : ℝ => (Real.log t : ℂ) ^ j) =O[atTop] fun t => t ^ (j : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hl : 0 ≤ Real.log t := Real.log_nonneg ht
    rw [norm_pow, norm_real, Real.norm_of_nonneg hl, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (by linarith) j), one_mul]
    exact pow_le_pow_left₀ hl (Real.log_le_self (by linarith)) j
  have hexp : (fun t : ℝ => cexp (-(z * t))) =O[atTop] fun t => t ^ (r - j) := by
    have hn : (fun t : ℝ => ‖cexp (-(z * t))‖) = fun t => Real.exp (-z.re * t) := by
      funext t
      simp [Complex.norm_exp]
    rw [← isBigO_norm_left, hn]
    exact (isLittleO_exp_neg_mul_rpow_atTop hz (r - j)).isBigO
  refine (hlog.mul hexp).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← Real.rpow_add ht, add_sub_cancel]

/-- Differentiation under the integral sign in DLMF 8.19.3: for `Re z > 0` the order derivative of
`∫₁^∞ (ln t)ʲ e^{−zt} t^{−p} dt` is `−∫₁^∞ (ln t)^{j+1} e^{−zt} t^{−p} dt`. -/
private theorem hasDerivAt_integral_log_pow_mul_exp_mul_cpow (j : ℕ) {z : ℂ} (hz : 0 < z.re)
    (p : ℂ) :
    HasDerivAt
      (fun p => ∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) ^ j * cexp (-(z * t)) * (t : ℂ) ^ (-p))
      (-∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) ^ (j + 1) * cexp (-(z * t)) * (t : ℂ) ^ (-p)) p := by
  have hg : LocallyIntegrableOn (fun t : ℝ => (Real.log t : ℂ) ^ j * cexp (-(z * t))) (Ici 1) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    refine ((continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono ?_)).pow j).mul
      (by fun_prop)
    exact fun t ht => (zero_lt_one.trans_le ht).ne'
  have h := (hasDerivAt_integral_mul_cpow_of_isBigO one_pos hg
    (isBigO_log_pow_mul_exp_neg_mul j hz (p.re - 2)) (s := p - 1)
    (by rw [sub_re, one_re]; linarith)).comp_sub_const p 1
  simp only [sub_add_cancel] at h
  refine h.congr_deriv ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  ring

/-- **DLMF 8.19.15** for the first derivative: for `Re z > 0`,
`∂E_p(z)/∂p = −∫₁^∞ ln t · e^{−zt} t^{−p} dt`. -/
theorem hasDerivAt_expIntegralE_left (p : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun p => expIntegralE p z)
      (-∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) * cexp (-(z * t)) * (t : ℂ) ^ (-p)) p := by
  have h := hasDerivAt_integral_log_pow_mul_exp_mul_cpow 0 hz p
  simp only [pow_zero, one_mul, zero_add, pow_one] at h
  convert h using 2 with q
  exact expIntegralE_eq_integral q hz

/-- **DLMF 8.19.15**: for `Re z > 0` and every `j`,
`∂ʲE_p(z)/∂pʲ = (−1)ʲ ∫₁^∞ (ln t)ʲ e^{−zt} t^{−p} dt`. DLMF states it for `j ≥ 1`; at `j = 0` it
is DLMF 8.19.3. -/
theorem iteratedDeriv_expIntegralE_left (j : ℕ) (p : ℂ) {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv j (fun p => expIntegralE p z) p =
      (-1) ^ j * ∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) ^ j * cexp (-(z * t)) * (t : ℂ) ^ (-p) := by
  set F : ℕ → ℂ → ℂ := fun k p =>
    (-1) ^ k * ∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) ^ k * cexp (-(z * t)) * (t : ℂ) ^ (-p)
  have hF0 : F 0 = fun p => expIntegralE p z := by
    funext q
    simp only [F, pow_zero, one_mul]
    exact (expIntegralE_eq_integral q hz).symm
  have h := iteratedDeriv_eqOn_of_derivative_tower (F := F) isOpen_univ (n := j)
    (fun k _ q _ => ((hasDerivAt_integral_log_pow_mul_exp_mul_cpow k hz q).const_mul
      ((-1) ^ k)).congr_deriv (by simp only [F]; ring)) (mem_univ p)
  rwa [hF0] at h

/-- **DLMF 8.8.14**: for `z ∈ slitPlane`, the derivative of Tricomi's function in the parameter at
`a = 0` is `∂γ*(a, z)/∂a = −E₁(z) − ln z`. -/
theorem hasDerivAt_tricomiIncompleteGamma_left_zero {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun a => tricomiIncompleteGamma a z) (-expIntegralE 1 z - log z) 0 := by
  -- `γ*(a, z) = z^{−a} − E_{1−a}(z) · a/Γ(a + 1)`, from `γ*(1 − p, z) = z^{p−1} − E_p(z)/Γ(1 − p)`
  have hid : (fun a => tricomiIncompleteGamma a z) =
      fun a => z ^ (-a) - expIntegralE (1 - a) z * (a * (Gamma (a + 1))⁻¹) := by
    funext a
    have h := tricomiIncompleteGamma_one_sub (1 - a) hz
    rw [sub_sub_cancel, sub_sub_cancel_left] at h
    rw [h, div_eq_mul_inv]
    rcases eq_or_ne a 0 with rfl | ha
    · rw [Gamma_zero, inv_zero, zero_mul, mul_zero]
    · rw [Gamma_add_one a ha, mul_inv, mul_inv_cancel_left₀ ha]
  have h₁ : HasDerivAt (fun a : ℂ => z ^ (-a)) (z ^ (-(0 : ℂ)) * log z * (-1)) 0 :=
    (hasDerivAt_neg 0).const_cpow (Or.inl (slitPlane_ne_zero hz))
  have h₂ : DifferentiableAt ℂ (fun a => expIntegralE (1 - a) z) 0 :=
    ((differentiable_expIntegralE_left hz).comp (differentiable_id.const_sub 1)) 0
  have h₃ : HasDerivAt (fun a : ℂ => a * (Gamma (a + 1))⁻¹) 1 0 := by
    have hd : DifferentiableAt ℂ (fun a : ℂ => (Gamma (a + 1))⁻¹) 0 :=
      (differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)) 0
    refine ((hasDerivAt_id 0).mul hd.hasDerivAt).congr_deriv ?_
    simp
  rw [hid]
  convert h₁.sub (h₂.hasDerivAt.mul h₃) using 1
  simp
  ring

/-- **DLMF 8.8.14**: for `z ∈ slitPlane`, `∂γ*(a, z)/∂a = −E₁(z) − ln z` at `a = 0`. -/
theorem deriv_tricomiIncompleteGamma_left_zero {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (fun a => tricomiIncompleteGamma a z) 0 = -expIntegralE 1 z - log z :=
  (hasDerivAt_tricomiIncompleteGamma_left_zero hz).deriv

end TauCeti
