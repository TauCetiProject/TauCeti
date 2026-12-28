/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Gaussian.RepeatedIntegral
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Gaussian.Mellin
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Wronskian

/-!
# The Laplace form of Weber's parabolic cylinder function

For `Re a > −½` and every complex `z`, Weber's function is a Laplace integral (DLMF 12.5.1):

  `U(a, z) = e^{−z²/4} / Γ(½ + a) · ∫₀^∞ t^{a−½} e^{−t²/2 − z t} dt`,

with the integral over `Set.Ioi 0`, where it converges absolutely. The right side is entire in
`z`; `e^{−z²/4}` times the integral solves Weber's equation `w′′ = (z²/4 + a) w`, because the
integral solves `w′′ − z w′ = (a + ½) w`
(`TauCeti.deriv_deriv_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi`). Its value and derivative
at `z = 0` are Gamma integrals, which Legendre's duplication formula turns into the initial
values DLMF 12.2.6–12.2.7 of `U`, so uniqueness for Weber's equation identifies the two sides.

At `a = n + ½` the integral is, up to `e^{−z²/2}/n!`, the Laplace form of the repeated Gaussian
integral `Hh_n`, which gives DLMF 12.7.7.

## Main results

* `TauCeti.parabolicCylinderU_eq_integral`: the Laplace form DLMF 12.5.1, for `−½ < Re a`.
* `TauCeti.exp_sq_div_four_mul_parabolicCylinderU_eq_integral`: the same form for
  `e^{z²/4} U(a, z)`, without the Gaussian factor in front of the integral.
* `TauCeti.parabolicCylinderU_nat_add_one_half`: `U(n + ½, z) = e^{z²/4} Hh_n(z)` for `n : ℕ`
  (DLMF 12.7.7).

## References

* *NIST Digital Library of Mathematical Functions*, [§12.5(i)](https://dlmf.nist.gov/12.5.i),
  equation 12.5.1, and [§12.7(ii)](https://dlmf.nist.gov/12.7.ii), equation 12.7.7.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 6,
  Exercise 6.1, p. 208.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, §10.5,
  equation (10.5.2), p. 290.

The proof follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ParabolicCylinder/EquationAndIntegrals.lean` (`parabolicCylinderMoment_zero` and
`parabolicCylinderU_eq_integral`), with the differentiation, integrability and differential
equation of the Laplace integral taken from
`TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral` and its value at `z = 0` from
`TauCeti.integral_cpow_mul_cexp_neg_mul_sq_Ioi`.
-/

public section

open Complex MeasureTheory Set

open scoped Real

namespace TauCeti

/-- If `L` is entire and solves `L′′ − w L′ = (a + ½) L`, then `w ↦ c e^{−w²/4} L(w)` solves
Weber's equation `f′′ = (w²/4 + a) f` (DLMF 12.2.2), and its derivative is
`c e^{−w²/4} (L′(w) − (w/2) L(w))`. -/
private theorem hasDerivAt_and_deriv_deriv_const_mul_cexp_mul {L : ℂ → ℂ} {a : ℂ} (c : ℂ)
    (hL : Differentiable ℂ L) (hode : ∀ w, deriv^[2] L w - w * deriv L w = (a + 1 / 2) * L w)
    (w : ℂ) :
    HasDerivAt (fun w => c * (cexp (-w ^ 2 / 4) * L w))
        (c * (cexp (-w ^ 2 / 4) * (deriv L w - w / 2 * L w))) w ∧
      deriv^[2] (fun w => c * (cexp (-w ^ 2 / 4) * L w)) w =
        (w ^ 2 / 4 + a) * (c * (cexp (-w ^ 2 / 4) * L w)) := by
  have hE (w : ℂ) : HasDerivAt (fun w : ℂ => cexp (-w ^ 2 / 4)) (cexp (-w ^ 2 / 4) * -(w / 2))
      w := by
    convert hasDerivAt_cexp_mul_sub_sq (-(1 / 4)) 0 w using 1 <;> ring_nf
  have hF (w : ℂ) : HasDerivAt (fun w => c * (cexp (-w ^ 2 / 4) * L w))
      (c * (cexp (-w ^ 2 / 4) * (deriv L w - w / 2 * L w))) w := by
    convert ((hE w).mul (hL w).hasDerivAt).const_mul c using 1
    ring
  refine ⟨hF w, ?_⟩
  have hF' : HasDerivAt (fun w => c * (cexp (-w ^ 2 / 4) * (deriv L w - w / 2 * L w)))
      (c * (cexp (-w ^ 2 / 4) * -(w / 2) * (deriv L w - w / 2 * L w) +
        cexp (-w ^ 2 / 4) * (deriv^[2] L w - (1 / 2 * L w + w / 2 * deriv L w)))) w := by
    have hL₂ : HasDerivAt (deriv L) (deriv^[2] L w) w := (hL.deriv w).hasDerivAt
    have hw : HasDerivAt (fun w : ℂ => w / 2 * L w) (1 / 2 * L w + w / 2 * deriv L w) w :=
      ((hasDerivAt_id' w).div_const 2).mul (hL w).hasDerivAt
    exact ((hE w).mul (hL₂.sub hw)).const_mul c
  rw [Function.iterate_succ_apply, Function.iterate_one, funext fun w => (hF w).deriv, hF'.deriv]
  linear_combination c * cexp (-w ^ 2 / 4) * hode w

/-- The initial values DLMF 12.2.6–12.2.7 of `U(2x − ½, ·)` through Legendre's duplication
formula, in the form produced by the Laplace integral at `z = 0`. -/
private theorem Gamma_two_mul_inv_mul_eq {x : ℂ} (hx : 0 < x.re) :
    (Gamma (2 * x))⁻¹ * (2 ^ x * Gamma x / 2) = √π / (2 ^ x * Gamma (x + 1 / 2)) ∧
      (Gamma (2 * x))⁻¹ * -(2 ^ (x + 1 / 2) * Gamma (x + 1 / 2) / 2) =
        -√π / (2 ^ (x - 1 / 2) * Gamma x) := by
  have hd := Gamma_mul_Gamma_add_half x
  have h₁ : Gamma (2 * x) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h₂ : Gamma x ≠ 0 := Gamma_ne_zero_of_re_pos hx
  have h₃ : Gamma (x + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpow (y : ℂ) : (2 : ℂ) ^ (x + y) * 2 ^ (x - y) * 2 ^ (1 - 2 * x) = 2 := by
    rw [← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero]
    ring_nf
    exact cpow_one 2
  have hp₀ := hpow 0
  have hp₁ := hpow (1 / 2)
  simp only [add_zero, sub_zero] at hp₀
  have h2 (y : ℂ) : (2 : ℂ) ^ y ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  have hinv := inv_mul_cancel₀ h₁
  constructor
  · rw [eq_div_iff (mul_ne_zero (h2 x) h₃)]
    linear_combination (Gamma (2 * x))⁻¹ * (2 : ℂ) ^ x * 2 ^ x / 2 * hd +
      (Gamma (2 * x))⁻¹ * Gamma (2 * x) * √π / 2 * hp₀ + √π * hinv
  · rw [eq_div_iff (mul_ne_zero (h2 _) h₂)]
    linear_combination -((Gamma (2 * x))⁻¹ * (2 : ℂ) ^ (x + 1 / 2) * 2 ^ (x - 1 / 2) / 2) * hd -
      (Gamma (2 * x))⁻¹ * Gamma (2 * x) * √π / 2 * hp₁ - √π * hinv

/-- **The Laplace form of `U`** (DLMF 12.5.1): for `−½ < Re a` and every complex `z`,
`U(a, z) = e^{−z²/4} / Γ(½ + a) · ∫₀^∞ t^{a−½} e^{−t²/2 − z t} dt`, the integral being
absolutely convergent. -/
theorem parabolicCylinderU_eq_integral {a : ℂ} (ha : -1 / 2 < a.re) (z : ℂ) :
    parabolicCylinderU a z = exp (-z ^ 2 / 4) / Gamma (1 / 2 + a) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * t) := by
  have hb : 0 < (1 / 2 : ℂ).re := by norm_num
  have hs : 0 < (a + 1 / 2).re := by simp; linarith
  have hs₁ : 0 < (a + 1 / 2 + 1).re := by simp; linarith
  set L : ℂ → ℂ := fun w => ∫ u in Ioi (0 : ℝ),
    (u : ℂ) ^ (a + 1 / 2 - 1) * cexp (-(1 / 2) * (u : ℂ) ^ 2 - w * u) with hL
  have hode (w : ℂ) : deriv^[2] L w - w * deriv L w = (a + 1 / 2) * L w := by
    have h := deriv_deriv_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hs w
    rwa [show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_mul] at h
  have hF := hasDerivAt_and_deriv_deriv_const_mul_cexp_mul (Gamma (1 / 2 + a))⁻¹
    (differentiable_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hs) hode
  -- At `z = 0` the integrals are Gaussian Mellin integrals, with `(1/2)^{-s/2} = 2^{s/2}`.
  have hM {s : ℂ} (hs : 0 < s.re) :
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-(1 / 2) * (u : ℂ) ^ 2 - 0 * u) =
        2 ^ (s / 2) * Gamma (s / 2) / 2 := by
    have h := integral_cpow_mul_cexp_neg_mul_sq_Ioi (b := ((1 / 2 : ℝ) : ℂ)) (by simp) hs
    rw [one_div, ofReal_inv, inv_cpow_ofReal_nonneg (by norm_num), cpow_neg, inv_inv,
      ofReal_ofNat] at h
    simpa only [zero_mul, sub_zero, ofReal_inv, ofReal_ofNat, one_div] using h
  have hL₀ : L 0 = 2 ^ ((a + 1 / 2) / 2) * Gamma ((a + 1 / 2) / 2) / 2 := hM hs
  have hL₁ : deriv L 0 = -(2 ^ ((a + 1 / 2 + 1) / 2) * Gamma ((a + 1 / 2 + 1) / 2) / 2) := by
    rw [(hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hs 0).deriv, ← hM hs₁,
      add_sub_cancel_right]
  simp only [hL] at hL₀ hL₁
  obtain ⟨h₀, h₁⟩ := Gamma_two_mul_inv_mul_eq (x := a / 2 + 1 / 4) (by simp; linarith)
  have key := eq_of_weber_ode (fun w => (hF w).1.differentiableAt)
    (differentiable_parabolicCylinderU a) (fun w => (hF w).2) (deriv_deriv_parabolicCylinderU a)
    (w := 0) ?_ ?_
  · have hint : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * t)) =
        L z := setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      rw [show a - 1 / 2 = a + 1 / 2 - 1 by ring, show -(t : ℂ) ^ 2 / 2 = -(1 / 2) * (t : ℂ) ^ 2 by
        ring]
    rw [← congrFun key z, hint, hL, div_eq_mul_inv]
    ring
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Complex.exp_zero, one_mul, hL₀, parabolicCylinderU_zero_right]
    rw [show (a + 1 / 2) / 2 = a / 2 + 1 / 4 by ring, show 1 / 2 + a = 2 * (a / 2 + 1 / 4) by ring,
      show 3 / 4 + a / 2 = a / 2 + 1 / 4 + 1 / 2 by ring]
    exact h₀
  · simp only [(hF 0).1.deriv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Complex.exp_zero, one_mul, zero_mul, sub_zero, hL₁,
      deriv_parabolicCylinderU_zero_right]
    rw [show (a + 1 / 2 + 1) / 2 = a / 2 + 1 / 4 + 1 / 2 by ring,
      show 1 / 2 + a = 2 * (a / 2 + 1 / 4) by ring, show a / 2 - 1 / 4 = a / 2 + 1 / 4 - 1 / 2 by
        ring, show 1 / 4 + a / 2 = a / 2 + 1 / 4 by ring]
    exact h₁

/-- **The Laplace form of `e^{z²/4} U(a, z)`** (DLMF 12.5.1): for `−½ < Re a` and every complex `z`,
`e^{z²/4} U(a, z) = Γ(½ + a)⁻¹ ∫₀^∞ t^{a−½} e^{−t²/2 − z t} dt`. -/
theorem exp_sq_div_four_mul_parabolicCylinderU_eq_integral {a : ℂ} (ha : -1 / 2 < a.re) (z : ℂ) :
    exp (z ^ 2 / 4) * parabolicCylinderU a z = (Gamma (1 / 2 + a))⁻¹ *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1 / 2) * exp (-(t : ℂ) ^ 2 / 2 - z * t) := by
  rw [parabolicCylinderU_eq_integral ha, ← mul_assoc, ← mul_div_assoc,
    exp_sq_div_four_mul_exp_neg_sq_div_four, one_div]

/-- **Hermite-type values of `U`** (DLMF 12.7.7): for every `n : ℕ` and complex `z`,
`U(n + ½, z) = e^{z²/4} Hh_n(z)`, with the repeated Gaussian integral
`Hh_n(z) = ∫₀^∞ tⁿ/n! e^{−(z+t)²/2} dt`. -/
theorem parabolicCylinderU_nat_add_one_half (n : ℕ) (z : ℂ) :
    parabolicCylinderU (n + 1 / 2) z = exp (z ^ 2 / 4) * repeatedGaussianIntegral n z := by
  rw [parabolicCylinderU_eq_integral (by simp; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) z,
    repeatedGaussianIntegral_eq_cexp_div_factorial_mul_integral,
    show (1 / 2 : ℂ) + (n + 1 / 2) = n + 1 by ring, Gamma_nat_eq_factorial, add_sub_cancel_right]
  have hint : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (n : ℂ) * exp (-(t : ℂ) ^ 2 / 2 - z * t)) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * exp (-(1 / 2) * (t : ℂ) ^ 2 - z * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      rw [cpow_natCast, show -(t : ℂ) ^ 2 / 2 = -(1 / 2) * (t : ℂ) ^ 2 by ring]
  rw [hint, ← mul_assoc, mul_div_assoc', ← Complex.exp_add]
  ring_nf

end TauCeti
