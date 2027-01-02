/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Complex

import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.Data.Nat.Factorial.Field
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Repeated integrals of the Gaussian

This file defines the repeated Gaussian integrals

$$
\mathrm{Hh}_n(z) = \int_0^\infty \frac{t^n}{n!}\, e^{-(z+t)^2/2}\, dt, \qquad n \in \mathbb{N},
$$

for complex `z`, and develops their basic theory. The integral runs along the horizontal ray
`z + t`, `t ≥ 0`, from `z` towards `+∞`. Writing `Hh_{-1}(z)` for `e^{-z²/2}`, the integral `Hh_n`
is the `(n + 1)`-fold repeated integral of `Hh_{-1}` along this ray:
`Hh_{n+1}(z) = ∫₀^∞ Hh_n(z + t) dt`. The integrals converge absolutely for every `n` and `z`,
and each `Hh_n` is entire with `Hh₀′(z) = -e^{-z²/2}` and `Hh_{n+1}′(z) = -Hh_n(z)`. They satisfy
`Hh₁(z) = e^{-z²/2} - z Hh₀(z)` and the three-term recurrence
`(n + 2) Hh_{n+2}(z) = Hh_n(z) - z Hh_{n+1}(z)`. At the origin
`Hh_n(0) = 2^{(n-1)/2} Γ((n + 1)/2) / n!`, and `Hh_n(x)` is real and positive for real `x`,
with `Hh₀(x) = √(π/2) erfc(x/√2)`. The `k`-th derivative of `Hh_{n+k}` is `(-1)ᵏ Hh_n`, and the
`k`-th derivative of the weighted function `e^{z²/2} Hh_n(z)` is
`(-1)ᵏ (n + k)!/n! e^{z²/2} Hh_{n+k}(z)`.

These functions enter the theory of parabolic cylinder functions through DLMF 12.7.7, which
expresses the half-integer values of `U` as `U(n + ½, z) = e^{z²/4} Hh_n(z)`. That identity is
not proved here: this file develops `Hh_n` itself, from the defining integral alone.

## Main declarations

* `TauCeti.repeatedGaussianIntegral`: the repeated Gaussian integral `Hh_n(z)`.
* `TauCeti.integrableOn_repeatedGaussianIntegral_integrand`: the defining integral converges
  absolutely.
* `TauCeti.repeatedGaussianIntegral_eq_cexp_div_factorial_mul_integral`: the Laplace form
  `Hh_n(z) = e^{-z²/2}/n! ∫₀^∞ tⁿ e^{-t²/2 - zt} dt`.
* `TauCeti.hasDerivAt_repeatedGaussianIntegral_zero`,
  `TauCeti.hasDerivAt_repeatedGaussianIntegral_succ`,
  `TauCeti.differentiable_repeatedGaussianIntegral`: the derivatives, and entirety.
* `TauCeti.repeatedGaussianIntegral_one`, `TauCeti.repeatedGaussianIntegral_add_two`: the
  recurrences.
* `TauCeti.norm_repeatedGaussianIntegral_le`: Gaussian decay `‖Hh_n(z)‖ ≤ e^{(y² - x²)/2} Hh_n(0)`
  for `z = x + iy` with `x ≥ 0`.
* `TauCeti.integrableOn_repeatedGaussianIntegral_add`,
  `TauCeti.repeatedGaussianIntegral_succ_eq_integral`: the repeated-integral characterization
  `Hh_{n+1}(z) = ∫₀^∞ Hh_n(z + t) dt`.
* `TauCeti.repeatedGaussianIntegral_zero_right`, `TauCeti.repeatedGaussianIntegral_zero_zero`:
  the value at the origin.
* `TauCeti.repeatedGaussianIntegral_ofReal`, `TauCeti.repeatedGaussianIntegral_ofReal_im`,
  `TauCeti.repeatedGaussianIntegral_ofReal_pos`: the real integral on the real line, its reality
  and positivity.
* `TauCeti.hasDerivAt_re_repeatedGaussianIntegral_zero`,
  `TauCeti.hasDerivAt_re_repeatedGaussianIntegral_succ`: the real-line derivatives
  `Hh₀′(x) = -e^{-x²/2}` and `Hh_{n+1}′(x) = -Hh_n(x)`.
* `TauCeti.iteratedDeriv_repeatedGaussianIntegral`,
  `TauCeti.iteratedDeriv_re_repeatedGaussianIntegral`: `(d/dz)ᵏ Hh_{n+k} = (-1)ᵏ Hh_n`, and its
  real-line form.
* `TauCeti.iteratedDeriv_cexp_mul_repeatedGaussianIntegral`,
  `TauCeti.iteratedDeriv_exp_mul_re_repeatedGaussianIntegral`: the derivatives of the weighted
  functions `e^{z²/2} Hh_n(z)` and `e^{x²/2} Hh_n(x)`.
* `TauCeti.repeatedGaussianIntegral_zero_ofReal_eq_erfc`: `Hh₀(x) = √(π/2) erfc(x/√2)` for real
  `x`, with `TauCeti.Real.erfc`.
* `TauCeti.repeatedGaussianIntegral_zero_eq_erfc`: `Hh₀(z) = √(π/2) erfc(z/√2)` for every
  complex `z`, with `Complex.erfc`.
* `TauCeti.norm_repeatedGaussianIntegral_le_exp_mul_re`: `‖Hh_n(z)‖ ≤ e^{(Im z)²/2} Hh_n(Re z)`
  for every complex `z`.
* `TauCeti.factorial_succ_mul_repeatedGaussianIntegral_zero`:
  `(n + 1)! Hh_{n+1}(0) Hh_n(0) = √(π/2)`.
* `TauCeti.tendsto_norm_repeatedGaussianIntegral_div_atTop`: `‖Hh_n(z)‖ / Hh_n(0) → 0` as
  `n → ∞` for `Re z > 0`.
* `TauCeti.re_repeatedGaussianIntegral_succ_mul_conj_of_re_eq_zero`: on the imaginary axis,
  `(n + 1)! Re(Hh_{n+1}(z) conj(Hh_n(z))) = √(π/2) e^{(Im z)²/2}`.
* `TauCeti.re_repeatedGaussianIntegral_succ_mul_conj_pos`,
  `TauCeti.repeatedGaussianIntegral_ne_zero_of_re_nonneg`,
  `TauCeti.re_repeatedGaussianIntegral_succ_div_pos`: in the closed right half-plane `Re z ≥ 0`,
  `Hh_n(z) ≠ 0` and `Re(Hh_{n+1}(z) / Hh_n(z)) > 0`.

## Implementation notes

In the Laplace form, the derivative comes from the half-line Gaussian–Laplace integrals of
`TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral`. Both recurrences come from
integrating the derivative of `t ↦ w(t) e^{-(z+t)²/2}` over `(0, ∞)` for the weight
`w(t) = tᵏ/k!`, which gives minus its value at `t = 0`. Differentiating the Gaussian factor
contributes `-(z Hh_k(z) + (k + 1) Hh_{k+1}(z))` in either case; the weight contributes `0` for
`k = 0` and `Hh_n(z)` for `k = n + 1`. Both sides of the complex `erfc` formula have the same
derivative `-e^{-z²/2}` and the same value at zero. Restricting to real arguments gives the
real formula. The real-line derivative ladders are the real parts of the complex ones
(`Differentiable.iteratedDeriv_re_comp_ofReal`).

## References

* *NIST Digital Library of Mathematical Functions*, [§12.7(ii)](https://dlmf.nist.gov/12.7.ii)
  and [§7.18](https://dlmf.nist.gov/7.18).
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped Nat Real Topology ComplexConjugate

namespace TauCeti

/-- The **repeated Gaussian integral** `Hh_n(z) = ∫₀^∞ tⁿ/n! e^{-(z+t)²/2} dt`, indexed by
`n : ℕ`; DLMF 12.7.7 writes the parabolic cylinder function `U(n + ½, z)` as `e^{z²/4} Hh_n(z)`.
The integral runs along the horizontal ray `z + t`, `t ≥ 0`. The notation `Hh_{-1}(z)`
abbreviates `e^{-z²/2}` and is not part of this family. -/
def repeatedGaussianIntegral (n : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n / n ! * cexp (-((z + t) ^ 2) / 2)

/-- The defining integral of `Hh_n(z)`. -/
theorem repeatedGaussianIntegral_def (n : ℕ) (z : ℂ) :
    repeatedGaussianIntegral n z =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n / n ! * cexp (-((z + t) ^ 2) / 2) := (rfl)

/-- The integrand of `Hh_n(z)` in Laplace form. -/
private theorem pow_div_factorial_mul_cexp_eq (n : ℕ) (z : ℂ) (t : ℝ) :
    (t : ℂ) ^ n / n ! * cexp (-((z + t) ^ 2) / 2) =
      cexp (-z ^ 2 / 2) / n ! * ((t : ℂ) ^ n * cexp (-(1 / 2) * (t : ℂ) ^ 2 - z * t)) := by
  -- Split the exponent so that `Complex.exp_add` factors out `e^{-z²/2}`.
  have hexp : -((z + t) ^ 2) / 2 = -z ^ 2 / 2 + (-(1 / 2) * (t : ℂ) ^ 2 - z * t) := by ring
  rw [hexp, Complex.exp_add]
  ring

/-- On the real line the integrand of `Hh_n(x)` is the cast of a real function. -/
private theorem pow_div_factorial_mul_cexp_ofReal (n : ℕ) (x t : ℝ) :
    (t : ℂ) ^ n / n ! * cexp (-(((x : ℂ) + t) ^ 2) / 2) =
      ((t ^ n / n ! * Real.exp (-((x + t) ^ 2) / 2) : ℝ) : ℂ) := by
  push_cast [Complex.ofReal_exp]
  ring_nf

/-- The defining integral of `Hh_n(z)` converges absolutely, for every `n` and `z`. -/
theorem integrableOn_repeatedGaussianIntegral_integrand (n : ℕ) (z : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ n / n ! * cexp (-((z + t) ^ 2) / 2)) (Ioi 0) := by
  have h := (integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi (b := 1 / 2) (s := n + 1)
    (by norm_num) (by rw [add_re, natCast_re, one_re]; positivity) z).const_mul
    (cexp (-z ^ 2 / 2) / n !)
  refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
  rw [pow_div_factorial_mul_cexp_eq, add_sub_cancel_right, cpow_natCast]

/-- On the real line, the real integrand `t ↦ tⁿ/n! e^{-(x+t)²/2}` of `Hh_n(x)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_repeatedGaussianIntegral_integrand_ofReal (n : ℕ) (x : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ n / n ! * Real.exp (-((x + t) ^ 2) / 2)) (Ioi 0) := by
  refine ((integrableOn_repeatedGaussianIntegral_integrand n x).re).congr_fun (fun t _ => ?_)
    measurableSet_Ioi
  simp only [pow_div_factorial_mul_cexp_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

/-- The Laplace form `Hh_n(z) = e^{-z²/2}/n! ∫₀^∞ tⁿ e^{-t²/2 - zt} dt`. -/
theorem repeatedGaussianIntegral_eq_cexp_div_factorial_mul_integral (n : ℕ) (z : ℂ) :
    repeatedGaussianIntegral n z = cexp (-z ^ 2 / 2) / n ! *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * cexp (-(1 / 2) * (t : ℂ) ^ 2 - z * t) := by
  rw [repeatedGaussianIntegral_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => pow_div_factorial_mul_cexp_eq n z t

/-- The derivative `Hh_n′(z) = -(z Hh_n(z) + (n + 1) Hh_{n+1}(z))`, in terms of `Hh_n` and
`Hh_{n+1}`. -/
theorem hasDerivAt_repeatedGaussianIntegral (n : ℕ) (z : ℂ) :
    HasDerivAt (repeatedGaussianIntegral n)
      (-(z * repeatedGaussianIntegral n z + (n + 1) * repeatedGaussianIntegral (n + 1) z)) z := by
  have hL := hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi (b := 1 / 2)
    (s := n + 1) (by norm_num) (by rw [add_re, natCast_re, one_re]; positivity) z
  simp only [add_sub_cancel_right, cpow_natCast] at hL
  have hE : HasDerivAt (fun w : ℂ => cexp (-w ^ 2 / 2)) (cexp (-z ^ 2 / 2) * -z) z := by
    convert Complex.hasDerivAt_cexp_mul_sub_sq (-(1 / 2)) 0 z using 1
    · exact funext fun w => by ring_nf
    · ring_nf
  have hfun : repeatedGaussianIntegral n = fun w => cexp (-w ^ 2 / 2) / n ! *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * cexp (-(1 / 2) * (t : ℂ) ^ 2 - w * t) :=
    funext (repeatedGaussianIntegral_eq_cexp_div_factorial_mul_integral n)
  rw [hfun]
  convert (hE.div_const (n ! : ℂ)).mul hL using 1
  beta_reduce
  rw [repeatedGaussianIntegral_eq_cexp_div_factorial_mul_integral]
  have hcpow : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℂ) + 1) *
      cexp (-(1 / 2) * (t : ℂ) ^ 2 - z * t)) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (n + 1) * cexp (-(1 / 2) * (t : ℂ) ^ 2 - z * t) := by
    simp_rw [← Nat.cast_add_one, cpow_natCast]
  rw [hcpow, div_mul_eq_mul_div (cexp (-z ^ 2 / 2)) ((n + 1) ! : ℂ),
    Nat.natCast_add_one_mul_div_factorial_succ]
  ring

/-- Differentiating the Gaussian factor of the integrand of `Hh_k(z)`:
`tᵏ/k! · (-(z + t)) e^{-(z+t)²/2}` is `-(z (tᵏ/k!) + (k + 1) tᵏ⁺¹/(k + 1)!) e^{-(z+t)²/2}`. -/
private theorem pow_div_factorial_mul_cexp_mul_neg_add (k : ℕ) (z : ℂ) (t : ℝ) :
    (t : ℂ) ^ k / k ! * (cexp (-((z + t) ^ 2) / 2) * -(z + t)) =
      -(z * ((t : ℂ) ^ k / k ! * cexp (-((z + t) ^ 2) / 2)) +
        (k + 1) * ((t : ℂ) ^ (k + 1) / (k + 1) ! * cexp (-((z + t) ^ 2) / 2))) := by
  rw [div_mul_eq_mul_div ((t : ℂ) ^ (k + 1)), Nat.natCast_add_one_mul_div_factorial_succ]
  ring

/-- **Integration by parts against the Gaussian.** Let `p` be the derivative of the weight
`t ↦ tᵏ/k!` on the real line, with `p(t) e^{-(z+t)²/2}` integrable on `(0, ∞)`. Then
`∫₀^∞ p(t) e^{-(z+t)²/2} dt = z Hh_k(z) + (k + 1) Hh_{k+1}(z) - 0ᵏ/k! e^{-z²/2}`. -/
private theorem integral_Ioi_mul_cexp_eq (k : ℕ) (z : ℂ) {p : ℝ → ℂ}
    (hp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) ^ k / k !) (p t) t)
    (hint : IntegrableOn (fun t => p t * cexp (-((z + t) ^ 2) / 2)) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), p t * cexp (-((z + t) ^ 2) / 2) =
      z * repeatedGaussianIntegral k z + (k + 1) * repeatedGaussianIntegral (k + 1) z -
        (0 : ℂ) ^ k / k ! * cexp (-z ^ 2 / 2) := by
  set g : ℕ → ℝ → ℂ := fun k t => (t : ℂ) ^ k / k ! * cexp (-((z + t) ^ 2) / 2) with hg
  have hi : ∀ k, IntegrableOn (g k) (Ioi 0) := fun k =>
    integrableOn_repeatedGaussianIntegral_integrand k z
  have hA : IntegrableOn (fun t => z * g k t + (k + 1 : ℂ) * g (k + 1) t) (Ioi 0) :=
    ((hi _).const_mul z).add ((hi _).const_mul _)
  -- The Gaussian factor is the translated quadratic exponential with `a = -1/2`, `b = -z`.
  have hG (w : ℂ) : HasDerivAt (fun v : ℂ => cexp (-((z + v) ^ 2) / 2))
      (cexp (-((z + w) ^ 2) / 2) * -(z + w)) w := by
    convert Complex.hasDerivAt_cexp_mul_sub_sq (-(1 / 2)) (-z) w using 1
    · exact funext fun v => by ring_nf
    · ring_nf
  have hderiv (t : ℝ) : HasDerivAt (g k)
      (p t * cexp (-((z + t) ^ 2) / 2) - (z * g k t + (k + 1) * g (k + 1) t)) t := by
    have h := (hp t).mul (hG t).comp_ofReal
    rw [pow_div_factorial_mul_cexp_mul_neg_add, ← sub_eq_add_neg] at h
    exact h
  have h := integral_Ioi_of_hasDerivAt_of_integrableOn (hderiv 0).continuousAt.continuousWithinAt
    (fun t _ => hderiv t) (hint.sub hA) (hi k)
  rw [integral_sub hint hA, integral_add ((hi _).const_mul z) ((hi _).const_mul _),
    integral_const_mul, integral_const_mul] at h
  simp only [hg, ← repeatedGaussianIntegral_def, Complex.ofReal_zero, add_zero] at h
  linear_combination h

/-- The first recurrence `Hh₁(z) = e^{-z²/2} - z Hh₀(z)`. -/
theorem repeatedGaussianIntegral_one (z : ℂ) :
    repeatedGaussianIntegral 1 z = cexp (-z ^ 2 / 2) - z * repeatedGaussianIntegral 0 z := by
  -- The weight `t⁰/0! = 1` is constant.
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 0 / (0 ! : ℕ)) 0 t := by
    simpa using hasDerivAt_const t (1 : ℂ)
  have h := integral_Ioi_mul_cexp_eq 0 z hp (by simp)
  simp only [zero_mul, integral_zero, CharP.cast_eq_zero, zero_add, one_mul, pow_zero,
    Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self] at h
  linear_combination -h

/-- The three-term recurrence `(n + 2) Hh_{n+2}(z) = Hh_n(z) - z Hh_{n+1}(z)`. -/
theorem repeatedGaussianIntegral_add_two (n : ℕ) (z : ℂ) :
    (n + 2 : ℂ) * repeatedGaussianIntegral (n + 2) z =
      repeatedGaussianIntegral n z - z * repeatedGaussianIntegral (n + 1) z := by
  -- The weight `tⁿ⁺¹/(n + 1)!` has derivative `tⁿ/n!`.
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (n + 1) / (n + 1 : ℕ) !)
      ((t : ℂ) ^ n / n !) t := by
    have h := ((hasDerivAt_pow (n + 1) (t : ℂ)).div_const ((n + 1 : ℕ) ! : ℂ)).comp_ofReal
    convert h using 1
    rw [Nat.add_sub_cancel, Nat.cast_succ, mul_div_assoc,
      Nat.natCast_add_one_mul_div_factorial_succ]
  have h := integral_Ioi_mul_cexp_eq (n + 1) z hp
    (integrableOn_repeatedGaussianIntegral_integrand n z)
  rw [← repeatedGaussianIntegral_def] at h
  simp only [Nat.cast_add, Nat.cast_one, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, zero_div, zero_mul, sub_zero] at h
  linear_combination -h

/-- `Hh₀′(z) = -e^{-z²/2}`. -/
theorem hasDerivAt_repeatedGaussianIntegral_zero (z : ℂ) :
    HasDerivAt (repeatedGaussianIntegral 0) (-cexp (-z ^ 2 / 2)) z := by
  convert hasDerivAt_repeatedGaussianIntegral 0 z using 1
  rw [repeatedGaussianIntegral_one]
  push_cast
  ring

/-- `Hh_{n+1}′(z) = -Hh_n(z)`. -/
theorem hasDerivAt_repeatedGaussianIntegral_succ (n : ℕ) (z : ℂ) :
    HasDerivAt (repeatedGaussianIntegral (n + 1)) (-repeatedGaussianIntegral n z) z := by
  convert hasDerivAt_repeatedGaussianIntegral (n + 1) z using 1
  push_cast
  linear_combination repeatedGaussianIntegral_add_two n z

/-- Each repeated Gaussian integral `Hh_n` is entire. -/
@[fun_prop]
theorem differentiable_repeatedGaussianIntegral (n : ℕ) :
    Differentiable ℂ (repeatedGaussianIntegral n) :=
  fun z => (hasDerivAt_repeatedGaussianIntegral n z).differentiableAt

/-- `Hh₀′ = -e^{-z²/2}`, as a function. -/
@[simp]
theorem deriv_repeatedGaussianIntegral_zero :
    deriv (repeatedGaussianIntegral 0) = fun z => -cexp (-z ^ 2 / 2) :=
  funext fun z => (hasDerivAt_repeatedGaussianIntegral_zero z).deriv

/-- `Hh_{n+1}′ = -Hh_n`, as a function. -/
@[simp]
theorem deriv_repeatedGaussianIntegral_succ (n : ℕ) :
    deriv (repeatedGaussianIntegral (n + 1)) = -repeatedGaussianIntegral n :=
  funext fun z => (hasDerivAt_repeatedGaussianIntegral_succ n z).deriv

/-- On the real line, `Hh_n(x)` is the real integral `∫₀^∞ tⁿ/n! e^{-(x+t)²/2} dt`. -/
theorem repeatedGaussianIntegral_ofReal (n : ℕ) (x : ℝ) :
    repeatedGaussianIntegral n x =
      ((∫ t in Ioi (0 : ℝ), t ^ n / n ! * Real.exp (-((x + t) ^ 2) / 2) : ℝ) : ℂ) := by
  rw [repeatedGaussianIntegral_def, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => pow_div_factorial_mul_cexp_ofReal n x t

/-- `Hh_n(x)` is real for real `x`. -/
@[simp]
theorem repeatedGaussianIntegral_ofReal_im (n : ℕ) (x : ℝ) :
    (repeatedGaussianIntegral n x).im = 0 := by
  rw [repeatedGaussianIntegral_ofReal, Complex.ofReal_im]

/-- **Gaussian decay of `Hh_n`.** For `z = x + iy` with `x ≥ 0`,
`‖Hh_n(z)‖ ≤ e^{(y² - x²)/2} Hh_n(0)`. -/
theorem norm_repeatedGaussianIntegral_le (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖repeatedGaussianIntegral n z‖ ≤
      Real.exp ((z.im ^ 2 - z.re ^ 2) / 2) * (repeatedGaussianIntegral n 0).re := by
  have hb := (integrableOn_repeatedGaussianIntegral_integrand_ofReal n 0).const_mul
    (Real.exp ((z.im ^ 2 - z.re ^ 2) / 2))
  rw [← Complex.ofReal_zero, repeatedGaussianIntegral_ofReal, Complex.ofReal_re,
    ← integral_const_mul, repeatedGaussianIntegral_def]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (integrableOn_repeatedGaussianIntegral_integrand n z).norm hb measurableSet_Ioi
    fun t (ht : 0 < t) => ?_)
  have hre : (-((z + t) ^ 2) / 2).re = (z.im ^ 2 - (z.re + t) ^ 2) / 2 := by
    simp only [div_ofNat_re, neg_re, sq, mul_re, add_re, add_im, ofReal_re, ofReal_im, add_zero]
    ring
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
    norm_natCast, Complex.norm_exp, hre]
  rw [mul_left_comm, ← Real.exp_add]
  gcongr
  nlinarith [mul_nonneg hz ht.le]

/-- Gaussian decay of `t ↦ Hh_n(z + t)` along the horizontal ray, beyond `t = |Re z|`. -/
private theorem norm_repeatedGaussianIntegral_add_le (n : ℕ) (z : ℂ) {t : ℝ}
    (ht : |z.re| ≤ t) :
    ‖repeatedGaussianIntegral n (z + t)‖ ≤ Real.exp (z.im ^ 2 / 2) *
      (repeatedGaussianIntegral n 0).re * Real.exp (-(1 / 2) * (t + z.re) ^ 2) := by
  have h := norm_repeatedGaussianIntegral_le n (z := z + t)
    (by simp only [add_re, ofReal_re]; linarith [neg_abs_le z.re])
  simp only [add_re, add_im, ofReal_re, ofReal_im, add_zero] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_right_comm, ← Real.exp_add]
  ring_nf

/-- The function `t ↦ Hh_n(z + t)` along the horizontal ray from `z` is integrable on
`(0, ∞)`. -/
theorem integrableOn_repeatedGaussianIntegral_add (n : ℕ) (z : ℂ) :
    IntegrableOn (fun t : ℝ => repeatedGaussianIntegral n (z + t)) (Ioi 0) := by
  have hc : Continuous fun t : ℝ => repeatedGaussianIntegral n (z + t) :=
    (differentiable_repeatedGaussianIntegral n).continuous.comp (by fun_prop)
  rw [← Ioc_union_Ioi_eq_Ioi (abs_nonneg z.re), integrableOn_union]
  refine ⟨hc.integrableOn_Ioc, ?_⟩
  have hg : Integrable fun t : ℝ => Real.exp (-(1 / 2) * (t + z.re) ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_add_right z.re
  have hb := (hg.const_mul (Real.exp (z.im ^ 2 / 2) * (repeatedGaussianIntegral n 0).re))
  refine hb.integrableOn.mono' hc.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : |z.re| < t) => ?_))
  exact norm_repeatedGaussianIntegral_add_le n z ht.le

/-- **`Hh_{n+1}` is the integral of `Hh_n` along the ray**: `Hh_{n+1}(z) = ∫₀^∞ Hh_n(z + t) dt`. -/
theorem repeatedGaussianIntegral_succ_eq_integral (n : ℕ) (z : ℂ) :
    repeatedGaussianIntegral (n + 1) z =
      ∫ t in Ioi (0 : ℝ), repeatedGaussianIntegral n (z + t) := by
  have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ => repeatedGaussianIntegral (n + 1) (z + t))
      (-repeatedGaussianIntegral n (z + t)) t :=
    ((hasDerivAt_repeatedGaussianIntegral_succ n (z + t)).comp_const_add z t).comp_ofReal
  have h := integral_Ioi_of_hasDerivAt_of_integrableOn (hderiv 0).continuousAt.continuousWithinAt
    (fun t _ => hderiv t)
    (integrableOn_repeatedGaussianIntegral_add n z).neg
    (integrableOn_repeatedGaussianIntegral_add (n + 1) z)
  rw [integral_neg, Complex.ofReal_zero, add_zero, neg_inj] at h
  exact h.symm

/-- The higher-derivative ladder: the `k`-th derivative of `Hh_{n+k}` is `(-1)ᵏ Hh_n`. -/
theorem iteratedDeriv_repeatedGaussianIntegral (n k : ℕ) :
    iteratedDeriv k (repeatedGaussianIntegral (n + k)) =
      fun z : ℂ => (-1) ^ k * repeatedGaussianIntegral n z := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hk : n + (k + 1) = n + 1 + k := by omega
    rw [iteratedDeriv_succ, hk, ih (n + 1)]
    funext z
    rw [((hasDerivAt_repeatedGaussianIntegral_succ n z).const_mul ((-1 : ℂ) ^ k)).deriv,
      pow_succ]
    ring

/-- On the real line, `x ↦ Hh₀(x)` has derivative `-e^{-x²/2}`. -/
theorem hasDerivAt_re_repeatedGaussianIntegral_zero (x : ℝ) :
    HasDerivAt (fun y : ℝ => (repeatedGaussianIntegral 0 y).re) (-Real.exp (-x ^ 2 / 2)) x := by
  have h := (hasDerivAt_repeatedGaussianIntegral_zero x).real_of_complex
  have hx : cexp (-(x : ℂ) ^ 2 / 2) = ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]
    ring_nf
  rwa [hx, neg_re, Complex.ofReal_re] at h

/-- On the real line, `x ↦ Hh_{n+1}(x)` has derivative `-Hh_n(x)`. -/
theorem hasDerivAt_re_repeatedGaussianIntegral_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (repeatedGaussianIntegral (n + 1) y).re)
      (-(repeatedGaussianIntegral n x).re) x := by
  simpa using (hasDerivAt_repeatedGaussianIntegral_succ n x).real_of_complex

/-- On the real line, the derivative of `x ↦ Hh₀(x)` is `-e^{-x²/2}`, as a function. -/
@[simp]
theorem deriv_re_repeatedGaussianIntegral_zero :
    deriv (fun y : ℝ => (repeatedGaussianIntegral 0 y).re) = fun x => -Real.exp (-x ^ 2 / 2) :=
  funext fun x => (hasDerivAt_re_repeatedGaussianIntegral_zero x).deriv

/-- On the real line, the derivative of `x ↦ Hh_{n+1}(x)` is `-Hh_n(x)`, as a function. -/
@[simp]
theorem deriv_re_repeatedGaussianIntegral_succ (n : ℕ) :
    deriv (fun y : ℝ => (repeatedGaussianIntegral (n + 1) y).re) =
      fun x : ℝ => -(repeatedGaussianIntegral n x).re :=
  funext fun x => (hasDerivAt_re_repeatedGaussianIntegral_succ n x).deriv

/-- On the real line, the `k`-th derivative of `x ↦ Hh_{n+k}(x)` is `(-1)ᵏ Hh_n(x)`; this is the
real-line form of `TauCeti.iteratedDeriv_repeatedGaussianIntegral`. -/
theorem iteratedDeriv_re_repeatedGaussianIntegral (n k : ℕ) :
    iteratedDeriv k (fun x : ℝ => (repeatedGaussianIntegral (n + k) x).re) =
      fun x : ℝ => (-1) ^ k * (repeatedGaussianIntegral n x).re := by
  rw [(differentiable_repeatedGaussianIntegral (n + k)).iteratedDeriv_re_comp_ofReal k,
    iteratedDeriv_repeatedGaussianIntegral]
  funext x
  -- The sign `(-1)ᵏ` is the cast of a real number.
  have hs : (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; ring
  rw [hs, Complex.re_ofReal_mul]

/-- The weighted function `e^{z²/2} Hh_n(z)` has derivative `-(n + 1) e^{z²/2} Hh_{n+1}(z)`. -/
theorem hasDerivAt_cexp_mul_repeatedGaussianIntegral (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w => cexp (w ^ 2 / 2) * repeatedGaussianIntegral n w)
      (-((n + 1) * (cexp (z ^ 2 / 2) * repeatedGaussianIntegral (n + 1) z))) z := by
  -- The weight is the translated quadratic exponential with `a = 1/2`, `b = 0`.
  have hE : HasDerivAt (fun w : ℂ => cexp (w ^ 2 / 2)) (cexp (z ^ 2 / 2) * z) z := by
    convert Complex.hasDerivAt_cexp_mul_sub_sq (1 / 2) 0 z using 1
    · exact funext fun w => by ring_nf
    · ring_nf
  convert hE.mul (hasDerivAt_repeatedGaussianIntegral n z) using 1
  ring

/-- The `k`-th derivative of the weighted function `e^{z²/2} Hh_n(z)` is
`(-1)ᵏ (n + k)!/n! e^{z²/2} Hh_{n+k}(z)`. -/
theorem iteratedDeriv_cexp_mul_repeatedGaussianIntegral (n k : ℕ) :
    iteratedDeriv k (fun z => cexp (z ^ 2 / 2) * repeatedGaussianIntegral n z) =
      fun z => (-1) ^ k * ((n + k) ! / n ! : ℂ) *
        (cexp (z ^ 2 / 2) * repeatedGaussianIntegral (n + k) z) := by
  induction k with
  | zero =>
    have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simp [hn]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [((hasDerivAt_cexp_mul_repeatedGaussianIntegral (n + k) z).const_mul
      ((-1) ^ k * ((n + k) ! / n ! : ℂ))).deriv, ← add_assoc, Nat.factorial_succ (n + k)]
    push_cast
    ring

/-- On the real line the weighted function `e^{x²/2} Hh_n(x)` is the real part of its complex
counterpart. -/
private theorem exp_mul_re_repeatedGaussianIntegral (n : ℕ) (x : ℝ) :
    Real.exp (x ^ 2 / 2) * (repeatedGaussianIntegral n x).re =
      (cexp ((x : ℂ) ^ 2 / 2) * repeatedGaussianIntegral n x).re := by
  have hx : cexp ((x : ℂ) ^ 2 / 2) = ((Real.exp (x ^ 2 / 2) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]
    ring_nf
  rw [hx, Complex.re_ofReal_mul]

/-- On the real line, `x ↦ e^{x²/2} Hh_n(x)` has derivative `-(n + 1) e^{x²/2} Hh_{n+1}(x)`. -/
theorem hasDerivAt_exp_mul_re_repeatedGaussianIntegral (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (y ^ 2 / 2) * (repeatedGaussianIntegral n y).re)
      (-((n + 1) * (Real.exp (x ^ 2 / 2) * (repeatedGaussianIntegral (n + 1) x).re))) x := by
  have h := (hasDerivAt_cexp_mul_repeatedGaussianIntegral n x).real_of_complex
  -- The complex factor `n + 1` is the cast of a real number.
  have hc : ((n : ℂ) + 1) = (((n + 1 : ℝ)) : ℂ) := by push_cast; ring
  rw [hc, neg_re, Complex.re_ofReal_mul, ← exp_mul_re_repeatedGaussianIntegral] at h
  simpa only [← exp_mul_re_repeatedGaussianIntegral] using h

/-- On the real line, the `k`-th derivative of `x ↦ e^{x²/2} Hh_n(x)` is
`(-1)ᵏ (n + k)!/n! e^{x²/2} Hh_{n+k}(x)`. -/
theorem iteratedDeriv_exp_mul_re_repeatedGaussianIntegral (n k : ℕ) :
    iteratedDeriv k (fun x : ℝ => Real.exp (x ^ 2 / 2) * (repeatedGaussianIntegral n x).re) =
      fun x => (-1) ^ k * ((n + k) ! / n ! : ℝ) *
        (Real.exp (x ^ 2 / 2) * (repeatedGaussianIntegral (n + k) x).re) := by
  have hd : Differentiable ℂ fun z => cexp (z ^ 2 / 2) * repeatedGaussianIntegral n z := by
    fun_prop
  simp only [exp_mul_re_repeatedGaussianIntegral]
  rw [hd.iteratedDeriv_re_comp_ofReal k, iteratedDeriv_cexp_mul_repeatedGaussianIntegral]
  funext x
  -- The coefficient `(-1)ᵏ (n + k)!/n!` is the cast of a real number.
  have hc : (-1 : ℂ) ^ k * ((n + k) ! / n ! : ℂ) =
      (((-1) ^ k * ((n + k) ! / n ! : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc, Complex.re_ofReal_mul]

/-- The value at the origin `Hh_n(0) = 2^{(n-1)/2} Γ((n + 1)/2) / n!`. -/
theorem repeatedGaussianIntegral_zero_right (n : ℕ) :
    repeatedGaussianIntegral n 0 =
      ((2 : ℝ) ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((n + 1) / 2) / n ! : ℝ) := by
  have h := TauCeti.integral_Ioi_pow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) n
  -- The prefactor `1 / (2 · (1/2)^{(n+1)/2})` of the Gaussian moment integral is `2^{(n-1)/2}`.
  have h2 : ((2 : ℝ) ^ (((n : ℝ) - 1) / 2)) = (2 * (1 / 2 : ℝ) ^ (((n : ℝ) + 1) / 2))⁻¹ := by
    rw [one_div, Real.inv_rpow zero_le_two, mul_inv, inv_inv, ← Real.rpow_neg_one 2,
      ← Real.rpow_add two_pos]
    ring_nf
  rw [← Complex.ofReal_zero, repeatedGaussianIntegral_ofReal, h2, ← div_eq_inv_mul, ← h,
    ← integral_div]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  -- Match the exponent `-(1 / 2) t²` of the Gaussian moment integral.
  have ht : -((0 + t) ^ 2) / 2 = -(1 / 2) * t ^ 2 := by ring
  rw [ht]
  ring

/-- Reality and positivity of `Hh_n(x)` for real `x`. -/
theorem repeatedGaussianIntegral_ofReal_pos (n : ℕ) (x : ℝ) :
    (repeatedGaussianIntegral n x).im = 0 ∧ 0 < (repeatedGaussianIntegral n x).re := by
  refine ⟨repeatedGaussianIntegral_ofReal_im n x, ?_⟩
  rw [repeatedGaussianIntegral_ofReal, Complex.ofReal_re]
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < t ^ n / n ! * Real.exp (-((x + t) ^ 2) / 2) := fun t ht =>
    mul_pos (div_pos (pow_pos ht n) (mod_cast n.factorial_pos)) (Real.exp_pos _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hpos t ht).le)
    (integrableOn_repeatedGaussianIntegral_integrand_ofReal n x)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi 0) fun t ht => ⟨(hpos t ht).ne', ht⟩)
  simp

/-- `Hh₀(0) = √(π/2)`. -/
@[simp]
theorem repeatedGaussianIntegral_zero_zero : repeatedGaussianIntegral 0 0 = (√(π / 2) : ℝ) := by
  rw [repeatedGaussianIntegral_zero_right, Nat.cast_zero, zero_sub, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, Real.Gamma_one_half_eq, neg_div,
    Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, Real.sqrt_div' π zero_le_two,
    div_eq_inv_mul]

/-- **`Hh₀` through `erfc`** on the whole plane: `Hh₀(z) = √(π/2) erfc(z/√2)` for every complex
`z`, the entire extension of `TauCeti.repeatedGaussianIntegral_zero_ofReal_eq_erfc`. -/
theorem repeatedGaussianIntegral_zero_eq_erfc (z : ℂ) :
    repeatedGaussianIntegral 0 z = (√(π / 2) : ℂ) * Complex.erfc (z / √2) := by
  have h2 : (√2 : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero two_pos
  -- `√(π/2) · (2/√π) / √2 = 1`
  have hc : (√(π / 2) : ℂ) * (2 / (√π : ℂ)) / √2 = 1 := by
    have hπ : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
    rw [Real.sqrt_div' π zero_le_two, ofReal_div]
    field_simp
    exact Complex.sq_ofReal_sqrt_two.symm
  have hd (w : ℂ) : HasDerivAt (fun w ↦ (√(π / 2) : ℂ) * Complex.erfc (w / √2))
      (-cexp (-w ^ 2 / 2)) w := by
    refine (((Complex.hasDerivAt_erfc (w / √2)).comp w
      ((hasDerivAt_id w).div_const (√2 : ℂ))).const_mul (√(π / 2) : ℂ)).congr_deriv ?_
    rw [div_pow, Complex.sq_ofReal_sqrt_two, ← neg_div]
    linear_combination (-cexp (-w ^ 2 / 2)) * hc
  refine sub_eq_zero.1 ((is_const_of_deriv_eq_zero
    ((differentiable_repeatedGaussianIntegral 0).sub fun w ↦ (hd w).differentiableAt)
    (fun w ↦ ?_) z 0).trans ?_)
  · rw [((hasDerivAt_repeatedGaussianIntegral_zero w).sub (hd w)).deriv, sub_self]
  · rw [Pi.sub_apply, repeatedGaussianIntegral_zero_zero, zero_div, Complex.erfc_zero, mul_one,
      sub_self]

/-- On the real line, `Hh₀(x) = √(π/2) erfc(x/√2)`: `Hh₀(x)` is `√(2π)` times the probability
of exceeding `0` under the Gaussian law of mean `-x` and variance `1`. -/
theorem repeatedGaussianIntegral_zero_ofReal_eq_erfc (x : ℝ) :
    repeatedGaussianIntegral 0 x = ((√(π / 2) * TauCeti.Real.erfc (x / √2) : ℝ) : ℂ) := by
  rw [repeatedGaussianIntegral_zero_eq_erfc, ← ofReal_div, Complex.erfc_ofReal, ofReal_mul]

/-! ### Nonvanishing and positive-real-part ratios in the closed right half-plane -/

/-- The product identity `(n + 1)! Hh_{n+1}(0) Hh_n(0) = √(π/2)`, proved by induction from
the three-term recurrence at `z = 0`. -/
theorem factorial_succ_mul_repeatedGaussianIntegral_zero (n : ℕ) :
    ((n + 1)! : ℂ) * repeatedGaussianIntegral (n + 1) 0 * repeatedGaussianIntegral n 0 =
      (√(π / 2) : ℝ) := by
  induction n with
  | zero =>
    rw [Nat.factorial_one, Nat.cast_one, one_mul, repeatedGaussianIntegral_one,
      repeatedGaussianIntegral_zero_zero]
    simp
  | succ n ih =>
    have hrec := repeatedGaussianIntegral_add_two n 0
    rw [zero_mul, sub_zero] at hrec
    calc
      ((n + 2)! : ℂ) * repeatedGaussianIntegral (n + 2) 0 * repeatedGaussianIntegral (n + 1) 0
          = ((n + 1)! : ℂ) * ((n + 2 : ℂ) * repeatedGaussianIntegral (n + 2) 0) *
              repeatedGaussianIntegral (n + 1) 0 := by
            rw [Nat.factorial_succ (n + 1)]; push_cast; ring
      _ = ((n + 1)! : ℂ) * repeatedGaussianIntegral (n + 1) 0 * repeatedGaussianIntegral n 0 := by
            rw [hrec]; ring
      _ = (√(π / 2) : ℝ) := ih

/-- For every `n : ℕ` and every complex `z`, `‖Hh_n(z)‖ ≤ e^{(Im z)²/2} Hh_n(Re z)`. -/
theorem norm_repeatedGaussianIntegral_le_exp_mul_re (n : ℕ) (z : ℂ) :
    ‖repeatedGaussianIntegral n z‖ ≤
      Real.exp (z.im ^ 2 / 2) * (repeatedGaussianIntegral n z.re).re := by
  have hb := (integrableOn_repeatedGaussianIntegral_integrand_ofReal n z.re).const_mul
    (Real.exp (z.im ^ 2 / 2))
  rw [repeatedGaussianIntegral_ofReal, Complex.ofReal_re, ← integral_const_mul,
    repeatedGaussianIntegral_def]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (integrableOn_repeatedGaussianIntegral_integrand n z).norm hb measurableSet_Ioi
    fun t (ht : 0 < t) => ?_)
  have hre : (-((z + t) ^ 2) / 2).re = z.im ^ 2 / 2 + -((z.re + t) ^ 2) / 2 := by
    simp only [div_ofNat_re, neg_re, sq, mul_re, add_re, add_im, ofReal_re, ofReal_im, add_zero]
    ring
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Complex.norm_natCast, Complex.norm_exp, hre, Real.exp_add]
  exact le_of_eq (by ring)

/-- Lower bound on `Hh_n(0)` obtained by restricting the integral to `(2R, 2R + 1]`. -/
private theorem lower_bound_re_repeatedGaussianIntegral_zero (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (2 * R) ^ n / n ! * Real.exp (-((2 * R + 1) ^ 2 / 2)) ≤
      (repeatedGaussianIntegral n 0).re := by
  have hi0 := integrableOn_repeatedGaussianIntegral_integrand_ofReal n 0
  have hsub : Ioc (2 * R) (2 * R + 1) ⊆ Ioi (0 : ℝ) := fun t ht =>
    mem_Ioi.2 (by linarith [ht.1])
  rw [← Complex.ofReal_zero, repeatedGaussianIntegral_ofReal, Complex.ofReal_re]
  calc (2 * R) ^ n / n ! * Real.exp (-((2 * R + 1) ^ 2 / 2))
      = ∫ _ in Ioc (2 * R) (2 * R + 1),
          ((2 * R) ^ n / (n ! : ℝ) * Real.exp (-((2 * R + 1) ^ 2 / 2))) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          show 2 * R + 1 - 2 * R = 1 by ring, ENNReal.toReal_ofReal zero_le_one, one_mul]
    _ ≤ ∫ t in Ioc (2 * R) (2 * R + 1), t ^ n / n ! * Real.exp (-((0 + t) ^ 2) / 2) := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hi0.mono_set hsub)
          measurableSet_Ioc fun t ht => ?_
        have ht0 : 0 < t := by linarith [ht.1]
        exact mul_le_mul
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht.1.le n) (by positivity))
          (Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2])) (Real.exp_pos _).le (by positivity)
    _ ≤ ∫ t in Ioi (0 : ℝ), t ^ n / n ! * Real.exp (-((0 + t) ^ 2) / 2) :=
        setIntegral_mono_set hi0
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by positivity)
          (Eventually.of_forall hsub)

/-- Splitting the real integral of `Hh_n(x)` at `R ≥ 0` gives a geometric-plus-exponential upper
bound on `Hh_n(x) / Hh_n(0)` for `x ≥ 0`. -/
private theorem re_repeatedGaussianIntegral_ofReal_div_le (n : ℕ) {x R : ℝ} (hx : 0 ≤ x)
    (hR : 0 ≤ R) :
    (repeatedGaussianIntegral n x).re / (repeatedGaussianIntegral n 0).re ≤
      Real.exp (-(x ^ 2 / 2)) *
        (R * Real.exp ((2 * R + 1) ^ 2 / 2) * (1 / 2) ^ n + Real.exp (-(x * R))) := by
  have hi0 := integrableOn_repeatedGaussianIntegral_integrand_ofReal n 0
  have hix := integrableOn_repeatedGaussianIntegral_integrand_ofReal n x
  have hI0_pos : 0 < (repeatedGaussianIntegral n 0).re := by
    simpa using (repeatedGaussianIntegral_ofReal_pos n 0).2
  have hhead : ∫ t in Ioc (0 : ℝ) R, t ^ n / n ! * Real.exp (-((x + t) ^ 2) / 2) ≤
      Real.exp (-(x ^ 2 / 2)) * (R * (R ^ n / n !)) := by
    refine (setIntegral_mono_on (hix.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (C := R ^ n / (n ! : ℝ) * Real.exp (-(x ^ 2 / 2))) (by simp))
      measurableSet_Ioc fun t ht => ?_).trans_eq ?_
    · have ht0 : 0 < t := ht.1
      exact mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0.le ht.2 n) (by positivity))
        (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hR]
      ring
  have htail : ∫ t in Ioi R, t ^ n / n ! * Real.exp (-((x + t) ^ 2) / 2) ≤
      Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x * R)) * (repeatedGaussianIntegral n 0).re := by
    rw [← Complex.ofReal_zero, repeatedGaussianIntegral_ofReal, Complex.ofReal_re,
      ← integral_const_mul]
    refine (setIntegral_mono_on (hix.mono_set (Ioi_subset_Ioi hR))
      ((hi0.mono_set (Ioi_subset_Ioi hR)).const_mul _) measurableSet_Ioi fun t ht => ?_).trans
      (setIntegral_mono_set (hi0.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by positivity)
        (Eventually.of_forall (Ioi_subset_Ioi hR)))
    have ht0 : 0 < t := hR.trans_lt (mem_Ioi.1 ht)
    rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (mem_Ioi.1 ht).le hx]))
      (by positivity)
  have hhead' : R * (R ^ n / n !) ≤
      R * Real.exp ((2 * R + 1) ^ 2 / 2) * (1 / 2) ^ n * (repeatedGaussianIntegral n 0).re := by
    rcases hR.eq_or_lt with rfl | hRpos
    · simp
    · refine (div_le_iff₀ hI0_pos).1 ((div_le_div_of_nonneg_left (by positivity) (by positivity)
        (lower_bound_re_repeatedGaussianIntegral_zero n hRpos.le)).trans_eq ?_)
      rw [mul_pow, Real.exp_neg, one_div, inv_pow]
      field_simp [Nat.factorial_ne_zero n]
  rw [div_le_iff₀ hI0_pos, repeatedGaussianIntegral_ofReal, Complex.ofReal_re,
    ← Ioc_union_Ioi_eq_Ioi hR, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hix.mono_set Ioc_subset_Ioi_self) (hix.mono_set (Ioi_subset_Ioi hR))]
  nlinarith [Real.exp_pos (-(x ^ 2 / 2))]

/-- For `Re z > 0`, `‖Hh_n(z)‖ / Hh_n(0) → 0` as `n → ∞`. -/
theorem tendsto_norm_repeatedGaussianIntegral_div_atTop {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => ‖repeatedGaussianIntegral n z‖ / (repeatedGaussianIntegral n 0).re)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := Real.exp (z.im ^ 2 / 2) * Real.exp (-(z.re ^ 2 / 2))
  -- Choose `R > 0` so that the tail `C e^{-(Re z) R}` is below `ε / 2`.
  have hR_lim : Tendsto (fun R : ℝ => C * Real.exp (-(z.re * R))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hz))).const_mul C
  obtain ⟨R, hRpos, hRε⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hR_lim.eventually (gt_mem_nhds (half_pos hε)))).exists
  -- For this fixed `R`, the geometric term `C R e^{(2R+1)²/2} (1/2)ⁿ` tends to `0`.
  have hpow : Tendsto (fun n : ℕ => C * (R * Real.exp ((2 * R + 1) ^ 2 / 2) * (1 / 2) ^ n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul _).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpow.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun n hn => ?_⟩
  have h0n : 0 < (repeatedGaussianIntegral n 0).re := by
    simpa using (repeatedGaussianIntegral_ofReal_pos n 0).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) h0n.le)]
  calc ‖repeatedGaussianIntegral n z‖ / (repeatedGaussianIntegral n 0).re
      ≤ Real.exp (z.im ^ 2 / 2) *
          ((repeatedGaussianIntegral n z.re).re / (repeatedGaussianIntegral n 0).re) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (norm_repeatedGaussianIntegral_le_exp_mul_re n z) h0n.le
    _ ≤ C * (R * Real.exp ((2 * R + 1) ^ 2 / 2) * (1 / 2) ^ n + Real.exp (-(z.re * R))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (re_repeatedGaussianIntegral_ofReal_div_le n hz.le hRpos.le) (Real.exp_pos _).le
    _ = C * (R * Real.exp ((2 * R + 1) ^ 2 / 2) * (1 / 2) ^ n) + C * Real.exp (-(z.re * R)) := by
        ring
    _ < ε / 2 + ε / 2 := add_lt_add (hN n hn) hRε
    _ = ε := add_halves ε

/-- One-step recurrence for `(n + 1)! Re(Hh_{n+1}(z) conj(Hh_n(z)))`: each step subtracts
`(n + 1)! (Re z) ‖Hh_{n+1}(z)‖²`. -/
private theorem factorial_mul_re_repeatedGaussianIntegral_succ_step (n : ℕ) (z : ℂ) :
    ((n + 2)! : ℝ) * (repeatedGaussianIntegral (n + 2) z *
        conj (repeatedGaussianIntegral (n + 1) z)).re =
      ((n + 1)! : ℝ) * (repeatedGaussianIntegral (n + 1) z *
          conj (repeatedGaussianIntegral n z)).re -
        ((n + 1)! : ℝ) * z.re * ‖repeatedGaussianIntegral (n + 1) z‖ ^ 2 := by
  have h := congrArg (fun w => (w * conj (repeatedGaussianIntegral (n + 1) z)).re)
    (repeatedGaussianIntegral_add_two n z)
  have hre_swap :
      (repeatedGaussianIntegral n z * conj (repeatedGaussianIntegral (n + 1) z)).re =
        (repeatedGaussianIntegral (n + 1) z * conj (repeatedGaussianIntegral n z)).re := by
    rw [← conj_re, map_mul, conj_conj, mul_comm]
  have hcast : ((n : ℂ) + 2) = (((n + 2 : ℝ)) : ℂ) := by push_cast; ring
  rw [mul_assoc, hcast, re_ofReal_mul, sub_mul, sub_re, hre_swap, mul_assoc,
    Complex.mul_conj', ← ofReal_pow, re_mul_ofReal] at h
  calc ((n + 2)! : ℝ) * (repeatedGaussianIntegral (n + 2) z *
          conj (repeatedGaussianIntegral (n + 1) z)).re
      = ((n + 1)! : ℝ) * ((n + 2 : ℝ) * (repeatedGaussianIntegral (n + 2) z *
          conj (repeatedGaussianIntegral (n + 1) z)).re) := by
        rw [Nat.factorial_succ (n + 1)]; push_cast; ring
    _ = ((n + 1)! : ℝ) * ((repeatedGaussianIntegral (n + 1) z *
          conj (repeatedGaussianIntegral n z)).re -
          z.re * ‖repeatedGaussianIntegral (n + 1) z‖ ^ 2) := by rw [h]
    _ = _ := by ring

/-- **Exact identity on the imaginary axis**: for `Re z = 0` and every `n : ℕ`,
`(n + 1)! Re(Hh_{n+1}(z) conj(Hh_n(z))) = √(π/2) e^{(Im z)²/2}`. -/
theorem re_repeatedGaussianIntegral_succ_mul_conj_of_re_eq_zero (n : ℕ) {z : ℂ} (hz : z.re = 0) :
    ((n + 1)! : ℝ) *
        (repeatedGaussianIntegral (n + 1) z * conj (repeatedGaussianIntegral n z)).re =
      √(π / 2) * Real.exp (z.im ^ 2 / 2) := by
  induction n with
  | zero =>
    have hzI : z = I * z.im := by apply Complex.ext <;> simp [hz]
    have hre0 : (repeatedGaussianIntegral 0 z).re = √(π / 2) := by
      rw [repeatedGaussianIntegral_zero_eq_erfc, Complex.erfc_def, hzI, mul_div_assoc,
        ← ofReal_div, Complex.erf_I_mul_ofReal, re_ofReal_mul]
      simp [div_eq_mul_inv, mul_assoc]
    have hexp : cexp (-z ^ 2 / 2) = (Real.exp (z.im ^ 2 / 2) : ℂ) := by
      conv_lhs => rw [hzI]
      rw [mul_pow, I_sq, neg_one_mul, neg_neg, ← ofReal_pow, ← ofReal_ofNat, ← ofReal_div,
        ofReal_exp]
    rw [Nat.factorial_one, Nat.cast_one, one_mul, repeatedGaussianIntegral_one, hexp, sub_mul,
      sub_re, re_ofReal_mul, conj_re, hre0, mul_assoc, Complex.mul_conj', ← ofReal_pow,
      re_mul_ofReal, hz, zero_mul, sub_zero, mul_comm]
  | succ n ih =>
    rw [factorial_mul_re_repeatedGaussianIntegral_succ_step, hz, mul_zero, zero_mul, sub_zero]
    exact ih

/-- If two consecutive values `Hh_n(z)` and `Hh_{n+1}(z)` vanish, then `Hh_0(z) = Hh_1(z) = 0`,
which is impossible since `Hh_1(z) + z Hh_0(z) = e^{-z²/2} ≠ 0`. -/
private theorem not_repeatedGaussianIntegral_eq_zero_and_succ (n : ℕ) (z : ℂ) :
    ¬ (repeatedGaussianIntegral n z = 0 ∧ repeatedGaussianIntegral (n + 1) z = 0) := by
  induction n with
  | zero =>
    rintro ⟨h0, h1⟩
    have h := repeatedGaussianIntegral_one z
    rw [h0, h1, mul_zero, sub_zero] at h
    exact Complex.exp_ne_zero _ h.symm
  | succ n ih =>
    rintro ⟨h1, h2⟩
    have h0 : repeatedGaussianIntegral n z = 0 := by
      have h := repeatedGaussianIntegral_add_two n z
      rw [h1, h2, mul_zero, mul_zero, sub_zero] at h
      exact h.symm
    exact ih ⟨h0, h1⟩

/-- For `Re z > 0`, `(n + 1)! Re(Hh_{n+1}(z) conj(Hh_n(z))) → 0` as `n → ∞`. -/
private theorem tendsto_factorial_mul_re_repeatedGaussianIntegral_succ_mul_conj {z : ℂ}
    (hz : 0 < z.re) :
    Tendsto (fun k : ℕ => ((k + 1)! : ℝ) *
      (repeatedGaussianIntegral (k + 1) z * conj (repeatedGaussianIntegral k z)).re)
      atTop (𝓝 0) := by
  have hdiv := tendsto_norm_repeatedGaussianIntegral_div_atTop hz
  have hprod : Tendsto (fun k : ℕ => √(π / 2) *
      (‖repeatedGaussianIntegral (k + 1) z‖ / (repeatedGaussianIntegral (k + 1) 0).re *
        (‖repeatedGaussianIntegral k z‖ / (repeatedGaussianIntegral k 0).re))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((hdiv.comp (tendsto_add_atTop_nat 1)).mul hdiv).const_mul (√(π / 2))
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun k => ?_) hprod)
  have hfac : (0 : ℝ) < ((k + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  have h0k : 0 < (repeatedGaussianIntegral k 0).re := by
    simpa using (repeatedGaussianIntegral_ofReal_pos k 0).2
  have h0k1 : 0 < (repeatedGaussianIntegral (k + 1) 0).re := by
    simpa using (repeatedGaussianIntegral_ofReal_pos (k + 1) 0).2
  have him (m : ℕ) : (repeatedGaussianIntegral m 0).im = 0 := by
    simpa using repeatedGaussianIntegral_ofReal_im m 0
  have hprod0 : ((k + 1)! : ℝ) * (repeatedGaussianIntegral (k + 1) 0).re *
      (repeatedGaussianIntegral k 0).re = √(π / 2) := by
    have hc := congrArg Complex.re (factorial_succ_mul_repeatedGaussianIntegral_zero k)
    simp only [ofReal_re, mul_re, natCast_re, natCast_im, him, mul_zero, sub_zero] at hc
    exact hc
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hfac]
  calc ((k + 1)! : ℝ) * |(repeatedGaussianIntegral (k + 1) z *
          conj (repeatedGaussianIntegral k z)).re|
      ≤ ((k + 1)! : ℝ) * ‖repeatedGaussianIntegral (k + 1) z *
          conj (repeatedGaussianIntegral k z)‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hfac.le
    _ = ((k + 1)! : ℝ) * (‖repeatedGaussianIntegral (k + 1) z‖ *
          ‖repeatedGaussianIntegral k z‖) := by rw [norm_mul, RCLike.norm_conj]
    _ = √(π / 2) * (‖repeatedGaussianIntegral (k + 1) z‖ / (repeatedGaussianIntegral (k + 1) 0).re *
          (‖repeatedGaussianIntegral k z‖ / (repeatedGaussianIntegral k 0).re)) := by
        rw [← hprod0]; field_simp [h0k.ne', h0k1.ne']

/-- In the closed right half-plane `Re z ≥ 0`, `Re(Hh_{n+1}(z) conj(Hh_n(z))) > 0` for every
`n : ℕ`. -/
theorem re_repeatedGaussianIntegral_succ_mul_conj_pos (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    0 < (repeatedGaussianIntegral (n + 1) z * conj (repeatedGaussianIntegral n z)).re := by
  have hfac (k : ℕ) : (0 : ℝ) < ((k + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  rcases hz.eq_or_lt with hz0 | hzpos
  · have h := re_repeatedGaussianIntegral_succ_mul_conj_of_re_eq_zero n hz0.symm
    have hpos : 0 < √(π / 2) * Real.exp (z.im ^ 2 / 2) := by positivity
    rw [← h] at hpos
    exact pos_of_mul_pos_right hpos (hfac n).le
  · set U : ℕ → ℝ := fun k =>
      ((k + 1)! : ℝ) * (repeatedGaussianIntegral (k + 1) z * conj (repeatedGaussianIntegral k z)).re
    have hstep (k : ℕ) : U (k + 1) = U k - ((k + 1)! : ℝ) * z.re *
        ‖repeatedGaussianIntegral (k + 1) z‖ ^ 2 :=
      factorial_mul_re_repeatedGaussianIntegral_succ_step k z
    have hanti : Antitone U := antitone_nat_of_succ_le fun k => by
      rw [hstep k]
      have : 0 ≤ ((k + 1)! : ℝ) * z.re * ‖repeatedGaussianIntegral (k + 1) z‖ ^ 2 := by positivity
      linarith
    have hU_lim := tendsto_factorial_mul_re_repeatedGaussianIntegral_succ_mul_conj hzpos
    have hnonneg (k : ℕ) : 0 ≤ U k :=
      le_of_tendsto hU_lim (eventually_atTop.2 ⟨k, fun m hm => hanti hm⟩)
    have hzero (k : ℕ) (hk : U k = 0) (hk1 : U (k + 1) = 0) :
        repeatedGaussianIntegral (k + 1) z = 0 := by
      have hs := hstep k
      rw [hk, hk1] at hs
      have hsq : ‖repeatedGaussianIntegral (k + 1) z‖ ^ 2 = 0 := by
        have : ((k + 1)! : ℝ) * z.re * ‖repeatedGaussianIntegral (k + 1) z‖ ^ 2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (mul_pos (hfac k) hzpos).ne'
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    have hpos : 0 < U n := by
      refine lt_of_le_of_ne (hnonneg n) fun h0 => ?_
      have hU1 : U (n + 1) = 0 := le_antisymm (h0 ▸ hanti n.le_succ) (hnonneg (n + 1))
      have hU2 : U (n + 2) = 0 := le_antisymm (hU1 ▸ hanti (n + 1).le_succ) (hnonneg (n + 2))
      exact not_repeatedGaussianIntegral_eq_zero_and_succ (n + 1) z
        ⟨hzero n h0.symm hU1, hzero (n + 1) hU1 hU2⟩
    exact pos_of_mul_pos_right hpos (hfac n).le

/-- In the closed right half-plane `Re z ≥ 0`, `Hh_n(z) ≠ 0` for every `n : ℕ`. -/
theorem repeatedGaussianIntegral_ne_zero_of_re_nonneg (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    repeatedGaussianIntegral n z ≠ 0 := fun h => by
  have hpos := re_repeatedGaussianIntegral_succ_mul_conj_pos n hz
  simp [h] at hpos

/-- In the closed right half-plane `Re z ≥ 0`, the ratio `Hh_{n+1}(z) / Hh_n(z)` has positive
real part for every `n : ℕ`. -/
theorem re_repeatedGaussianIntegral_succ_div_pos (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    0 < (repeatedGaussianIntegral (n + 1) z / repeatedGaussianIntegral n z).re := by
  have hne := repeatedGaussianIntegral_ne_zero_of_re_nonneg n hz
  have hdiv : repeatedGaussianIntegral (n + 1) z / repeatedGaussianIntegral n z =
      repeatedGaussianIntegral (n + 1) z * conj (repeatedGaussianIntegral n z) /
        ((‖repeatedGaussianIntegral n z‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_pow, ← Complex.mul_conj',
      mul_div_mul_right _ _ ((map_ne_zero (starRingEnd ℂ)).2 hne)]
  rw [hdiv, div_ofReal_re]
  exact div_pos (re_repeatedGaussianIntegral_succ_mul_conj_pos n hz) (by positivity)

end TauCeti
