/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Recurrence and differential equation of the half-line Gaussian–Laplace integrals

For `0 < b.re` and `0 < s.re` write

  `L_s(z) = ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)`.

Integrating the derivative of `u ↦ u ^ s e^{-b u² - z u}` over `(0, ∞)`, whose boundary values
vanish, gives the three-term recurrence `2 b L_{s+2}(z) + z L_{s+1}(z) = s L_s(z)`. Since
`L_s′ = -L_{s+1}` and hence `L_s′′ = L_{s+2}`, this is the second-order differential equation
`2 b L_s′′(z) - z L_s′(z) = s L_s(z)`. At `b = 1 / 2` it is the equation satisfied by
`e^{z²/4}` times Weber's parabolic cylinder function `U(s - ½, z)` (DLMF 12.5.1).

## Main results

* `TauCeti.integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_add_two`: the recurrence
  `2 b L_{s+2}(z) + z L_{s+1}(z) = s L_s(z)`.
* `TauCeti.deriv_deriv_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi`: the differential
  equation `2 b L_s′′(z) - z L_s′(z) = s L_s(z)`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.5(i)](https://dlmf.nist.gov/12.5.i).

The integration by parts follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/ParabolicCylinder/EquationAndIntegrals.lean` (`parabolicCylinderMoment_ibp`), there for
`b = 1 / 2`.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

/-- **Recurrence of the half-line Gaussian–Laplace integrals**: for `0 < b.re` and `0 < s.re`,
with `L_s(z) = ∫₀^∞ u^{s-1} e^{-b u² - z u} du`, one has
`2 b L_{s+2}(z) + z L_{s+1}(z) = s L_s(z)` for every `z : ℂ`. -/
theorem integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_add_two {b s : ℂ} (hb : 0 < b.re)
    (hs : 0 < s.re) (z : ℂ) :
    2 * b * (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)) +
        z * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - z * u) =
      s * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u) := by
  set E : ℝ → ℂ := fun u => cexp (-b * (u : ℂ) ^ 2 - z * u) with hE
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hint (k : ℂ) (hk : 0 < k.re) : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (k - 1) * E u)
      (Ioi 0) := integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hk z
  have h₀ := hint s hs
  have h₁ : IntegrableOn (fun u : ℝ => (u : ℂ) ^ s * E u) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using hint (s + 1) (by simp; linarith)
  have h₂ : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s + 1) * E u) (Ioi 0) := by
    have h := hint (s + 2) (by simp; linarith)
    rwa [show s + 2 - 1 = s + 1 by ring] at h
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun u : ℝ => (u : ℂ) ^ s * E u)
      (s * ((u : ℂ) ^ (s - 1) * E u) - 2 * b * ((u : ℂ) ^ (s + 1) * E u) -
        z * ((u : ℂ) ^ s * E u)) u := fun u (hu : 0 < u) => by
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    -- The exponent `-b w² - z w` has derivative `-2 b w - z`.
    have hq : HasDerivAt (fun w : ℂ => -b * w ^ 2 - z * w) (-b * (2 * (u : ℂ)) - z) (u : ℂ) := by
      simpa using ((hasDerivAt_pow 2 (u : ℂ)).const_mul (-b)).fun_sub
        ((hasDerivAt_id' (u : ℂ)).const_mul z)
    have h := (hasDerivAt_ofReal_cpow_const hu.ne' hs0).mul hq.cexp.comp_ofReal
    refine h.congr_deriv ?_
    rw [cpow_add _ _ hu0, cpow_one]
    simp only [hE]
    ring
  have hcont : ContinuousWithinAt (fun u : ℝ => (u : ℂ) ^ s * E u) (Ici 0) 0 :=
    ((continuousAt_ofReal_cpow_const 0 s (Or.inl hs)).mul (by fun_prop)).continuousWithinAt
  have h := integral_Ioi_of_hasDerivAt_of_integrableOn hcont hderiv
    (((h₀.const_mul s).sub (h₂.const_mul (2 * b))).sub (h₁.const_mul z)) h₁
  rw [integral_sub ?_ (h₁.const_mul z), integral_sub (h₀.const_mul s) (h₂.const_mul (2 * b)),
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  · simp only [ofReal_zero, zero_cpow hs0, zero_mul, neg_zero] at h
    linear_combination -h
  · exact (h₀.const_mul s).sub (h₂.const_mul (2 * b))

/-- **The differential equation of the half-line Gaussian–Laplace integral**: for `0 < b.re` and
`0 < s.re`, the entire function `L_s(z) = ∫₀^∞ u^{s-1} e^{-b u² - z u} du` satisfies
`2 b L_s′′(z) - z L_s′(z) = s L_s(z)`. -/
theorem deriv_deriv_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi {b s : ℂ}
    (hb : 0 < b.re) (hs : 0 < s.re) (z : ℂ) :
    2 * b * deriv^[2] (fun w : ℂ =>
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - w * u)) z -
      z * deriv (fun w : ℂ =>
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - w * u)) z =
      s * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u) := by
  have hs₁ : 0 < (s + 1).re := by simp; linarith
  -- `L_s′ = -L_{s+1}` everywhere, so `L_s′′ = L_{s+2}`.
  have hd : deriv (fun w : ℂ =>
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - w * u)) =
      fun w => -∫ u in Ioi (0 : ℝ), (u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - w * u) :=
    funext fun w => (hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hs w).deriv
  have hd₁ := (hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hs₁ z).fun_neg
  simp only [add_sub_cancel_right, neg_neg] at hd₁
  rw [Function.iterate_succ_apply, Function.iterate_one, hd, hd₁.deriv]
  beta_reduce
  linear_combination integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_add_two hb hs z

end TauCeti
