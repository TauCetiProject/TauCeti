/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Auxiliary
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Laplace
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Mellin–Barnes integrals for the auxiliary Fresnel functions

With `ζ = π² z⁴ / 16`, the auxiliary functions `f` and `g` of the Fresnel integrals are

$$
f(z) = \frac{(2\pi)^{-3/2}}{2\pi i} \int_{c - i\infty}^{c + i\infty} \zeta^{-s}\,
  \Gamma(s)\,\Gamma(s + \tfrac12)\,\Gamma(s + \tfrac34)\,\Gamma(\tfrac14 - s)\, ds,
  \qquad 0 < c < \tfrac14,
$$

$$
g(z) = \frac{(2\pi)^{-3/2}}{2\pi i} \int_{c - i\infty}^{c + i\infty} \zeta^{-s}\,
  \Gamma(s)\,\Gamma(s + \tfrac12)\,\Gamma(s + \tfrac14)\,\Gamma(\tfrac34 - s)\, ds,
  \qquad 0 < c < \tfrac34
$$

(DLMF 7.7.13 and 7.7.14). They are proved for `z ≠ 0` with `|ph z| < π / 4`, written as
`|Im z| < Re z`. There `|ph ζ| < π`, and `ζ^{-s}` is the principal power. The integrals are written
over the height `y` of `s = c + iy`, so that `ds / (2πi) = dy / (2π)`.

Both follow from the Laplace integrals DLMF 7.7.10 and 7.7.11, in the variable `πz² / 2`, whose
kernels are `t^{a - 1} / (1 + t²)` with `a = 1/2` and `a = 3/2`.

## Main results

* `TauCeti.fresnelAuxF_eq_mellinBarnes`: DLMF 7.7.13, with the absolute convergence of the integral.
* `TauCeti.fresnelAuxG_eq_mellinBarnes`: DLMF 7.7.14, with the absolute convergence of the integral.

## References

* NIST *Digital Library of Mathematical Functions*, 7.7.13–7.7.14, <https://dlmf.nist.gov/7.7.ii>.
* B. Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF),
  `DLMF/ErrorFunctions/Integrals/FresnelMellinBarnes.lean`, formalizes both formulas by Mellin
  inversion and analytic continuation. Here we use a Laplace-transform argument.
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

private theorem two_pi_cpow_three_halves :
    (2 * π : ℂ) ^ (3 / 2 : ℂ) = 2 * π * (√2 * √π) := by
  have h : ((2 * π : ℝ) : ℂ) ^ ((3 / 2 : ℝ) : ℂ) = ((2 * π * (√2 * √π) : ℝ) : ℂ) := by
    rw [← ofReal_cpow (by positivity), Real.rpow_three_div_two_eq_mul_sqrt,
      Real.sqrt_mul zero_le_two]
  push_cast at h
  exact h

private theorem re_pi_mul_sq_div_two_pos {z : ℂ} (hz : |z.im| < z.re) :
    0 < (π * z ^ 2 / 2 : ℂ).re := by
  rw [div_ofNat_re, re_ofReal_mul]
  exact div_pos (mul_pos Real.pi_pos ((sq_re_pos_iff ((abs_nonneg _).trans hz.le)).2 hz)) two_pos

/-- The Laplace integral of `t^{a - 1} / (1 + t²)` at `πz² / 2`, divided by `π√2`, with the
constants of DLMF 7.7.13 and 7.7.14. -/
private theorem laplace_eq_mellinBarnes {a z : ℂ} (hz : |z.im| < z.re) {c : ℝ} (hc : 0 < c)
    (hca : 2 * c < a.re) (hac : a.re < 2 * c + 2) :
    Integrable (fun y : ℝ ↦ (π ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + y * I)) *
        (Gamma (c + y * I) * Gamma (c + y * I + 1 / 2) * Gamma (c + y * I + (1 - a / 2)) *
          Gamma (a / 2 - (c + y * I)))) ∧
      (π * √2 : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(π * z ^ 2 / 2 * t)) *
          ((t : ℂ) ^ (a - 1) / (1 + (t : ℂ) ^ 2)) =
        ((2 * π : ℂ) ^ (3 / 2 : ℂ))⁻¹ * ((2 * π : ℂ)⁻¹ *
          ∫ y : ℝ, (π ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + y * I)) *
            (Gamma (c + y * I) * Gamma (c + y * I + 1 / 2) * Gamma (c + y * I + (1 - a / 2)) *
              Gamma (a / 2 - (c + y * I)))) := by
  have h := integral_cexp_neg_mul_mul_cpow_div_one_add_sq_eq_mellinBarnes hc hca hac
    (re_pi_mul_sq_div_two_pos hz)
  rw [show (π * z ^ 2 / 2 / 2 : ℂ) ^ 2 = π ^ 2 * z ^ 4 / 16 by ring] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, two_pi_cpow_three_halves, ← mul_assoc, ← mul_assoc]
  congr 1
  field_simp
  norm_num

/-- **DLMF 7.7.13.** For `z ≠ 0` with `|ph z| < π / 4` and `0 < c < 1 / 4`, with `s = c + iy` and
`ζ = π² z⁴ / 16`,
`f(z) = (2π)^{-3/2} (2π)⁻¹ ∫ ζ^{-s} Γ(s) Γ(s + 1/2) Γ(s + 3/4) Γ(1/4 - s) dy`,
and the integral converges absolutely. -/
theorem fresnelAuxF_eq_mellinBarnes {z : ℂ} (hz : |z.im| < z.re) {c : ℝ} (hc : 0 < c)
    (hc₁ : c < 1 / 4) :
    Integrable (fun y : ℝ ↦ (π ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + y * I)) *
        (Gamma (c + y * I) * Gamma (c + y * I + 1 / 2) * Gamma (c + y * I + 3 / 4) *
          Gamma (1 / 4 - (c + y * I)))) ∧
      fresnelAuxF z = ((2 * π : ℂ) ^ (3 / 2 : ℂ))⁻¹ * ((2 * π : ℂ)⁻¹ *
        ∫ y : ℝ, (π ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + y * I)) *
          (Gamma (c + y * I) * Gamma (c + y * I + 1 / 2) * Gamma (c + y * I + 3 / 4) *
            Gamma (1 / 4 - (c + y * I)))) := by
  have h := laplace_eq_mellinBarnes (a := 1 / 2) hz hc (by norm_num; linarith)
    (by norm_num; linarith)
  rw [show (1 - 1 / 2 / 2 : ℂ) = 3 / 4 by norm_num, show (1 / 2 / 2 : ℂ) = 1 / 4 by norm_num] at h
  refine ⟨h.1, ?_⟩
  rw [fresnelAuxF_eq_integral hz.le, ← h.2]
  refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
  have hp : (t : ℂ) ^ (1 / 2 - 1 : ℂ) = (√t : ℂ)⁻¹ := by
    rw [show (1 / 2 - 1 : ℂ) = -1 / 2 by norm_num, ofReal_cpow_neg_one_half ht.le]
  rw [hp, add_comm (1 : ℂ), mul_div_right_comm]
  field_simp

/-- **DLMF 7.7.14.** For `z ≠ 0` with `|ph z| < π / 4` and `0 < c < 3 / 4`, with `s = c + iy` and
`ζ = π² z⁴ / 16`,
`g(z) = (2π)^{-3/2} (2π)⁻¹ ∫ ζ^{-s} Γ(s) Γ(s + 1/2) Γ(s + 1/4) Γ(3/4 - s) dy`,
and the integral converges absolutely. -/
theorem fresnelAuxG_eq_mellinBarnes {z : ℂ} (hz : |z.im| < z.re) {c : ℝ} (hc : 0 < c)
    (hc₃ : c < 3 / 4) :
    Integrable (fun y : ℝ ↦ (π ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + y * I)) *
        (Gamma (c + y * I) * Gamma (c + y * I + 1 / 2) * Gamma (c + y * I + 1 / 4) *
          Gamma (3 / 4 - (c + y * I)))) ∧
      fresnelAuxG z = ((2 * π : ℂ) ^ (3 / 2 : ℂ))⁻¹ * ((2 * π : ℂ)⁻¹ *
        ∫ y : ℝ, (π ^ 2 * z ^ 4 / 16) ^ (-((c : ℂ) + y * I)) *
          (Gamma (c + y * I) * Gamma (c + y * I + 1 / 2) * Gamma (c + y * I + 1 / 4) *
            Gamma (3 / 4 - (c + y * I)))) := by
  have h := laplace_eq_mellinBarnes (a := 3 / 2) hz hc (by norm_num; linarith)
    (by norm_num; linarith)
  rw [show (1 - 3 / 2 / 2 : ℂ) = 1 / 4 by norm_num, show (3 / 2 / 2 : ℂ) = 3 / 4 by norm_num] at h
  refine ⟨h.1, ?_⟩
  rw [fresnelAuxG_eq_integral hz.le, ← h.2]
  refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
  have hp : (t : ℂ) ^ (3 / 2 - 1 : ℂ) = (√t : ℂ) := by
    rw [show (3 / 2 - 1 : ℂ) = 1 / 2 by norm_num, ofReal_sqrt_eq_cpow ht.le]
  rw [hp, add_comm (1 : ℂ), show (π * z ^ 2 / 2 * t : ℂ) = π * z ^ 2 * t / 2 by ring]
  ring

end TauCeti
