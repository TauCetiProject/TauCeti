/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic
import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Relations
import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Series
import TauCeti.Analysis.SpecialFunctions.Erf.IncompleteGamma
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.HalfInteger
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Hypergeometric forms of the Fresnel integrals

This file expresses the Fresnel integrals `C` and `S` through Mathlib's regularized
hypergeometric function `Complex.regularizedHGFun` for every complex `z`. An unregularized
function is the regularized one times the product of the values of `Γ` at the lower parameters:
`M(a, b, z) = Γ(b) 𝐌(a, b, z)` and `₁F₂(a; b, c; z) = Γ(b) Γ(c) 𝐅(a; b, c; z)`.

## Main results

* `TauCeti.fresnelC_add_I_mul_fresnelS_eq_mul_regularizedHGFun`,
  `TauCeti.fresnelC_add_I_mul_fresnelS_eq_mul_exp_mul_regularizedHGFun`: the Kummer forms
  `C(z) + i S(z) = z M(½, 3/2, πiz²/2) = z e^{πiz²/2} M(1, 3/2, -πiz²/2)` (DLMF 7.11.6).
* `TauCeti.fresnelC_eq_mul_regularizedHGFun`: `C(z) = z ₁F₂(¼; 5/4, ½; -π²z⁴/16)` (DLMF 7.11.7).
* `TauCeti.fresnelS_eq_mul_regularizedHGFun`: `S(z) = (πz³/6) ₁F₂(¾; 7/4, 3/2; -π²z⁴/16)`
  (DLMF 7.11.8).

The statements and the comparison of the Maclaurin series with the `₁F₂` series are adapted from
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ErrorFunctions/Relations.lean` (`fresnel_kummerM_pair`, `fresnelC_hypergeometric`,
`fresnelS_hypergeometric`).

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §7.11, <https://dlmf.nist.gov/7.11>.
-/

public section

noncomputable section

open Complex

open scoped Nat Real

namespace TauCeti

/-- **The Kummer form of the Fresnel integrals** (DLMF 7.11.6):
`C(z) + i S(z) = z M(½, 3/2, πiz²/2)` for every complex `z`, with
`M(½, 3/2, ·) = Γ(3/2) 𝐌(½, 3/2, ·)` and `𝐌` Mathlib's regularized Kummer function. -/
theorem fresnelC_add_I_mul_fresnelS_eq_mul_regularizedHGFun (z : ℂ) :
    fresnelC z + I * fresnelS z =
      z * Gamma (3 / 2) * regularizedHGFun {1 / 2} {3 / 2} (π * I * z ^ 2 / 2) := by
  rw [fresnelC_add_I_mul_fresnelS, Complex.erf_eq_mul_regularizedHGFun, ← mul_assoc,
    one_add_I_div_two_mul_sqrt_pi_mul_one_sub_I_div_two_mul, sqrt_pi_mul_one_sub_I_div_two_mul_sq,
    neg_neg, Gamma_three_halves, mul_comm z]

/-- **The second Kummer form of the Fresnel integrals** (DLMF 7.11.6):
`C(z) + i S(z) = z e^{πiz²/2} M(1, 3/2, -πiz²/2)` for every complex `z`, with
`M(1, 3/2, ·) = Γ(3/2) 𝐌(1, 3/2, ·)` and `𝐌` Mathlib's regularized Kummer function. -/
theorem fresnelC_add_I_mul_fresnelS_eq_mul_exp_mul_regularizedHGFun (z : ℂ) :
    fresnelC z + I * fresnelS z = z * Gamma (3 / 2) * cexp (π * I * z ^ 2 / 2) *
      regularizedHGFun {1} {3 / 2} (-(π * I * z ^ 2 / 2)) := by
  rw [fresnelC_add_I_mul_fresnelS, Complex.erf_eq_mul_exp_mul_regularizedHGFun,
    ← mul_assoc, ← mul_assoc, one_add_I_div_two_mul_sqrt_pi_mul_one_sub_I_div_two_mul,
    sqrt_pi_mul_one_sub_I_div_two_mul_sq, neg_neg, Gamma_three_halves, mul_comm z]

/-- The scaling between the arguments of the Maclaurin series and of the `₁F₂` series:
`4ⁿ (-π²z⁴/16)ⁿ = (-1)ⁿ (π/2)^{2n} z^{4n}`. -/
private theorem four_pow_mul_neg_pow (z : ℂ) (n : ℕ) :
    4 ^ n * (-(π ^ 2 * z ^ 4 / 16)) ^ n = (-1) ^ n * (π / 2 : ℂ) ^ (2 * n) * z ^ (4 * n) := by
  have h : 4 * -(π ^ 2 * z ^ 4 / 16) = -1 * (π / 2 : ℂ) ^ 2 * z ^ 4 := by ring
  rw [← mul_pow, h, mul_pow, mul_pow, ← pow_mul, ← pow_mul]

/-- Removing the parameter pair `p/4, p/4 + 1` from the Fresnel coefficients. -/
private theorem fresnel_regularizedHGFunCoeff {p b : ℂ} (hp : ∀ m : ℕ, p / 4 ≠ -m)
    (hb : b = p / 4 + 1) (c : ℂ) (n : ℕ) :
    Gamma b * Gamma c * regularizedHGFunCoeff {p / 4} {b, c} n =
      p / (4 * n + p) * (Gamma c * regularizedHGFunCoeff 0 {c} n) := by
  have h := Gamma_add_one_mul_regularizedHGFunCoeff_cons_cons hp 0 {c} n
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have hn : p / 4 / (p / 4 + n) = p / (4 * n + p) := by
    rw [← mul_div_mul_left _ _ h4, mul_add, mul_div_cancel₀ _ h4, add_comm]
  rw [← hb, Multiset.cons_zero, ← Multiset.insert_eq_cons, hn] at h
  linear_combination Gamma c * h

/-- **`C` as a `₁F₂`** (DLMF 7.11.7): `C(z) = z ₁F₂(¼; 5/4, ½; -π²z⁴/16)` for every complex `z`,
with `₁F₂(¼; 5/4, ½; ·) = Γ(5/4) Γ(½) 𝐅(¼; 5/4, ½; ·)` and `𝐅` Mathlib's regularized
hypergeometric function. -/
theorem fresnelC_eq_mul_regularizedHGFun (z : ℂ) :
    fresnelC z = z * (Gamma (5 / 4) * Gamma (1 / 2)) *
      regularizedHGFun {1 / 4} {5 / 4, 1 / 2} (-(π ^ 2 * z ^ 4 / 16)) := by
  refine (hasSum_fresnelC z).unique (((hasSum_regularizedHGFun (a := {1 / 4})
    (b := {5 / 4, 1 / 2}) (by simp) _).mul_left _).congr_fun fun n => ?_)
  calc (-1) ^ n * (π / 2 : ℂ) ^ (2 * n) * z ^ (4 * n + 1) / ((2 * n)! * (4 * n + 1))
      = z * (1 / (4 * n + 1)) * (4 ^ n / (2 * n)!) * (-(π ^ 2 * z ^ 4 / 16)) ^ n := by
        rw [← div_div]
        linear_combination -(z / (2 * n)! / (4 * n + 1)) * four_pow_mul_neg_pow z n
    _ = z * (Gamma (5 / 4) * Gamma (1 / 2)) * (regularizedHGFunCoeff {1 / 4} {5 / 4, 1 / 2} n *
          (-(π ^ 2 * z ^ 4 / 16)) ^ n) := by
        rw [← mul_assoc, mul_assoc _ (Gamma _ * _),
          fresnel_regularizedHGFunCoeff (p := 1) (ne_neg_natCast_of_re_pos (by norm_num))
            (by norm_num), Gamma_one_half_mul_regularizedHGFunCoeff,
          Multiset.map_zero, Multiset.prod_zero, one_mul, ← mul_assoc]

/-- **`S` as a `₁F₂`** (DLMF 7.11.8): `S(z) = (πz³/6) ₁F₂(¾; 7/4, 3/2; -π²z⁴/16)` for every
complex `z`, with `₁F₂(¾; 7/4, 3/2; ·) = Γ(7/4) Γ(3/2) 𝐅(¾; 7/4, 3/2; ·)` and `𝐅` Mathlib's
regularized hypergeometric function. -/
theorem fresnelS_eq_mul_regularizedHGFun (z : ℂ) :
    fresnelS z = π * z ^ 3 / 6 * (Gamma (7 / 4) * Gamma (3 / 2)) *
      regularizedHGFun {3 / 4} {7 / 4, 3 / 2} (-(π ^ 2 * z ^ 4 / 16)) := by
  refine (hasSum_fresnelS z).unique (((hasSum_regularizedHGFun (a := {3 / 4})
    (b := {7 / 4, 3 / 2}) (by simp) _).mul_left _).congr_fun fun n => ?_)
  calc (-1) ^ n * (π / 2 : ℂ) ^ (2 * n + 1) * z ^ (4 * n + 3) / ((2 * n + 1)! * (4 * n + 3))
      = π * z ^ 3 / 6 * (3 / (4 * n + 3)) * (4 ^ n / (2 * n + 1)!) *
          (-(π ^ 2 * z ^ 4 / 16)) ^ n := by
        rw [← div_div]
        linear_combination -(π * z ^ 3 / 2 / (2 * n + 1)! / (4 * n + 3)) *
          four_pow_mul_neg_pow z n
    _ = π * z ^ 3 / 6 * (Gamma (7 / 4) * Gamma (3 / 2)) *
          (regularizedHGFunCoeff {3 / 4} {7 / 4, 3 / 2} n * (-(π ^ 2 * z ^ 4 / 16)) ^ n) := by
        rw [← mul_assoc, mul_assoc _ (Gamma _ * _),
          fresnel_regularizedHGFunCoeff (p := 3) (ne_neg_natCast_of_re_pos (by norm_num))
            (by norm_num), Gamma_three_halves_mul_regularizedHGFunCoeff,
          Multiset.map_zero, Multiset.prod_zero, one_mul, ← mul_assoc]

end TauCeti
