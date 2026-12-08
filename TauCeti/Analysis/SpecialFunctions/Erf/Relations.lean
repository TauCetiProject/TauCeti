/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic

/-!
# Interrelations of the Fresnel and error functions

This file proves DLMF 7.5.7–7.5.10 for both signs as identities of entire functions,
expressing the Fresnel integrals and their auxiliary functions through `erf`, `erfc`, and
the Faddeeva function.

## Main results

* `TauCeti.fresnelC_add_I_mul_fresnelS`, `TauCeti.fresnelC_sub_I_mul_fresnelS`:
  `C(z) ± i S(z) = ((1 ± i)/2) erf ζ` with `ζ = (√π/2)(1 ∓ i) z` (DLMF 7.5.7–7.5.8).
* `TauCeti.fresnelC_add_I_mul_fresnelS_eq_faddeeva`,
  `TauCeti.fresnelC_sub_I_mul_fresnelS_eq_faddeeva`: the same through `w(iζ)` (DLMF 7.5.9).
* `TauCeti.fresnelAuxG_add_I_mul_fresnelAuxF`, `TauCeti.fresnelAuxG_sub_I_mul_fresnelAuxF`:
  `g(z) ± i f(z) = ((1 ± i)/2) e^{ζ²} erfc ζ` (DLMF 7.5.10).

The error-function reflection formulas DLMF 7.4.1–7.4.3 and the Dawson relations 7.5.1
are in `TauCeti.Analysis.SpecialFunctions.Erf.Complex`. Dawson's reflection formula 7.4.4
is in `TauCeti.Analysis.SpecialFunctions.Dawson`. The Fresnel formulas 7.4.5–7.4.8,
7.5.2–7.5.6, and the real-axis modulus formulas 7.5.11–7.5.12 are in
`TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic`. DLMF 7.5.13 is not included here.

## Implementation notes

DLMF 7.5.8 is proved by differentiation: the two sides have the same derivative and vanish at
`0`. The lower sign follows from the upper one at `iz`.

The statements and proofs are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/ErrorFunctions/Relations.lean`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §7.5, <https://dlmf.nist.gov/7.5>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 2 §4.2, (4.07),
  p. 44.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, (2.4.6), p. 22.
-/

public section

noncomputable section

open Complex Set MeasureTheory

open scoped Real ComplexConjugate

namespace TauCeti

/-- `((√π/2)(1 − i) z)² = −πiz²/2`. -/
private theorem sqrt_pi_mul_one_sub_I_sq (z : ℂ) :
    ((Real.sqrt π : ℂ) * (1 - I) / 2 * z) ^ 2 = -(π * I * z ^ 2 / 2) := by
  have hsq : (Real.sqrt π : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  linear_combination (1 - I) ^ 2 / 4 * z ^ 2 * hsq + π * z ^ 2 / 4 * I_sq

/-- `((√π/2)(1 + i) z)² = πiz²/2`. -/
private theorem sqrt_pi_mul_one_add_I_sq (z : ℂ) :
    ((Real.sqrt π : ℂ) * (1 + I) / 2 * z) ^ 2 = π * I * z ^ 2 / 2 := by
  have hsq : (Real.sqrt π : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  linear_combination (1 + I) ^ 2 / 4 * z ^ 2 * hsq + π * z ^ 2 / 4 * I_sq

/-- **The Fresnel integrals through the error function** (DLMF 7.5.7–7.5.8, upper signs):
`C(z) + i S(z) = ((1 + i)/2) erf ζ` with `ζ = (√π/2)(1 − i) z`. -/
theorem fresnelC_add_I_mul_fresnelS (z : ℂ) :
    fresnelC z + I * fresnelS z =
      (1 + I) / 2 * Complex.erf ((Real.sqrt π : ℂ) * (1 - I) / 2 * z) := by
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hd (w : ℂ) : HasDerivAt (fun w => fresnelC w + I * fresnelS w -
      (1 + I) / 2 * Complex.erf ((Real.sqrt π : ℂ) * (1 - I) / 2 * w)) 0 w := by
    have hf := (hasDerivAt_fresnelC w).add ((hasDerivAt_fresnelS w).const_mul I)
    have hg := ((Complex.hasDerivAt_erf ((Real.sqrt π : ℂ) * (1 - I) / 2 * w)).comp w
      ((hasDerivAt_id w).const_mul ((Real.sqrt π : ℂ) * (1 - I) / 2))).const_mul ((1 + I) / 2)
    refine (hf.sub hg).congr_deriv ?_
    have harg : (π : ℂ) * I * w ^ 2 / 2 = π * w ^ 2 / 2 * I := by ring
    rw [sqrt_pi_mul_one_sub_I_sq, neg_neg, harg, Complex.exp_mul_I]
    field_simp
    linear_combination (Complex.cos (π * w ^ 2 / 2) + Complex.sin (π * w ^ 2 / 2) * I) * I_sq
  have h := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv)
    z 0
  simp only [fresnelC_zero, fresnelS_zero, mul_zero, Complex.erf_zero, add_zero, sub_zero] at h
  linear_combination h

/-- **The Fresnel integrals through the error function** (DLMF 7.5.7–7.5.8, lower signs):
`C(z) − i S(z) = ((1 − i)/2) erf ζ` with `ζ = (√π/2)(1 + i) z`. -/
theorem fresnelC_sub_I_mul_fresnelS (z : ℂ) :
    fresnelC z - I * fresnelS z =
      (1 - I) / 2 * Complex.erf ((Real.sqrt π : ℂ) * (1 + I) / 2 * z) := by
  have h := fresnelC_add_I_mul_fresnelS (I * z)
  have harg : (Real.sqrt π : ℂ) * (1 - I) / 2 * (I * z) = (Real.sqrt π : ℂ) * (1 + I) / 2 * z := by
    linear_combination -(Real.sqrt π : ℂ) / 2 * z * I_sq
  rw [fresnelC_I_mul, fresnelS_I_mul, harg] at h
  linear_combination -I * h + (fresnelC z - I * fresnelS z -
    Complex.erf ((Real.sqrt π : ℂ) * (1 + I) / 2 * z) / 2) * I_sq

/-- **The Fresnel integrals through the Faddeeva function** (DLMF 7.5.9, upper signs):
`C(z) + i S(z) = ((1 + i)/2)(1 − e^{πiz²/2} w(iζ))` with `ζ = (√π/2)(1 − i) z`. -/
theorem fresnelC_add_I_mul_fresnelS_eq_faddeeva (z : ℂ) :
    fresnelC z + I * fresnelS z = (1 + I) / 2 *
      (1 - cexp (π * I * z ^ 2 / 2) * faddeeva (I * ((Real.sqrt π : ℂ) * (1 - I) / 2 * z))) := by
  have hexp : cexp (π * I * z ^ 2 / 2) * cexp (-(π * I * z ^ 2 / 2)) = 1 := by
    simp [Complex.exp_neg]
  rw [fresnelC_add_I_mul_fresnelS, faddeeva_I_mul, sqrt_pi_mul_one_sub_I_sq,
    Complex.erfc_def]
  linear_combination (1 + I) / 2 *
    (1 - Complex.erf ((Real.sqrt π : ℂ) * (1 - I) / 2 * z)) * hexp

/-- **The Fresnel integrals through the Faddeeva function** (DLMF 7.5.9, lower signs):
`C(z) − i S(z) = ((1 − i)/2)(1 − e^{−πiz²/2} w(iζ))` with `ζ = (√π/2)(1 + i) z`. -/
theorem fresnelC_sub_I_mul_fresnelS_eq_faddeeva (z : ℂ) :
    fresnelC z - I * fresnelS z = (1 - I) / 2 *
      (1 - cexp (-(π * I * z ^ 2 / 2)) *
        faddeeva (I * ((Real.sqrt π : ℂ) * (1 + I) / 2 * z))) := by
  have hexp : cexp (-(π * I * z ^ 2 / 2)) * cexp (π * I * z ^ 2 / 2) = 1 := by
    simp [Complex.exp_neg]
  rw [fresnelC_sub_I_mul_fresnelS, faddeeva_I_mul, sqrt_pi_mul_one_add_I_sq,
    Complex.erfc_def]
  linear_combination (1 - I) / 2 *
    (1 - Complex.erf ((Real.sqrt π : ℂ) * (1 + I) / 2 * z)) * hexp

/-- **The auxiliary Fresnel functions through `erfc`** (DLMF 7.5.10, upper signs):
`g(z) + i f(z) = ((1 + i)/2) e^{ζ²} erfc ζ` with `ζ = (√π/2)(1 − i) z`. -/
theorem fresnelAuxG_add_I_mul_fresnelAuxF (z : ℂ) :
    fresnelAuxG z + I * fresnelAuxF z =
      (1 + I) / 2 * cexp (((Real.sqrt π : ℂ) * (1 - I) / 2 * z) ^ 2) *
        Complex.erfc ((Real.sqrt π : ℂ) * (1 - I) / 2 * z) := by
  have hexp : cexp (-(π * I * z ^ 2 / 2)) * cexp (π * I * z ^ 2 / 2) = 1 := by
    simp [Complex.exp_neg]
  have h := exp_mul_fresnelAuxG_add_I_mul_fresnelAuxF z
  rw [fresnelC_add_I_mul_fresnelS] at h
  rw [sqrt_pi_mul_one_sub_I_sq, Complex.erfc_def]
  linear_combination cexp (-(π * I * z ^ 2 / 2)) * h -
    (fresnelAuxG z + I * fresnelAuxF z) * hexp

/-- **The auxiliary Fresnel functions through `erfc`** (DLMF 7.5.10, lower signs):
`g(z) − i f(z) = ((1 − i)/2) e^{ζ²} erfc ζ` with `ζ = (√π/2)(1 + i) z`. -/
theorem fresnelAuxG_sub_I_mul_fresnelAuxF (z : ℂ) :
    fresnelAuxG z - I * fresnelAuxF z =
      (1 - I) / 2 * cexp (((Real.sqrt π : ℂ) * (1 + I) / 2 * z) ^ 2) *
        Complex.erfc ((Real.sqrt π : ℂ) * (1 + I) / 2 * z) := by
  have hexp : cexp (π * I * z ^ 2 / 2) * cexp (-(π * I * z ^ 2 / 2)) = 1 := by
    simp [Complex.exp_neg]
  have h := exp_mul_fresnelAuxG_sub_I_mul_fresnelAuxF z
  rw [fresnelC_sub_I_mul_fresnelS] at h
  rw [sqrt_pi_mul_one_add_I_sq, Complex.erfc_def]
  linear_combination cexp (π * I * z ^ 2 / 2) * h -
    (fresnelAuxG z - I * fresnelAuxF z) * hexp

end TauCeti
