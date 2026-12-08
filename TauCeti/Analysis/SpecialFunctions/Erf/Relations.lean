/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic

/-!
# Symmetries and interrelations of the error functions

This file proves the reflection formulas of DLMF §7.4 and the interrelations of DLMF §7.5 for
the Faddeeva function `w = TauCeti.faddeeva`, Dawson's integral `F = TauCeti.dawson`, the
Fresnel integrals `C`, `S`, `ℱ` and the auxiliary functions `f`, `g`, all as identities of entire
functions.

## Main results

* `TauCeti.faddeeva_neg`: `w(−z) = 2e^{−z²} − w(z)` (DLMF 7.4.3).
* `TauCeti.fresnelC_I_mul`, `TauCeti.fresnelS_I_mul`: `C(iz) = i C(z)` and `S(iz) = −i S(z)`
  (DLMF 7.4.6).
* `TauCeti.fresnelAuxF_I_mul`, `TauCeti.fresnelAuxG_I_mul`, `TauCeti.fresnelAuxF_neg`,
  `TauCeti.fresnelAuxG_neg`: the auxiliary functions at `iz` and at `−z` (DLMF 7.4.7–7.4.8).
* `TauCeti.dawson_conj`, `TauCeti.fresnelC_ofReal_im`, `TauCeti.fresnelS_ofReal_im`: `F` commutes
  with conjugation, and `C`, `S`, `f`, `g` are real on the real axis.
* `TauCeti.dawson_eq_faddeeva`, `TauCeti.dawson_eq_erf_I_mul`:
  `F(z) = (i√π/2)(e^{−z²} − w(z)) = −(i√π/2) e^{−z²} erf(iz)` (DLMF 7.5.1).
* `TauCeti.fresnelC_eq_fresnelAux`, `TauCeti.fresnelS_eq_fresnelAux`: `C` and `S` through `f` and
  `g` (DLMF 7.5.3–7.5.4).
* `TauCeti.exp_mul_fresnelTail`: `e^{−πiz²/2} ℱ(z) = g(z) + i f(z)` (DLMF 7.5.5), and
  `TauCeti.exp_mul_fresnelAuxG_add_I_mul_fresnelAuxF`,
  `TauCeti.exp_mul_fresnelAuxG_sub_I_mul_fresnelAuxF`: DLMF 7.5.6 for the two signs.
* `TauCeti.fresnelC_add_I_mul_fresnelS`, `TauCeti.fresnelC_sub_I_mul_fresnelS`:
  `C(z) ± i S(z) = ((1 ± i)/2) erf ζ` with `ζ = (√π/2)(1 ∓ i) z` (DLMF 7.5.7–7.5.8).
* `TauCeti.fresnelC_add_I_mul_fresnelS_eq_faddeeva`,
  `TauCeti.fresnelC_sub_I_mul_fresnelS_eq_faddeeva`: the same through `w(iζ)` (DLMF 7.5.9).
* `TauCeti.fresnelAuxG_add_I_mul_fresnelAuxF`, `TauCeti.fresnelAuxG_sub_I_mul_fresnelAuxF`:
  `g(z) ± i f(z) = ((1 ± i)/2) e^{ζ²} erfc ζ` (DLMF 7.5.10).
* `TauCeti.norm_fresnelTail_ofReal_sq`, `TauCeti.norm_fresnelTail_ofReal_sq_eq_neg`: the squared
  modulus of `ℱ` on the real axis (DLMF 7.5.11–7.5.12).

## Implementation notes

DLMF 7.5.8 is proved by differentiation: the two sides have the same derivative and vanish at
`0`. The lower sign follows from the upper one at `iz`. DLMF 7.5.11 and 7.5.12 are stated by
DLMF for `x ≥ 0` and for `x ≤ 0`; both hold for every real `x`.

The statements and proofs are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/ErrorFunctions/Relations.lean`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §7.4, <https://dlmf.nist.gov/7.4>, and
  §7.5, <https://dlmf.nist.gov/7.5>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §11.1, p. 276.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 2 §4.2, (4.07),
  p. 44.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, (2.4.6), p. 22.
-/

public section

noncomputable section

open Complex Set MeasureTheory

open scoped Real ComplexConjugate

namespace TauCeti

/-! ### Reflection formulas -/

/-- `w(−z) = 2e^{−z²} − w(z)` (DLMF 7.4.3). -/
theorem faddeeva_neg (z : ℂ) : faddeeva (-z) = 2 * cexp (-z ^ 2) - faddeeva z := by
  rw [faddeeva_def, faddeeva_def, neg_sq, mul_neg, Complex.erfc_neg]
  ring

/-- `w(zi) = e^{z²} erfc z`. -/
theorem faddeeva_mul_I (z : ℂ) : faddeeva (z * I) = cexp (z ^ 2) * Complex.erfc z := by
  have h1 : -I * (z * I) = z := by linear_combination -z * I_sq
  have h2 : -(z * I) ^ 2 = z ^ 2 := by linear_combination -z ^ 2 * I_sq
  rw [faddeeva_def, h1, h2]

/-- `C(iz) = i C(z)` (DLMF 7.4.6). -/
theorem fresnelC_I_mul (z : ℂ) : fresnelC (I * z) = I * fresnelC z := by
  have h (s : ℝ) : I * z * Complex.cos (π * ((s : ℂ) * (I * z)) ^ 2 / 2) =
      I * (z * Complex.cos (π * ((s : ℂ) * z) ^ 2 / 2)) := by
    have harg : (π : ℂ) * ((s : ℂ) * (I * z)) ^ 2 / 2 = -(π * ((s : ℂ) * z) ^ 2 / 2) := by
      linear_combination π * ((s : ℂ) * z) ^ 2 / 2 * I_sq
    rw [harg, Complex.cos_neg, mul_assoc]
  rw [fresnelC_def, fresnelC_def, funext h, intervalIntegral.integral_const_mul]

/-- `S(iz) = −i S(z)` (DLMF 7.4.6). -/
theorem fresnelS_I_mul (z : ℂ) : fresnelS (I * z) = -I * fresnelS z := by
  have h (s : ℝ) : I * z * Complex.sin (π * ((s : ℂ) * (I * z)) ^ 2 / 2) =
      -I * (z * Complex.sin (π * ((s : ℂ) * z) ^ 2 / 2)) := by
    have harg : (π : ℂ) * ((s : ℂ) * (I * z)) ^ 2 / 2 = -(π * ((s : ℂ) * z) ^ 2 / 2) := by
      linear_combination π * ((s : ℂ) * z) ^ 2 / 2 * I_sq
    rw [harg, Complex.sin_neg]
    ring
  rw [fresnelS_def, fresnelS_def, funext h, intervalIntegral.integral_const_mul]

/-- `e^{πi/4 − πiz²/2}/√2 = ((1 + i)/2)(cos(πz²/2) − i sin(πz²/2))`. -/
private theorem exp_quarter_sub_div_sqrt_two (z : ℂ) :
    cexp (π * I / 4 - π * I * z ^ 2 / 2) / (Real.sqrt 2 : ℂ) =
      (1 + I) / 2 * (Complex.cos (π * z ^ 2 / 2) - I * Complex.sin (π * z ^ 2 / 2)) := by
  have hc : Complex.cos ((π : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    exact_mod_cast Real.cos_pi_div_four
  have hs : Complex.sin ((π : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    exact_mod_cast Real.sin_pi_div_four
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have harg : (π : ℂ) * I / 4 - π * I * z ^ 2 / 2 = (π : ℂ) / 4 * I + -(π * z ^ 2 / 2) * I := by
    ring
  rw [harg, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I, hc, hs, Complex.cos_neg,
    Complex.sin_neg]
  field_simp
  ring

/-- `e^{−πi/4 − πiz²/2}/√2 = ((1 − i)/2)(cos(πz²/2) − i sin(πz²/2))`. -/
private theorem exp_neg_quarter_sub_div_sqrt_two (z : ℂ) :
    cexp (-(π * I / 4) - π * I * z ^ 2 / 2) / (Real.sqrt 2 : ℂ) =
      (1 - I) / 2 * (Complex.cos (π * z ^ 2 / 2) - I * Complex.sin (π * z ^ 2 / 2)) := by
  have hc : Complex.cos ((π : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    exact_mod_cast Real.cos_pi_div_four
  have hs : Complex.sin ((π : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    exact_mod_cast Real.sin_pi_div_four
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have harg : -((π : ℂ) * I / 4) - π * I * z ^ 2 / 2 =
      -((π : ℂ) / 4) * I + -(π * z ^ 2 / 2) * I := by
    ring
  rw [harg, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, Complex.cos_neg, Complex.sin_neg, hc, hs]
  field_simp
  ring

/-- `π(iz)²/2 = −πz²/2`. -/
private theorem pi_mul_I_mul_sq_div_two (z : ℂ) :
    (π : ℂ) * (I * z) ^ 2 / 2 = -(π * z ^ 2 / 2) := by
  linear_combination π * z ^ 2 / 2 * I_sq

/-- `f(iz) = e^{πi/4 − πiz²/2}/√2 − i f(z)` (DLMF 7.4.7). -/
theorem fresnelAuxF_I_mul (z : ℂ) :
    fresnelAuxF (I * z) =
      cexp (π * I / 4 - π * I * z ^ 2 / 2) / (Real.sqrt 2 : ℂ) - I * fresnelAuxF z := by
  have h := exp_quarter_sub_div_sqrt_two z
  rw [fresnelAuxF_def, fresnelAuxF_def, fresnelC_I_mul, fresnelS_I_mul, pi_mul_I_mul_sq_div_two,
    Complex.cos_neg, Complex.sin_neg, h]
  linear_combination Complex.sin (π * z ^ 2 / 2) / 2 * I_sq

/-- `g(iz) = e^{−πi/4 − πiz²/2}/√2 + i g(z)` (DLMF 7.4.7). -/
theorem fresnelAuxG_I_mul (z : ℂ) :
    fresnelAuxG (I * z) =
      cexp (-(π * I / 4) - π * I * z ^ 2 / 2) / (Real.sqrt 2 : ℂ) + I * fresnelAuxG z := by
  have h := exp_neg_quarter_sub_div_sqrt_two z
  rw [fresnelAuxG_def, fresnelAuxG_def, fresnelC_I_mul, fresnelS_I_mul, pi_mul_I_mul_sq_div_two,
    Complex.cos_neg, Complex.sin_neg, h]
  linear_combination -Complex.sin (π * z ^ 2 / 2) / 2 * I_sq

/-- `f(−z) = √2 cos(π/4 + πz²/2) − f(z)` (DLMF 7.4.8). -/
theorem fresnelAuxF_neg (z : ℂ) :
    fresnelAuxF (-z) =
      (Real.sqrt 2 : ℂ) * Complex.cos (π / 4 + π * z ^ 2 / 2) - fresnelAuxF z := by
  have hc : Complex.cos ((π : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    exact_mod_cast Real.cos_pi_div_four
  have hs : Complex.sin ((π : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    exact_mod_cast Real.sin_pi_div_four
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  rw [fresnelAuxF_def, fresnelAuxF_def, fresnelC_neg, fresnelS_neg, neg_sq, Complex.cos_add, hc,
    hs]
  linear_combination
    -(Complex.cos (π * z ^ 2 / 2) - Complex.sin (π * z ^ 2 / 2)) / 2 * hsq

/-- `g(−z) = √2 sin(π/4 + πz²/2) − g(z)` (DLMF 7.4.8). -/
theorem fresnelAuxG_neg (z : ℂ) :
    fresnelAuxG (-z) =
      (Real.sqrt 2 : ℂ) * Complex.sin (π / 4 + π * z ^ 2 / 2) - fresnelAuxG z := by
  have hc : Complex.cos ((π : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    exact_mod_cast Real.cos_pi_div_four
  have hs : Complex.sin ((π : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    exact_mod_cast Real.sin_pi_div_four
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  rw [fresnelAuxG_def, fresnelAuxG_def, fresnelC_neg, fresnelS_neg, neg_sq, Complex.sin_add, hc,
    hs]
  linear_combination
    -(Complex.cos (π * z ^ 2 / 2) + Complex.sin (π * z ^ 2 / 2)) / 2 * hsq

/-! ### Conjugation and reality on the real axis -/

/-- `F(conj z) = conj (F z)` for Dawson's integral. -/
theorem dawson_conj (z : ℂ) : dawson (conj z) = conj (dawson z) := by
  rw [dawson_def, dawson_def, TauCeti.intervalIntegral.integral_mul_comp_mul_conj
    (f := fun u : ℂ => cexp (u ^ 2)) (fun u => by simp [← exp_conj]), map_mul, ← exp_conj]
  simp

/-- `f(conj z) = conj (f z)`. -/
theorem fresnelAuxF_conj (z : ℂ) : fresnelAuxF (conj z) = conj (fresnelAuxF z) := by
  simp [fresnelAuxF_def, fresnelC_conj, fresnelS_conj, ← cos_conj, ← sin_conj, map_ofNat]

/-- `g(conj z) = conj (g z)`. -/
theorem fresnelAuxG_conj (z : ℂ) : fresnelAuxG (conj z) = conj (fresnelAuxG z) := by
  simp [fresnelAuxG_def, fresnelC_conj, fresnelS_conj, ← cos_conj, ← sin_conj, map_ofNat]

/-- `C` is real on the real axis. -/
@[simp]
theorem fresnelC_ofReal_im (x : ℝ) : (fresnelC x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← fresnelC_conj, conj_ofReal])

/-- `S` is real on the real axis. -/
@[simp]
theorem fresnelS_ofReal_im (x : ℝ) : (fresnelS x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← fresnelS_conj, conj_ofReal])

/-- `f` is real on the real axis. -/
@[simp]
theorem fresnelAuxF_ofReal_im (x : ℝ) : (fresnelAuxF x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← fresnelAuxF_conj, conj_ofReal])

/-- `g` is real on the real axis. -/
@[simp]
theorem fresnelAuxG_ofReal_im (x : ℝ) : (fresnelAuxG x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← fresnelAuxG_conj, conj_ofReal])

/-! ### Interrelations -/

/-- **Dawson's integral through the error function** (DLMF 7.5.1):
`F(z) = −(i√π/2) e^{−z²} erf(iz)`. -/
theorem dawson_eq_erf_I_mul (z : ℂ) :
    dawson z = -I * (Real.sqrt π : ℂ) / 2 * (cexp (-z ^ 2) * Complex.erf (I * z)) := by
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hexp : cexp (-z ^ 2) * cexp (z ^ 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [Complex.erf_I_mul]
  field_simp
  linear_combination dawson z * (cexp (-z ^ 2) * cexp (z ^ 2)) * I_sq - dawson z * hexp

/-- **Dawson's integral through the Faddeeva function** (DLMF 7.5.1):
`F(z) = (i√π/2)(e^{−z²} − w(z))`. -/
theorem dawson_eq_faddeeva (z : ℂ) :
    dawson z = I * (Real.sqrt π : ℂ) / 2 * (cexp (-z ^ 2) - faddeeva z) := by
  rw [faddeeva_def, Complex.erfc_def, neg_mul, Complex.erf_neg, dawson_eq_erf_I_mul]
  ring

/-- `C(z) = ½ + f(z) sin(πz²/2) − g(z) cos(πz²/2)` (DLMF 7.5.3). -/
theorem fresnelC_eq_fresnelAux (z : ℂ) :
    fresnelC z = 1 / 2 + fresnelAuxF z * Complex.sin (π * z ^ 2 / 2) -
      fresnelAuxG z * Complex.cos (π * z ^ 2 / 2) := by
  rw [fresnelAuxF_def, fresnelAuxG_def]
  linear_combination -(fresnelC z - 1 / 2) * Complex.sin_sq_add_cos_sq (π * z ^ 2 / 2)

/-- `S(z) = ½ − f(z) cos(πz²/2) − g(z) sin(πz²/2)` (DLMF 7.5.4). -/
theorem fresnelS_eq_fresnelAux (z : ℂ) :
    fresnelS z = 1 / 2 - fresnelAuxF z * Complex.cos (π * z ^ 2 / 2) -
      fresnelAuxG z * Complex.sin (π * z ^ 2 / 2) := by
  rw [fresnelAuxF_def, fresnelAuxG_def]
  linear_combination -(fresnelS z - 1 / 2) * Complex.sin_sq_add_cos_sq (π * z ^ 2 / 2)

/-- `e^{πiz²/2} (g(z) + i f(z)) = (1 + i)/2 − (C(z) + i S(z))` (DLMF 7.5.6, upper signs). -/
theorem exp_mul_fresnelAuxG_add_I_mul_fresnelAuxF (z : ℂ) :
    cexp (π * I * z ^ 2 / 2) * (fresnelAuxG z + I * fresnelAuxF z) =
      (1 + I) / 2 - (fresnelC z + I * fresnelS z) := by
  have harg : (π : ℂ) * I * z ^ 2 / 2 = π * z ^ 2 / 2 * I := by ring
  rw [harg, Complex.exp_mul_I, fresnelAuxF_def, fresnelAuxG_def]
  linear_combination (1 / 2 - fresnelC z + I * (1 / 2 - fresnelS z)) *
    Complex.sin_sq_add_cos_sq (π * z ^ 2 / 2) +
    ((1 / 2 - fresnelS z) * Complex.cos (π * z ^ 2 / 2) * Complex.sin (π * z ^ 2 / 2) -
      (1 / 2 - fresnelC z) * Complex.sin (π * z ^ 2 / 2) ^ 2) * I_sq

/-- `e^{−πiz²/2} (g(z) − i f(z)) = (1 − i)/2 − (C(z) − i S(z))` (DLMF 7.5.6, lower signs). -/
theorem exp_mul_fresnelAuxG_sub_I_mul_fresnelAuxF (z : ℂ) :
    cexp (-(π * I * z ^ 2 / 2)) * (fresnelAuxG z - I * fresnelAuxF z) =
      (1 - I) / 2 - (fresnelC z - I * fresnelS z) := by
  have harg : -((π : ℂ) * I * z ^ 2 / 2) = -(π * z ^ 2 / 2) * I := by ring
  rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, fresnelAuxF_def,
    fresnelAuxG_def]
  linear_combination (1 / 2 - fresnelC z - I * (1 / 2 - fresnelS z)) *
    Complex.sin_sq_add_cos_sq (π * z ^ 2 / 2) +
    ((1 / 2 - fresnelS z) * Complex.cos (π * z ^ 2 / 2) * Complex.sin (π * z ^ 2 / 2) -
      (1 / 2 - fresnelC z) * Complex.sin (π * z ^ 2 / 2) ^ 2) * I_sq

/-- `e^{−πiz²/2} ℱ(z) = g(z) + i f(z)` (DLMF 7.5.5). -/
theorem exp_mul_fresnelTail (z : ℂ) :
    cexp (-(π * I * z ^ 2 / 2)) * fresnelTail z = fresnelAuxG z + I * fresnelAuxF z := by
  have hexp : cexp (-(π * I * z ^ 2 / 2)) * cexp (π * I * z ^ 2 / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [fresnelTail_def, ← exp_mul_fresnelAuxG_add_I_mul_fresnelAuxF]
  linear_combination (fresnelAuxG z + I * fresnelAuxF z) * hexp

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
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [fresnelC_add_I_mul_fresnelS, mul_comm I, faddeeva_mul_I, sqrt_pi_mul_one_sub_I_sq,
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
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [fresnelC_sub_I_mul_fresnelS, mul_comm I, faddeeva_mul_I, sqrt_pi_mul_one_add_I_sq,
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
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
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
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h := exp_mul_fresnelAuxG_sub_I_mul_fresnelAuxF z
  rw [fresnelC_sub_I_mul_fresnelS] at h
  rw [sqrt_pi_mul_one_add_I_sq, Complex.erfc_def]
  linear_combination cexp (π * I * z ^ 2 / 2) * h -
    (fresnelAuxG z - I * fresnelAuxF z) * hexp

/-! ### The modulus of `ℱ` on the real axis -/

/-- `|ℱ(x)|² = f(x)² + g(x)²` for real `x` (DLMF 7.5.11). -/
theorem norm_fresnelTail_ofReal_sq (x : ℝ) :
    ‖fresnelTail x‖ ^ 2 = (fresnelAuxF x).re ^ 2 + (fresnelAuxG x).re ^ 2 := by
  have h := congrArg (‖·‖) (exp_mul_fresnelTail x)
  have harg : -((π : ℂ) * I * (x : ℂ) ^ 2 / 2) = ((-(π * x ^ 2 / 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [norm_mul, harg, norm_exp_ofReal_mul_I, one_mul] at h
  rw [h, Complex.sq_norm, normSq_apply]
  simp
  ring

/-- `|ℱ(x)|² = 2 + f(−x)² + g(−x)² − 2√2 cos(π/4 + πx²/2) f(−x) − 2√2 cos(π/4 − πx²/2) g(−x)`
for real `x` (DLMF 7.5.12). -/
theorem norm_fresnelTail_ofReal_sq_eq_neg (x : ℝ) :
    ‖fresnelTail x‖ ^ 2 = 2 + (fresnelAuxF (-x)).re ^ 2 + (fresnelAuxG (-x)).re ^ 2 -
      2 * Real.sqrt 2 * Real.cos (π / 4 + π * x ^ 2 / 2) * (fresnelAuxF (-x)).re -
      2 * Real.sqrt 2 * Real.cos (π / 4 - π * x ^ 2 / 2) * (fresnelAuxG (-x)).re := by
  have hF : (fresnelAuxF x).re =
      Real.sqrt 2 * Real.cos (π / 4 + π * x ^ 2 / 2) - (fresnelAuxF (-x)).re := by
    have h := congrArg re (fresnelAuxF_neg x)
    have hcos : Complex.cos (π / 4 + π * (x : ℂ) ^ 2 / 2) =
        (Real.cos (π / 4 + π * x ^ 2 / 2) : ℂ) := by
      push_cast
      rfl
    rw [hcos, ← ofReal_mul, sub_re, ofReal_re] at h
    linarith
  have hG : (fresnelAuxG x).re =
      Real.sqrt 2 * Real.sin (π / 4 + π * x ^ 2 / 2) - (fresnelAuxG (-x)).re := by
    have h := congrArg re (fresnelAuxG_neg x)
    have hsin : Complex.sin (π / 4 + π * (x : ℂ) ^ 2 / 2) =
        (Real.sin (π / 4 + π * x ^ 2 / 2) : ℂ) := by
      push_cast
      rfl
    rw [hsin, ← ofReal_mul, sub_re, ofReal_re] at h
    linarith
  have hs : Real.sin (π / 4 + π * x ^ 2 / 2) = Real.cos (π / 4 - π * x ^ 2 / 2) := by
    rw [Real.sin_add, Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have ht := Real.sin_sq_add_cos_sq (π / 4 + π * x ^ 2 / 2)
  have htwo : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [norm_fresnelTail_ofReal_sq, hF, hG, ← hs]
  linear_combination 2 * ht + (Real.sin (π / 4 + π * x ^ 2 / 2) ^ 2 +
    Real.cos (π / 4 + π * x ^ 2 / 2) ^ 2) * htwo

end TauCeti
