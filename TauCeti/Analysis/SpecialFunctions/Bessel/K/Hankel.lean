/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Hankel
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# `K_ν` through the Hankel functions

The modified Bessel function of the second kind is a Hankel function of the rotated argument
(DLMF 10.27.8):

`K_ν(z) = ½πi e^{νπi/2} H⁽¹⁾_ν(iz)` for `−π < arg z ≤ π/2`,
`K_ν(z) = −½πi e^{−νπi/2} H⁽²⁾_ν(−iz)` for `−π/2 < arg z ≤ π`,

with `z ≠ 0`. Off the integers both follow from `K_ν = ½π (I_{−ν} − I_ν)/sin νπ`, the definition
of `Y_ν` and the rotation `I_ν(z) = e^{∓νπi/2} J_ν(±iz)` (DLMF 10.27.6,
`Complex.besselI_eq_exp_mul_besselJ_I_mul` and `Complex.besselI_eq_exp_mul_besselJ_neg_I_mul`);
the algebra reduces to `e^{νπi} = cos νπ + i sin νπ`. At the integers both sides are entire
functions of `ν` (`Complex.differentiable_besselK_left`, `Complex.differentiable_hankelH1_left`,
`Complex.differentiable_hankelH2_left`) which agree on the dense complement of the integers.

As consequences, for `z ≠ 0` (DLMF 10.27.9–10.27.11):

`πi J_ν(z) = e^{−νπi/2} K_ν(−iz) − e^{νπi/2} K_ν(iz)`,
`−π Y_ν(z) = e^{−νπi/2} K_ν(−iz) + e^{νπi/2} K_ν(iz)`,

for `−π/2 < arg z ≤ π/2`, and

`Y_ν(±iz) = e^{±(ν+1)πi/2} I_ν(z) − (2/π) e^{∓νπi/2} K_ν(z)`

for `arg z ≤ π/2` (upper signs) and `−π/2 < arg z` (lower signs). In each case the ranges are
those for which `±iz` has principal argument `arg z ± π/2`.

## Main results

* `Complex.besselK_eq_hankelH1`, `Complex.besselK_eq_hankelH2`: DLMF 10.27.8;
* `Complex.hankelH1_eq_besselK`, `Complex.hankelH2_eq_besselK`: the same solved for the Hankel
  functions;
* `Complex.pi_mul_I_mul_besselJ_eq_besselK`, `Complex.neg_pi_mul_besselY_eq_besselK`: DLMF 10.27.9
  and 10.27.10;
* `Complex.besselY_I_mul`, `Complex.besselY_neg_I_mul`: DLMF 10.27.11.

## References

* *NIST Digital Library of Mathematical Functions*, 10.27, <https://dlmf.nist.gov/10.27>.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, §3.7, (8).
-/

public section

open scoped Real

namespace Complex

/-- DLMF 10.27.8 with `H⁽¹⁾`: `K_ν(z) = ½πi e^{νπi/2} H⁽¹⁾_ν(iz)` for `z ≠ 0` with
`arg z ≤ π/2`, so that `iz` has principal argument `arg z + π/2`. -/
theorem besselK_eq_hankelH1 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : arg z ≤ π / 2) :
    besselK ν z = π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (I * z) := by
  have hIz : I * z ≠ 0 := mul_ne_zero I_ne_zero hz
  have hg := (differentiable_hankelH1_left hIz).continuous
  refine congrFun (eq_of_forall_ne_intCast (f := fun ν => besselK ν z)
    (g := fun ν => π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (I * z))
    (differentiable_besselK_left z).continuous (by fun_prop) (fun μ hμ => ?_)) ν
  have hμ' : μ ∈ integerComplement :=
    mem_integerComplement_iff.2 fun ⟨n, hn⟩ => hμ n hn.symm
  have hs : sin (μ * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hμ'
  have hJ := besselI_eq_exp_mul_besselJ_I_mul μ h
  have hJ' := besselI_eq_exp_mul_besselJ_I_mul (-μ) h
  set E := cexp (μ * π * I / 2)
  set e := cexp (-(μ * π * I / 2))
  have hE : e * E = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hE' : cexp (-(-μ * π * I / 2)) = E := by congr 1; ring
  have hE2 : E * E = cos (μ * π) + sin (μ * π) * I := by
    rw [← exp_add, ← exp_mul_I]; congr 1; ring
  have hE2' : e * e = cos (μ * π) - sin (μ * π) * I := by
    rw [← exp_add, cos_sub_sin_I]; congr 1; ring
  have hD : E * (cos (μ * π) - I * sin (μ * π)) = e := by
    linear_combination (-E) * hE2' + e * hE
  have hsinv : sin (μ * π) * (sin (μ * π))⁻¹ = 1 := mul_inv_cancel₀ hs
  rw [hE'] at hJ'
  rw [besselK_eq_div_sin hμ, hankelH1_def, besselY_eq_div_sin hμ', hJ, hJ', div_eq_mul_inv,
    div_eq_mul_inv _ (sin (μ * π))]
  linear_combination (π / 2 * besselJ μ (I * z) * (sin (μ * π))⁻¹) * hD +
    (-(π / 2) * E * besselJ μ (I * z) * cos (μ * π) * (sin (μ * π))⁻¹ +
      π / 2 * E * besselJ (-μ) (I * z) * (sin (μ * π))⁻¹) * I_sq +
    (π / 2 * besselJ μ (I * z) * I * E) * hsinv

/-- DLMF 10.27.8 with `H⁽²⁾`: `K_ν(z) = −½πi e^{−νπi/2} H⁽²⁾_ν(−iz)` for `z ≠ 0` with
`−π/2 < arg z`, so that `−iz` has principal argument `arg z − π/2`. -/
theorem besselK_eq_hankelH2 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : -(π / 2) < arg z) :
    besselK ν z = -(π * I / 2) * cexp (-(ν * π * I / 2)) * hankelH2 ν (-I * z) := by
  have hIz : -I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz
  have hg := (differentiable_hankelH2_left hIz).continuous
  refine congrFun (eq_of_forall_ne_intCast (f := fun ν => besselK ν z)
    (g := fun ν => -(π * I / 2) * cexp (-(ν * π * I / 2)) * hankelH2 ν (-I * z))
    (differentiable_besselK_left z).continuous (by fun_prop) (fun μ hμ => ?_)) ν
  have hμ' : μ ∈ integerComplement :=
    mem_integerComplement_iff.2 fun ⟨n, hn⟩ => hμ n hn.symm
  have hs : sin (μ * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hμ'
  have hJ := besselI_eq_exp_mul_besselJ_neg_I_mul μ h
  have hJ' := besselI_eq_exp_mul_besselJ_neg_I_mul (-μ) h
  set E := cexp (μ * π * I / 2)
  set e := cexp (-(μ * π * I / 2))
  have hE : e * E = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hE' : cexp (-μ * π * I / 2) = e := by congr 1; ring
  have hE2 : E * E = cos (μ * π) + sin (μ * π) * I := by
    rw [← exp_add, ← exp_mul_I]; congr 1; ring
  have hD : e * (cos (μ * π) + I * sin (μ * π)) = E := by
    linear_combination (-e) * hE2 + E * hE
  have hsinv : sin (μ * π) * (sin (μ * π))⁻¹ = 1 := mul_inv_cancel₀ hs
  rw [hE'] at hJ'
  rw [besselK_eq_div_sin hμ, hankelH2_def, besselY_eq_div_sin hμ', hJ, hJ', div_eq_mul_inv,
    div_eq_mul_inv _ (sin (μ * π))]
  linear_combination (π / 2 * besselJ μ (-I * z) * (sin (μ * π))⁻¹) * hD +
    (-(π / 2) * e * besselJ μ (-I * z) * cos (μ * π) * (sin (μ * π))⁻¹ +
      π / 2 * e * besselJ (-μ) (-I * z) * (sin (μ * π))⁻¹) * I_sq -
    (π / 2 * besselJ μ (-I * z) * I * e) * hsinv

/-- DLMF 10.27.11 with the upper signs: `Y_ν(iz) = e^{(ν+1)πi/2} I_ν(z) − (2/π) e^{−νπi/2} K_ν(z)`
for `z ≠ 0` with `arg z ≤ π/2`. -/
theorem besselY_I_mul (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : arg z ≤ π / 2) :
    besselY ν (I * z) = cexp ((ν + 1) * π * I / 2) * besselI ν z -
      2 / π * cexp (-(ν * π * I / 2)) * besselK ν z := by
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hπ : (2 / π : ℂ) * π = 2 := div_mul_cancel₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [besselK_eq_hankelH1 ν hz h, hankelH1_def, besselI_eq_exp_mul_besselJ_I_mul ν h,
    show (ν + 1) * π * I / 2 = π / 2 * I + ν * π * I / 2 by ring, exp_add,
    exp_pi_div_two_mul_I]
  linear_combination (I / 2 * cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) *
      (besselJ ν (I * z) + I * besselY ν (I * z))) * hπ +
    (besselY ν (I * z) * cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2)) * I_sq -
    besselY ν (I * z) * hE

/-- DLMF 10.27.11 with the lower signs:
`Y_ν(−iz) = e^{−(ν+1)πi/2} I_ν(z) − (2/π) e^{νπi/2} K_ν(z)` for `z ≠ 0` with `−π/2 < arg z`. -/
theorem besselY_neg_I_mul (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : -(π / 2) < arg z) :
    besselY ν (-I * z) = cexp (-((ν + 1) * π * I / 2)) * besselI ν z -
      2 / π * cexp (ν * π * I / 2) * besselK ν z := by
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hπ : (2 / π : ℂ) * π = 2 := div_mul_cancel₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  have h1 : cexp (-((ν + 1) * π * I / 2)) = -I * cexp (-(ν * π * I / 2)) := by
    rw [show -((ν + 1) * π * I / 2) = -(π / 2 * I) + -(ν * π * I / 2) by ring, exp_add, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
  rw [besselK_eq_hankelH2 ν hz h, hankelH2_def, besselI_eq_exp_mul_besselJ_neg_I_mul ν h, h1]
  linear_combination (-(I / 2) * cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) *
      (besselJ ν (-I * z) - I * besselY ν (-I * z))) * hπ +
    (besselY ν (-I * z) * cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2)) * I_sq -
    besselY ν (-I * z) * hE

/-- DLMF 10.27.8 solved for `H⁽¹⁾`: `H⁽¹⁾_ν(z) = (2/(πi)) e^{−νπi/2} K_ν(−iz)` for `z ≠ 0` with
`−π/2 < arg z`, so that `−iz` has principal argument `arg z − π/2`. -/
theorem hankelH1_eq_besselK (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : -(π / 2) < arg z) :
    hankelH1 ν z = 2 / (π * I) * cexp (-(ν * π * I / 2)) * besselK ν (-I * z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : I * (-I * z) = z := by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  rw [besselK_eq_hankelH1 ν (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz)
    (by rw [arg_neg_I_mul hz h]; linarith [arg_le_pi z]), hI, exp_neg]
  field_simp

/-- DLMF 10.27.8 solved for `H⁽²⁾`: `H⁽²⁾_ν(z) = −(2/(πi)) e^{νπi/2} K_ν(iz)` for `z ≠ 0` with
`arg z ≤ π/2`, so that `iz` has principal argument `arg z + π/2`. -/
theorem hankelH2_eq_besselK (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : arg z ≤ π / 2) :
    hankelH2 ν z = -(2 / (π * I)) * cexp (ν * π * I / 2) * besselK ν (I * z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : -I * (I * z) = z := by rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  rw [besselK_eq_hankelH2 ν (mul_ne_zero I_ne_zero hz)
    (by rw [arg_I_mul hz h]; linarith [neg_pi_lt_arg z]), hI, exp_neg]
  field_simp

/-- The values `K_ν(−iz)` and `K_ν(iz)` through `H⁽¹⁾_ν(z)` and `H⁽²⁾_ν(z)`, for `z ≠ 0` with
`−π/2 < arg z ≤ π/2`. -/
private theorem besselK_neg_I_mul_and_I_mul (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h₁ : -(π / 2) < arg z)
    (h₂ : arg z ≤ π / 2) :
    besselK ν (-I * z) = π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν z ∧
      besselK ν (I * z) = -(π * I / 2) * cexp (-(ν * π * I / 2)) * hankelH2 ν z := by
  have hI : I * (-I * z) = z := by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have hI' : -I * (I * z) = z := by rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  constructor
  · rw [besselK_eq_hankelH1 ν (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz)
      (by rw [arg_neg_I_mul hz h₁]; linarith [Real.pi_pos]), hI]
  · rw [besselK_eq_hankelH2 ν (mul_ne_zero I_ne_zero hz)
      (by rw [arg_I_mul hz h₂]; linarith [neg_pi_lt_arg z]), hI']

/-- DLMF 10.27.9: `πi J_ν(z) = e^{−νπi/2} K_ν(−iz) − e^{νπi/2} K_ν(iz)` for `z ≠ 0` with
`−π/2 < arg z ≤ π/2`. -/
theorem pi_mul_I_mul_besselJ_eq_besselK (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h₁ : -(π / 2) < arg z)
    (h₂ : arg z ≤ π / 2) :
    π * I * besselJ ν z = cexp (-(ν * π * I / 2)) * besselK ν (-I * z) -
      cexp (ν * π * I / 2) * besselK ν (I * z) := by
  obtain ⟨hK₁, hK₂⟩ := besselK_neg_I_mul_and_I_mul ν hz h₁ h₂
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  rw [hK₁, hK₂, ← mul_right_inj' (two_ne_zero' ℂ), ← mul_assoc, mul_comm (2 : ℂ),
    mul_assoc, ← hankelH1_add_hankelH2]
  linear_combination (-(π * I) * (hankelH1 ν z + hankelH2 ν z)) * hE

/-- DLMF 10.27.10: `−π Y_ν(z) = e^{−νπi/2} K_ν(−iz) + e^{νπi/2} K_ν(iz)` for `z ≠ 0` with
`−π/2 < arg z ≤ π/2`. -/
theorem neg_pi_mul_besselY_eq_besselK (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h₁ : -(π / 2) < arg z)
    (h₂ : arg z ≤ π / 2) :
    -π * besselY ν z = cexp (-(ν * π * I / 2)) * besselK ν (-I * z) +
      cexp (ν * π * I / 2) * besselK ν (I * z) := by
  obtain ⟨hK₁, hK₂⟩ := besselK_neg_I_mul_and_I_mul ν hz h₁ h₂
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hY := hankelH1_sub_hankelH2 ν z
  rw [hK₁, hK₂]
  linear_combination (-(π * I / 2) * (hankelH1 ν z - hankelH2 ν z)) * hE +
    (-(π * I / 2)) * hY - (π * besselY ν z) * I_sq

end Complex
