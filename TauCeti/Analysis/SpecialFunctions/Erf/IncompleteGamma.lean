/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Dawson
public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Erf.Series
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Recurrences

/-!
# The complex error function as an incomplete Gamma function

The complex error function `TauCeti.Complex.erf` is Tricomi's entire incomplete Gamma function
at the parameter `1/2`: `erf z = z γ*(½, z²)` for every complex `z` (DLMF 7.11.1 in entire form).
This gives its power series and hypergeometric forms on the whole plane, and, in the right
half-plane where `(z²)^{1/2} = z`, the lower incomplete Gamma form `erf z = γ(½, z²)/√π`.

## Main statements

* `TauCeti.Complex.erf_eq_mul_tricomiIncompleteGamma`: `erf z = z γ*(½, z²)` (DLMF 7.11.1).
* `TauCeti.Complex.erf_eq_lowerIncompleteGamma`: `erf z = γ(½, z²)/√π` for `Re z > 0`
  (DLMF 7.11.1, 8.4.1), with `Complex.regularizedGamma_one_half_sq`: `P(½, z²) = erf z`.
* `TauCeti.Complex.hasSum_erf`: the Maclaurin series (DLMF 7.6.1).
* `TauCeti.Complex.hasSum_pow_two_mul_add_one_div_Gamma_add_three_halves`,
  `TauCeti.Complex.hasSum_exp_sq_mul_erf`: the series of `e^{z²} erf z` with positive
  coefficients (DLMF 7.6.2).
* `TauCeti.Complex.hasSum_pow_div_Gamma_div_two_add_one`, `TauCeti.hasSum_faddeeva`: the
  half-Gamma series `∑ zᵐ/Γ(m/2 + 1) = e^{z²} erfc(-z)` and the series of the Faddeeva function
  `w(z) = ∑ (iz)ⁿ/Γ(n/2 + 1)` (DLMF 7.6.3).
* `TauCeti.Complex.erf_eq_mul_regularizedHGFun`,
  `TauCeti.Complex.erf_eq_mul_exp_mul_regularizedHGFun`: the Kummer forms
  `erf z = z 𝐌(½, 3/2, -z²) = z e^{-z²} 𝐌(1, 3/2, z²)` (DLMF 7.11.4, with `M = Γ(b) 𝐌`).
* `TauCeti.Complex.erf_I_mul`: `erf(iz) = (2i/√π) e^{z²} F(z)` with Dawson's integral `F`.
* `Complex.tricomiIncompleteGamma_one_half_neg_sq`: `γ*(½, -z²) = 2 e^{z²} F(z)/(z√π)` for
  `z ≠ 0` (DLMF 8.4.3).
* `Complex.regularizedGammaQ_natCast_add_one_half_sq`:
  `Q(n + ½, z²) = erfc z + e^{-z²}/√π ∑_{k<n} z^{2k+1}/(½)_{k+1}` for `Re z > 0` (DLMF 8.4.14).

The proofs are adapted from `DLMF/ErrorFunctions/Series.lean` (`hasSum_erf_complex`,
`hasSum_erf_scaled`, `hasSum_faddeevaW`), `DLMF/ErrorFunctions/Relations.lean` and
`DLMF/IncompleteGamma/SpecialValues.lean` (`lowerIncompleteGamma_half_square`,
`tricomiIncompleteGamma_half_negative_square`, `regularizedIncompleteGammaQ_half_nat`) of the
project [lean-DLMF](https://github.com/bjbraams/lean-DLMF).

## References

* *NIST Digital Library of Mathematical Functions*, [§7.6](https://dlmf.nist.gov/7.6),
  [§7.11](https://dlmf.nist.gov/7.11) and [§8.4](https://dlmf.nist.gov/8.4).
-/

public section

noncomputable section

open Complex Finset
open scoped Nat Real

namespace TauCeti.Complex

/-- **The error function as Tricomi's incomplete Gamma function** (the entire form of
DLMF 7.11.1): `erf z = z γ*(½, z²)` for every complex `z`. -/
theorem erf_eq_mul_tricomiIncompleteGamma (z : ℂ) :
    erf z = z * tricomiIncompleteGamma (1 / 2) (z ^ 2) := by
  refine congrFun (differentiable_erf.eq_of_ofReal_eq (g := fun z =>
    z * tricomiIncompleteGamma (1 / 2) (z ^ 2)) ?_ fun x => ?_) z
  · exact differentiable_id.mul ((differentiable_tricomiIncompleteGamma _).comp
      (differentiable_id.pow 2))
  · rw [erf_ofReal, TauCeti.Real.ofReal_erf_eq_mul_tricomiIncompleteGamma]

/-- **The Maclaurin series of the error function** (DLMF 7.6.1):
`erf z = (2/√π) ∑ₙ (-1)ⁿ z^{2n+1}/(n! (2n + 1))` for every complex `z`. -/
theorem hasSum_erf (z : ℂ) :
    HasSum (fun n : ℕ => 2 / (Real.sqrt π : ℂ) * (-1) ^ n * z ^ (2 * n + 1) /
      ((n ! : ℂ) * (2 * n + 1))) (erf z) := by
  have ha (n : ℕ) : (1 / 2 : ℂ) ≠ -n := ne_neg_natCast_of_re_pos (by norm_num) n
  have h := (hasSum_tricomiIncompleteGamma_of_ne_neg_natCast ha (z ^ 2)).mul_left z
  rw [← erf_eq_mul_tricomiIncompleteGamma] at h
  refine h.congr_fun fun n => ?_
  have hn : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [Complex.Gamma_one_half_eq_sqrt, show (1 / 2 : ℂ) + n = (2 * n + 1) / 2 by ring,
    neg_pow (z ^ 2), ← pow_mul, pow_succ]
  field_simp

/-- **The series of `e^{z²} erf z` with Gamma denominators** (DLMF 7.6.2):
`e^{z²} erf z = ∑ₙ z^{2n+1}/Γ(n + 3/2)` for every complex `z`. -/
theorem hasSum_pow_two_mul_add_one_div_Gamma_add_three_halves (z : ℂ) :
    HasSum (fun n : ℕ => z ^ (2 * n + 1) / Gamma (n + 3 / 2)) (cexp (z ^ 2) * erf z) := by
  have h := (hasSum_tricomiIncompleteGamma (1 / 2) (z ^ 2)).mul_left (cexp (z ^ 2) * z)
  rw [mul_assoc, ← erf_eq_mul_tricomiIncompleteGamma] at h
  refine h.congr_fun fun n => ?_
  have hexp : cexp (z ^ 2) * cexp (-z ^ 2) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [show (1 / 2 : ℂ) + n + 1 = n + 3 / 2 by ring, ← pow_mul, pow_succ']
  linear_combination -(z * (z ^ 2) ^ n / Gamma (n + 3 / 2)) * hexp

/-- **The double-factorial series of `e^{z²} erf z`** (DLMF 7.6.2):
`e^{z²} erf z = (2/√π) ∑ₙ 2ⁿ z^{2n+1}/(2n + 1)‼` for every complex `z`. -/
theorem hasSum_exp_sq_mul_erf (z : ℂ) :
    HasSum (fun n : ℕ => 2 / (Real.sqrt π : ℂ) * (2 ^ n * z ^ (2 * n + 1) / (2 * n + 1)‼))
      (cexp (z ^ 2) * erf z) := by
  refine (hasSum_pow_two_mul_add_one_div_Gamma_add_three_halves z).congr_fun fun n => ?_
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hdf : ((2 * n + 1)‼ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  rw [show (n : ℂ) + 3 / 2 = n + 1 + 1 / 2 by ring, Complex.Gamma_natCast_add_one_add_half]
  field_simp
  ring

/-- **The half-Gamma series** (DLMF 7.6.3 with `z` for `iz`):
`∑ₘ zᵐ/Γ(m/2 + 1) = e^{z²} erfc(-z)` for every complex `z`; its even part is the series of
`e^{z²}` and its odd part that of `e^{z²} erf z`. -/
theorem hasSum_pow_div_Gamma_div_two_add_one (z : ℂ) :
    HasSum (fun m : ℕ => z ^ m / Gamma (m / 2 + 1)) (cexp (z ^ 2) * erfc (-z)) := by
  have heven : HasSum (fun k : ℕ => z ^ (2 * k) / Gamma ((2 * k : ℕ) / 2 + 1)) (cexp (z ^ 2)) := by
    have hexp : HasSum (fun k : ℕ => (z ^ 2) ^ k / k !) (cexp (z ^ 2)) :=
      Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (z ^ 2)
    refine hexp.congr_fun fun k => ?_
    rw [show ((2 * k : ℕ) : ℂ) / 2 + 1 = k + 1 by push_cast; ring, Gamma_nat_eq_factorial,
      pow_mul]
  have hodd : HasSum (fun k : ℕ => z ^ (2 * k + 1) / Gamma ((2 * k + 1 : ℕ) / 2 + 1))
      (cexp (z ^ 2) * erf z) := by
    refine (hasSum_pow_two_mul_add_one_div_Gamma_add_three_halves z).congr_fun fun k => ?_
    rw [show ((2 * k + 1 : ℕ) : ℂ) / 2 + 1 = k + 3 / 2 by push_cast; ring]
  rw [erfc_def, erf_neg, sub_neg_eq_add, mul_add, mul_one]
  exact heven.even_add_odd hodd

/-- **The error function on the imaginary axis through Dawson's integral**:
`erf(iz) = (2i/√π) e^{z²} F(z)` for every complex `z`, with `F = TauCeti.dawson`. -/
theorem erf_I_mul (z : ℂ) :
    erf (I * z) = 2 * I / (Real.sqrt π : ℂ) * cexp (z ^ 2) * dawson z := by
  have hint (s : ℝ) : I * z * cexp (-((s : ℂ) * (I * z)) ^ 2) =
      I * (z * cexp (((s : ℂ) * z) ^ 2)) := by
    rw [show -((s : ℂ) * (I * z)) ^ 2 = ((s : ℂ) * z) ^ 2 by
      linear_combination (-(s : ℂ) ^ 2 * z ^ 2) * I_sq]
    ring
  have hexp : cexp (z ^ 2) * cexp (-z ^ 2) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [erf_def, intervalIntegral.integral_congr fun s _ => hint s,
    intervalIntegral.integral_const_mul, dawson_def]
  linear_combination 2 * I / (Real.sqrt π : ℂ) *
    (∫ s in (0 : ℝ)..1, z * cexp (((s : ℂ) * z) ^ 2)) * hexp.symm

/-- **The Kummer form of the error function** (DLMF 7.11.4):
`erf z = z e^{-z²} 𝐌(1, 3/2, z²)` with Mathlib's regularized Kummer function `𝐌`, that is,
`erf z = (2z/√π) e^{-z²} M(1, 3/2, z²)` for every complex `z`. -/
theorem erf_eq_mul_exp_mul_regularizedHGFun (z : ℂ) :
    erf z = z * cexp (-z ^ 2) * regularizedHGFun {1} {3 / 2} (z ^ 2) := by
  rw [erf_eq_mul_tricomiIncompleteGamma, tricomiIncompleteGamma_def,
    show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, mul_assoc]

/-- **The Kummer form of the error function** (DLMF 7.11.4): `erf z = z 𝐌(½, 3/2, -z²)` with
Mathlib's regularized Kummer function `𝐌`, that is, `erf z = (2z/√π) M(½, 3/2, -z²)` for every
complex `z`. -/
theorem erf_eq_mul_regularizedHGFun (z : ℂ) :
    erf z = z * regularizedHGFun {1 / 2} {3 / 2} (-z ^ 2) := by
  rw [erf_eq_mul_tricomiIncompleteGamma, tricomiIncompleteGamma_eq_regularizedHGFun,
    show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num]

end TauCeti.Complex

namespace TauCeti

/-- **The power series of the Faddeeva function** (DLMF 7.6.3):
`w(z) = ∑ₙ (iz)ⁿ/Γ(n/2 + 1)` for every complex `z`. -/
theorem hasSum_faddeeva (z : ℂ) :
    HasSum (fun n : ℕ => (I * z) ^ n / Gamma (n / 2 + 1)) (faddeeva z) := by
  rw [faddeeva_def, show -z ^ 2 = (I * z) ^ 2 by rw [mul_pow, I_sq]; ring,
    show -I * z = -(I * z) by ring]
  exact Complex.hasSum_pow_div_Gamma_div_two_add_one (I * z)

end TauCeti

namespace Complex

/-- On the right half-plane, `P(½, z²) = erf z`, since `(z²)^{1/2} = z` there. -/
theorem regularizedGamma_one_half_sq {z : ℂ} (hz : 0 < z.re) :
    regularizedGamma (1 / 2) (z ^ 2) = TauCeti.Complex.erf z := by
  rw [regularizedGamma_def, one_div, sq_cpow_two_inv hz, ← one_div,
    TauCeti.Complex.erf_eq_mul_tricomiIncompleteGamma]

/-- **DLMF 8.4.3**: `γ*(½, -z²) = 2 e^{z²} F(z)/(z√π)` for `z ≠ 0`, with Dawson's integral
`F = TauCeti.dawson`. -/
theorem tricomiIncompleteGamma_one_half_neg_sq {z : ℂ} (hz : z ≠ 0) :
    tricomiIncompleteGamma (1 / 2) (-z ^ 2) =
      2 * cexp (z ^ 2) / (z * Real.sqrt π) * TauCeti.dawson z := by
  have h := TauCeti.Complex.erf_I_mul z
  rw [TauCeti.Complex.erf_eq_mul_tricomiIncompleteGamma, mul_pow, I_sq, neg_one_mul] at h
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  apply mul_left_cancel₀ (mul_ne_zero I_ne_zero hz)
  rw [h]
  field_simp

/-- **DLMF 8.4.14**: for `n : ℕ` and `Re z > 0`,
`Q(n + ½, z²) = erfc z + e^{-z²}/√π ∑_{k<n} z^{2k+1}/(½)_{k+1}`, with the rising factorial
`(½)_{k+1} = (ascPochhammer ℂ (k + 1)).eval ½`. -/
theorem regularizedGammaQ_natCast_add_one_half_sq (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    regularizedGammaQ (n + 1 / 2) (z ^ 2) = TauCeti.Complex.erfc z +
      cexp (-z ^ 2) / Real.sqrt π *
        ∑ k ∈ range n, z ^ (2 * k + 1) / (ascPochhammer ℂ (k + 1)).eval (1 / 2) := by
  have hz0 : z ^ 2 ≠ 0 := pow_ne_zero 2 fun h => by simp [h] at hz
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [add_comm (n : ℂ), regularizedGammaQ_add_natCast _ hz0, regularizedGammaQ_def,
    regularizedGamma_one_half_sq hz, one_div, sq_cpow_two_inv hz, ← one_div,
    TauCeti.Complex.erfc_def, mul_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  -- `Γ(½ + k + 1) = (½)_{k+1} Γ(½) = (½)_{k+1} √π`
  have hG := Gamma_add_natCast_eq_ascPochhammer_eval_mul
    (fun m => ne_neg_natCast_of_re_pos (by norm_num : 0 < (1 / 2 : ℂ).re) m) (k + 1)
  rw [Gamma_one_half_eq_sqrt] at hG
  have hp : (ascPochhammer ℂ (k + 1)).eval (1 / 2) ≠ 0 :=
    left_ne_zero_of_mul (hG ▸ Gamma_ne_zero_of_re_pos
      (by simpa using (by positivity : (0 : ℝ) < 2⁻¹ + (k + 1))))
  rw [show (1 / 2 : ℂ) + k + 1 = 1 / 2 + ((k + 1 : ℕ) : ℂ) by push_cast; ring, hG, ← pow_mul,
    pow_succ]
  field_simp
  ring

end Complex

namespace TauCeti.Complex

/-- **The error function as the lower incomplete Gamma function** (DLMF 7.11.1, 8.4.1): in the
right half-plane, where `(z²)^{1/2} = z`, `erf z = γ(½, z²)/√π`. -/
theorem erf_eq_lowerIncompleteGamma {z : ℂ} (hz : 0 < z.re) :
    erf z = lowerIncompleteGamma (1 / 2) (z ^ 2) / (Real.sqrt π : ℂ) := by
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [lowerIncompleteGamma_def, Complex.regularizedGamma_one_half_sq hz,
    Complex.Gamma_one_half_eq_sqrt]
  field_simp

end TauCeti.Complex
