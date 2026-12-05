/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The complex error function as an incomplete Gamma function

The complex error function `TauCeti.Complex.erf` is Tricomi's entire incomplete Gamma function
at the parameter `1/2`: `erf z = z γ*(½, z²)` for every complex `z` (DLMF 7.11.1 in entire form).
This gives its power series and hypergeometric forms on the whole plane, and, in the right
half-plane where `(z²)^{1/2} = z`, the lower incomplete Gamma form `erf z = γ(½, z²)/√π`.

## Main statements

* `TauCeti.Real.ofReal_erf_eq_mul_tricomiIncompleteGamma`: its real-line form
  `erf x = x γ*(½, x²)` for every real `x`, with no sign condition on `x`.
* `TauCeti.Complex.erf_eq_mul_tricomiIncompleteGamma`: `erf z = z γ*(½, z²)` (DLMF 7.11.1).
* `TauCeti.Complex.erf_eq_lowerIncompleteGamma`: `erf z = γ(½, z²)/√π` for `Re z > 0`
  (DLMF 7.11.1, 8.4.1).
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

The Dawson identity `TauCeti.Complex.erf_I_mul` is in
`TauCeti.Analysis.SpecialFunctions.Erf.Complex`. The incomplete Gamma special values at one half
are in `TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Erfc`.

The proofs are adapted from `DLMF/ErrorFunctions/Series.lean` (`hasSum_erf_complex`,
`hasSum_erf_scaled`, `hasSum_faddeevaW`), `DLMF/ErrorFunctions/Relations.lean` and
`DLMF/IncompleteGamma/SpecialValues.lean` (`lowerIncompleteGamma_half_square`) of the
project [lean-DLMF](https://github.com/bjbraams/lean-DLMF).

## References

* *NIST Digital Library of Mathematical Functions*, [§7.6](https://dlmf.nist.gov/7.6),
  [§7.11](https://dlmf.nist.gov/7.11) and [§8.4](https://dlmf.nist.gov/8.4).
-/

public section

noncomputable section

open Complex
open scoped Nat Real

namespace TauCeti.Real

/-- On the entire real line, `erf x = x γ*(1 / 2, x²)` in `ℂ` (DLMF 7.11.1, real-line form),
where `γ*` is `Complex.tricomiIncompleteGamma`. Unlike
`TauCeti.Real.erf_eq_regularizedGamma_half_sq`, no sign condition on `x` is required because
`x ↦ x γ*(1 / 2, x²)` is odd. -/
theorem ofReal_erf_eq_mul_tricomiIncompleteGamma (x : ℝ) :
    (erf x : ℂ) = x * Complex.tricomiIncompleteGamma (1 / 2) ((x : ℂ) ^ 2) := by
  let f : ℝ → ℂ := fun y => (erf y : ℂ) - y * Complex.tricomiIncompleteGamma (1 / 2) ((y : ℂ) ^ 2)
  have hf_deriv : ∀ y : ℝ, HasDerivAt f 0 y := fun y => by
    have herf : HasDerivAt (fun t : ℝ => (erf t : ℂ)) ((2 / √π * rexp (-y ^ 2) : ℝ) : ℂ) y :=
      (hasDerivAt_erf y).ofReal_comp
    have hsq : HasDerivAt (fun t : ℝ => ((t : ℂ) ^ 2)) (2 * (y : ℂ)) y := by
      simpa using ((hasDerivAt_pow 2 (y : ℂ)).comp_ofReal)
    have htric : HasDerivAt (fun t : ℝ => Complex.tricomiIncompleteGamma (1 / 2) ((t : ℂ) ^ 2))
        ((-(1 / 2 : ℂ) * Complex.tricomiIncompleteGamma (1 / 2 + 1) ((y : ℂ) ^ 2)) *
          (2 * (y : ℂ))) y :=
      (Complex.hasDerivAt_tricomiIncompleteGamma (1 / 2) ((y : ℂ) ^ 2)).comp y hsq
    have hmul : HasDerivAt (fun t : ℝ => (t : ℂ) *
        Complex.tricomiIncompleteGamma (1 / 2) ((t : ℂ) ^ 2))
        ((1 : ℂ) * Complex.tricomiIncompleteGamma (1 / 2) ((y : ℂ) ^ 2) +
          (y : ℂ) * ((-(1 / 2 : ℂ) * Complex.tricomiIncompleteGamma (1 / 2 + 1) ((y : ℂ) ^ 2)) *
            (2 * (y : ℂ)))) y :=
      Complex.ofRealCLM.hasDerivAt.mul htric
    have hrec := Complex.tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one
      (1 / 2) ((y : ℂ) ^ 2)
    have hΓ : Complex.Gamma (1 / 2 + 1) = ((√π / 2 : ℝ) : ℂ) := by
      rw [Complex.Gamma_add_one _ (by norm_num), Complex.Gamma_one_half_eq_sqrt]
      push_cast
      ring
    have hπ : (√π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    convert herf.sub hmul using 1
    rw [hrec, hΓ]
    push_cast
    field_simp
    ring
  have hconst : f x = f 0 :=
    is_const_of_deriv_eq_zero (fun y => (hf_deriv y).differentiableAt)
      (fun y => (hf_deriv y).deriv) x 0
  have hf0 : f 0 = 0 := by simp [f]
  exact sub_eq_zero.mp (hconst.trans hf0)

end TauCeti.Real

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
  have hparam : (1 / 2 : ℂ) + n = (2 * n + 1) / 2 := by ring
  rw [Complex.Gamma_one_half_eq_sqrt, hparam, neg_pow (z ^ 2), ← pow_mul, pow_succ]
  field_simp

/-- **The series of `e^{z²} erf z` with Gamma denominators** (DLMF 7.6.2):
`e^{z²} erf z = ∑ₙ z^{2n+1}/Γ(n + 3/2)` for every complex `z`. -/
theorem hasSum_pow_two_mul_add_one_div_Gamma_add_three_halves (z : ℂ) :
    HasSum (fun n : ℕ => z ^ (2 * n + 1) / Gamma (n + 3 / 2)) (cexp (z ^ 2) * erf z) := by
  have h := (hasSum_tricomiIncompleteGamma (1 / 2) (z ^ 2)).mul_left (cexp (z ^ 2) * z)
  rw [mul_assoc, ← erf_eq_mul_tricomiIncompleteGamma] at h
  refine h.congr_fun fun n => ?_
  have hexp : cexp (z ^ 2) * cexp (-z ^ 2) = 1 := by simp [Complex.exp_neg]
  have hparam : (1 / 2 : ℂ) + n + 1 = n + 3 / 2 := by ring
  rw [hparam, ← pow_mul, pow_succ']
  linear_combination -(z * (z ^ 2) ^ n / Gamma (n + 3 / 2)) * hexp

/-- **The double-factorial series of `e^{z²} erf z`** (DLMF 7.6.2):
`e^{z²} erf z = (2/√π) ∑ₙ 2ⁿ z^{2n+1}/(2n + 1)‼` for every complex `z`. -/
theorem hasSum_exp_sq_mul_erf (z : ℂ) :
    HasSum (fun n : ℕ => 2 / (Real.sqrt π : ℂ) * (2 ^ n * z ^ (2 * n + 1) / (2 * n + 1)‼))
      (cexp (z ^ 2) * erf z) := by
  refine (hasSum_pow_two_mul_add_one_div_Gamma_add_three_halves z).congr_fun fun n => ?_
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hdf : ((2 * n + 1)‼ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have hparam : (n : ℂ) + 3 / 2 = n + 1 + 1 / 2 := by ring
  rw [hparam, Complex.Gamma_natCast_add_one_add_half]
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
    have hparam : ((2 * k : ℕ) : ℂ) / 2 + 1 = k + 1 := by push_cast; ring
    rw [hparam, Gamma_nat_eq_factorial, pow_mul]
  have hodd : HasSum (fun k : ℕ => z ^ (2 * k + 1) / Gamma ((2 * k + 1 : ℕ) / 2 + 1))
      (cexp (z ^ 2) * erf z) := by
    refine (hasSum_pow_two_mul_add_one_div_Gamma_add_three_halves z).congr_fun fun k => ?_
    have hparam : ((2 * k + 1 : ℕ) : ℂ) / 2 + 1 = k + 3 / 2 := by push_cast; ring
    rw [hparam]
  rw [erfc_def, erf_neg, sub_neg_eq_add, mul_add, mul_one]
  exact heven.even_add_odd hodd

/-- **The Kummer form of the error function** (DLMF 7.11.4):
`erf z = z e^{-z²} 𝐌(1, 3/2, z²)` with Mathlib's regularized Kummer function `𝐌`, that is,
`erf z = (2z/√π) e^{-z²} M(1, 3/2, z²)` for every complex `z`. -/
theorem erf_eq_mul_exp_mul_regularizedHGFun (z : ℂ) :
    erf z = z * cexp (-z ^ 2) * regularizedHGFun {1} {3 / 2} (z ^ 2) := by
  rw [erf_eq_mul_tricomiIncompleteGamma, tricomiIncompleteGamma_def]
  norm_num [mul_assoc]

/-- **The Kummer form of the error function** (DLMF 7.11.4): `erf z = z 𝐌(½, 3/2, -z²)` with
Mathlib's regularized Kummer function `𝐌`, that is, `erf z = (2z/√π) M(½, 3/2, -z²)` for every
complex `z`. -/
theorem erf_eq_mul_regularizedHGFun (z : ℂ) :
    erf z = z * regularizedHGFun {1 / 2} {3 / 2} (-z ^ 2) := by
  rw [erf_eq_mul_tricomiIncompleteGamma, tricomiIncompleteGamma_eq_regularizedHGFun]
  norm_num

end TauCeti.Complex

namespace TauCeti

/-- **The power series of the Faddeeva function** (DLMF 7.6.3):
`w(z) = ∑ₙ (iz)ⁿ/Γ(n/2 + 1)` for every complex `z`. -/
theorem hasSum_faddeeva (z : ℂ) :
    HasSum (fun n : ℕ => (I * z) ^ n / Gamma (n / 2 + 1)) (faddeeva z) := by
  simpa only [faddeeva_def, mul_pow, I_sq, neg_one_mul, neg_mul, one_mul] using
    Complex.hasSum_pow_div_Gamma_div_two_add_one (I * z)

end TauCeti

namespace TauCeti.Complex

/-- **The error function as the lower incomplete Gamma function** (DLMF 7.11.1, 8.4.1): in the
right half-plane, where `(z²)^{1/2} = z`, `erf z = γ(½, z²)/√π`. -/
theorem erf_eq_lowerIncompleteGamma {z : ℂ} (hz : 0 < z.re) :
    erf z = lowerIncompleteGamma (1 / 2) (z ^ 2) / (Real.sqrt π : ℂ) := by
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hhalf := sq_cpow_two_inv hz
  simp only [← one_div] at hhalf
  rw [lowerIncompleteGamma_def, regularizedGamma_def]
  rw [hhalf]
  rw [← erf_eq_mul_tricomiIncompleteGamma, Complex.Gamma_one_half_eq_sqrt]
  field_simp

end TauCeti.Complex
