/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Generalized.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Generalized Airy functions: Bessel forms

Let `p = 1/(n + 2)` and `ζ = 2p z^{(n+2)/2}` (principal power). For `−2pπ < ph z ≤ 2pπ` the
half-argument powers are `(ζ/2)^{±p} = p^{±p} z^{±1/2}`, and `(ζ/2)² = p² z^{n+2}` always, so that
the series of `I_{±p}(ζ)` and `J_{±p}(ζ)` are the two regularized `₀F₁` series that define the
generalized Airy functions `A_n` and `B_n`, at `z` and (for odd `n`) at `−z`.

## Main results

* `TauCeti.generalizedAiryA_eq_besselI`, `TauCeti.generalizedAiryB_eq_besselI`:
  `A_n(z) = p z^{1/2} (I_{−p}(ζ) − I_p(ζ))` and `B_n(z) = (pz)^{1/2} (I_{−p}(ζ) + I_p(ζ))` for
  `z ≠ 0` with `−2pπ < ph z ≤ 2pπ` (DLMF 9.13.4), and their cases
  `TauCeti.generalizedAiryA_ofReal_eq_besselI`, `TauCeti.generalizedAiryB_ofReal_eq_besselI` on
  the positive real axis, with the real modified Bessel function.
* `TauCeti.generalizedAiryA_neg_eq_besselJ`, `TauCeti.generalizedAiryB_neg_eq_besselJ`: for odd
  `n`, `A_n(−z) = p z^{1/2} (J_{−p}(ζ) + J_p(ζ))` and `B_n(−z) = (pz)^{1/2} (J_{−p}(ζ) − J_p(ζ))`
  in the same sector (DLMF 9.13.6–9.13.7).
At `z = 0` the Bessel expressions vanish (Lean uses `0 ^ w = 0` for `w ≠ 0`), whereas `A_n(0)`
and `B_n(0)` do not; hence the Bessel forms require `z ≠ 0`. The sector is sharp on the left: at
`ph z = −2pπ` the power `z^{(n+2)/2}` has phase `π` instead of `−π`.

## References

* C. A. Swanson and V. B. Headley, *An extension of Airy's equation*, SIAM J. Appl. Math. 15
  (1967), 1400–1412.
* NIST Digital Library of Mathematical Functions, §9.13(i), <https://dlmf.nist.gov/9.13>.
* B. Braams, `lean-DLMF`, file `DLMF/Airy/Generalized/Properties.lean`,
  <https://github.com/bjbraams/lean-DLMF>: `generalizedAiryA_bessel`, `generalizedAiryB_bessel`,
  `generalizedAiryA_negative`, `generalizedAiryB_negative`, `generalizedAiryA_neg_of_even` and
  `generalizedAiryB_neg_of_even` there are the Bessel forms on the positive real axis and the
  reflections; the statements in a sector are written here.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- The coefficients of the two series in the Bessel form of `A_n`. -/
private theorem generalizedAiryA_coefficients {p r : ℝ} (hp : 0 ≤ p) (hr : r * p = 1 / 2)
    {z : ℂ} (hz : z ≠ 0) (harg : arg z * r ∈ Set.Ioc (-π) π) {F G ε : ℂ} :
    (p : ℂ) ^ (1 - (p : ℂ)) * F + ε * ((p : ℂ) ^ (1 + (p : ℂ)) * z * G) =
      p * z ^ (1 / 2 : ℂ) * (((p : ℂ) * z ^ (r : ℂ)) ^ (-(p : ℂ)) * F +
        ε * (((p : ℂ) * z ^ (r : ℂ)) ^ (p : ℂ) * G)) := by
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rintro rfl; norm_num at hr)
  have hr' : (r : ℂ) * (p : ℂ) = 1 / 2 := by
    rw [← ofReal_mul, hr]
    norm_num
  have hs : z ^ (1 / 2 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz
  have hzz : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by
    simpa only [one_div, sq] using cpow_ofNat_inv_pow z 2
  rw [ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc hp harg (-(p : ℂ)),
    ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc hp harg (p : ℂ), sub_eq_add_neg,
    cpow_add _ _ hp0, cpow_add _ _ hp0, cpow_one, mul_neg, hr', cpow_neg z (1 / 2)]
  generalize z ^ (1 / 2 : ℂ) = s at hs hzz
  linear_combination -((p : ℂ) * (p : ℂ) ^ (-(p : ℂ)) * F) * mul_inv_cancel₀ hs -
    ε * (p : ℂ) * (p : ℂ) ^ (p : ℂ) * G * hzz

/-- The coefficients of the two series in the Bessel form of `B_n`. -/
private theorem generalizedAiryB_coefficients {p r : ℝ} (hp : 0 ≤ p) (hr : r * p = 1 / 2)
    {z : ℂ} (hz : z ≠ 0) (harg : arg z * r ∈ Set.Ioc (-π) π) {F G ε : ℂ} :
    (p : ℂ) ^ (1 / 2 : ℂ) * ((p : ℂ) ^ (-(p : ℂ)) * F + ε * ((p : ℂ) ^ (p : ℂ) * z * G)) =
      ((p : ℂ) * z) ^ (1 / 2 : ℂ) * (((p : ℂ) * z ^ (r : ℂ)) ^ (-(p : ℂ)) * F +
        ε * (((p : ℂ) * z ^ (r : ℂ)) ^ (p : ℂ) * G)) := by
  have hr' : (r : ℂ) * (p : ℂ) = 1 / 2 := by
    rw [← ofReal_mul, hr]
    norm_num
  have hs : z ^ (1 / 2 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz
  have hzz : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by
    simpa only [one_div, sq] using cpow_ofNat_inv_pow z 2
  rw [ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc hp harg (-(p : ℂ)),
    ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc hp harg (p : ℂ), ofReal_mul_cpow hp z,
    mul_neg, hr', cpow_neg z (1 / 2)]
  generalize z ^ (1 / 2 : ℂ) = s at hs hzz
  linear_combination -((p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (-(p : ℂ)) * F) * mul_inv_cancel₀ hs -
    ε * (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (p : ℂ) * G * hzz

/-- Half of `ζ = 2p z^{(n+2)/2}` in the form used by the coefficient lemmas. -/
private theorem generalizedAiryZeta_half (n : ℕ) (z : ℂ) :
    2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2) / 2 =
      (generalizedAiryOrder n : ℂ) * z ^ ((((n : ℝ) + 2) / 2 : ℝ) : ℂ) := by
  push_cast
  ring

/-- `(ζ/2)² = p² z^{n+2}` for `ζ = 2p z^{(n+2)/2}` and every `z`. -/
private theorem generalizedAiryZeta_half_sq (n : ℕ) (z : ℂ) :
    ((generalizedAiryOrder n : ℂ) * z ^ ((((n : ℝ) + 2) / 2 : ℝ) : ℂ)) ^ 2 =
      (generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2) := by
  rw [mul_pow, ← cpow_nat_mul]
  congr 1
  rw [← cpow_natCast]
  congr 1
  push_cast
  ring

/-- The sector `−2pπ < ph z ≤ 2pπ` in the form used by the coefficient lemmas. -/
private theorem arg_mul_mem_Ioc_of_generalizedAirySector {n : ℕ} {z : ℂ}
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    arg z * (((n : ℝ) + 2) / 2) ∈ Set.Ioc (-π) π := by
  have hp := generalizedAiryOrder_mul n
  constructor
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- `p · (n + 2)/2 = 1/2`. -/
private theorem generalizedAiryOrder_half_mul (n : ℕ) :
    ((n : ℝ) + 2) / 2 * generalizedAiryOrder n = 1 / 2 := by
  linear_combination generalizedAiryOrder_mul n / 2

/-- `I_ν(ζ) = (ζ/2)^ν 𝐅(ν + 1; p² z^{n+2})` for `ζ = 2p z^{(n+2)/2}`. -/
private theorem besselI_generalizedAiryZeta (n : ℕ) (ν z : ℂ) :
    besselI ν (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) =
      ((generalizedAiryOrder n : ℂ) * z ^ ((((n : ℝ) + 2) / 2 : ℝ) : ℂ)) ^ ν *
        regularizedHGFun 0 {ν + 1} ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) := by
  rw [besselI_def, generalizedAiryZeta_half, generalizedAiryZeta_half_sq]

/-- `J_ν(ζ) = (ζ/2)^ν 𝐅(ν + 1; −p² z^{n+2})` for `ζ = 2p z^{(n+2)/2}`. -/
private theorem besselJ_generalizedAiryZeta (n : ℕ) (ν z : ℂ) :
    besselJ ν (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) =
      ((generalizedAiryOrder n : ℂ) * z ^ ((((n : ℝ) + 2) / 2 : ℝ) : ℂ)) ^ ν *
        regularizedHGFun 0 {ν + 1} (-((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2))) := by
  simp only [besselJ_def]
  rw [generalizedAiryZeta_half, generalizedAiryZeta_half_sq]

/-- **DLMF 9.13.4**: `A_n(z) = p z^{1/2} (I_{−p}(ζ) − I_p(ζ))` with `ζ = 2p z^{(n+2)/2}`, for
`z ≠ 0` with `−2pπ < ph z ≤ 2pπ`. -/
theorem generalizedAiryA_eq_besselI {n : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    generalizedAiryA n z = generalizedAiryOrder n * z ^ (1 / 2 : ℂ) *
      (besselI (-(generalizedAiryOrder n : ℂ))
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) -
        besselI (generalizedAiryOrder n)
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2))) := by
  rw [besselI_generalizedAiryZeta, besselI_generalizedAiryZeta, generalizedAiryA_def,
    neg_add_eq_sub, add_comm (generalizedAiryOrder n : ℂ) 1]
  simpa only [neg_one_mul, one_mul, sub_eq_add_neg, mul_neg, neg_mul, neg_neg] using
    (generalizedAiryA_coefficients (generalizedAiryOrder_pos n).le
      (generalizedAiryOrder_half_mul n) hz (arg_mul_mem_Ioc_of_generalizedAirySector hz₁ hz₂)
      (ε := -1))

/-- **DLMF 9.13.4**: `B_n(z) = (pz)^{1/2} (I_{−p}(ζ) + I_p(ζ))` with `ζ = 2p z^{(n+2)/2}`, for
`z ≠ 0` with `−2pπ < ph z ≤ 2pπ`. -/
theorem generalizedAiryB_eq_besselI {n : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    generalizedAiryB n z = ((generalizedAiryOrder n : ℂ) * z) ^ (1 / 2 : ℂ) *
      (besselI (-(generalizedAiryOrder n : ℂ))
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) +
        besselI (generalizedAiryOrder n)
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2))) := by
  rw [besselI_generalizedAiryZeta, besselI_generalizedAiryZeta, generalizedAiryB_def,
    neg_add_eq_sub, add_comm (generalizedAiryOrder n : ℂ) 1]
  simpa only [neg_one_mul, one_mul, sub_eq_add_neg, mul_neg, neg_mul, neg_neg] using
    (generalizedAiryB_coefficients (generalizedAiryOrder_pos n).le
      (generalizedAiryOrder_half_mul n) hz (arg_mul_mem_Ioc_of_generalizedAirySector hz₁ hz₂)
      (ε := 1))

/-- **DLMF 9.13.6**: for odd `n`, `A_n(−z) = p z^{1/2} (J_{−p}(ζ) + J_p(ζ))` with
`ζ = 2p z^{(n+2)/2}`, for `z ≠ 0` with `−2pπ < ph z ≤ 2pπ`. -/
theorem generalizedAiryA_neg_eq_besselJ {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z ≠ 0)
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    generalizedAiryA n (-z) = generalizedAiryOrder n * z ^ (1 / 2 : ℂ) *
      (besselJ (-(generalizedAiryOrder n : ℂ))
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) +
        besselJ (generalizedAiryOrder n)
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2))) := by
  rw [besselJ_generalizedAiryZeta, besselJ_generalizedAiryZeta, generalizedAiryA_def,
    neg_add_eq_sub, add_comm (generalizedAiryOrder n : ℂ) 1, (hn.add_even even_two).neg_pow,
    mul_neg]
  simpa only [neg_one_mul, one_mul, sub_eq_add_neg, mul_neg, neg_mul, neg_neg] using
    (generalizedAiryA_coefficients (generalizedAiryOrder_pos n).le
      (generalizedAiryOrder_half_mul n) hz (arg_mul_mem_Ioc_of_generalizedAirySector hz₁ hz₂)
      (ε := 1))

/-- **DLMF 9.13.7**: for odd `n`, `B_n(−z) = (pz)^{1/2} (J_{−p}(ζ) − J_p(ζ))` with
`ζ = 2p z^{(n+2)/2}`, for `z ≠ 0` with `−2pπ < ph z ≤ 2pπ`. -/
theorem generalizedAiryB_neg_eq_besselJ {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z ≠ 0)
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    generalizedAiryB n (-z) = ((generalizedAiryOrder n : ℂ) * z) ^ (1 / 2 : ℂ) *
      (besselJ (-(generalizedAiryOrder n : ℂ))
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) -
        besselJ (generalizedAiryOrder n)
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2))) := by
  rw [besselJ_generalizedAiryZeta, besselJ_generalizedAiryZeta, generalizedAiryB_def,
    neg_add_eq_sub, add_comm (generalizedAiryOrder n : ℂ) 1, (hn.add_even even_two).neg_pow,
    mul_neg]
  simpa only [neg_one_mul, one_mul, sub_eq_add_neg, mul_neg, neg_mul, neg_neg] using
    (generalizedAiryB_coefficients (generalizedAiryOrder_pos n).le
      (generalizedAiryOrder_half_mul n) hz (arg_mul_mem_Ioc_of_generalizedAirySector hz₁ hz₂)
      (ε := -1))

/-- For `x ≥ 0`, `ζ = 2p x^{(n+2)/2}` is real and the complex `I_ν(ζ)` is the real
modified Bessel function. -/
private theorem ofReal_besselI_generalizedAiryZeta (n : ℕ) (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (Real.besselI ν (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2)) : ℂ) =
      besselI ν (2 * (generalizedAiryOrder n : ℂ) * (x : ℂ) ^ (((n : ℂ) + 2) / 2)) := by
  rw [← besselI_ofReal _ (by have := generalizedAiryOrder_pos n; positivity)]
  simp only [ofReal_mul, ofReal_ofNat, ofReal_cpow hx, ofReal_div, ofReal_add,
    ofReal_natCast]

/-- For `x ≥ 0`, the bounds `−2pπ < ph x ≤ 2pπ` hold. -/
private theorem arg_ofReal_mem_generalizedAirySector (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    -(2 * generalizedAiryOrder n * π) < arg (x : ℂ) ∧
      arg (x : ℂ) ≤ 2 * generalizedAiryOrder n * π := by
  have := mul_pos (generalizedAiryOrder_pos n) Real.pi_pos
  rw [arg_ofReal_of_nonneg hx]
  constructor <;> linarith

/-- **DLMF 9.13.4** on the positive real axis: `A_n(x) = p x^{1/2} (I_{−p}(ζ) − I_p(ζ))` with
`ζ = 2p x^{(n+2)/2}`, for `x > 0`. -/
theorem generalizedAiryA_ofReal_eq_besselI (n : ℕ) {x : ℝ} (hx : 0 < x) :
    generalizedAiryA n x = ((generalizedAiryOrder n * √x *
      (Real.besselI (-generalizedAiryOrder n) (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2))
        - Real.besselI (generalizedAiryOrder n)
          (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2))) : ℝ) : ℂ) := by
  push_cast [ofReal_besselI_generalizedAiryZeta _ _ hx.le, ofReal_sqrt_eq_cpow hx.le]
  exact generalizedAiryA_eq_besselI (ofReal_ne_zero.2 hx.ne')
    (arg_ofReal_mem_generalizedAirySector n hx.le).1
    (arg_ofReal_mem_generalizedAirySector n hx.le).2

/-- **DLMF 9.13.4** on the positive real axis: `B_n(x) = (px)^{1/2} (I_{−p}(ζ) + I_p(ζ))` with
`ζ = 2p x^{(n+2)/2}`, for `x > 0`. -/
theorem generalizedAiryB_ofReal_eq_besselI (n : ℕ) {x : ℝ} (hx : 0 < x) :
    generalizedAiryB n x = ((√(generalizedAiryOrder n * x) *
      (Real.besselI (-generalizedAiryOrder n) (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2))
        + Real.besselI (generalizedAiryOrder n)
          (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2))) : ℝ) : ℂ) := by
  have hpx : 0 ≤ generalizedAiryOrder n * x := (mul_pos (generalizedAiryOrder_pos n) hx).le
  push_cast [ofReal_besselI_generalizedAiryZeta _ _ hx.le, ofReal_sqrt_eq_cpow hpx]
  exact generalizedAiryB_eq_besselI (ofReal_ne_zero.2 hx.ne')
    (arg_ofReal_mem_generalizedAirySector n hx.le).1
    (arg_ofReal_mem_generalizedAirySector n hx.le).2

end TauCeti
