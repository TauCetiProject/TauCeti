/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument

/-!
# The normalized Bessel function

Write `F(c; w) = ∑ₖ wᵏ / (k! Γ(c + k))` for the regularized function
`Complex.regularizedHGFun 0 {c}`. The normalized Bessel function
`𝔧_ν(z) = Γ(ν + 1) F(ν + 1; −(z/2)²)` is entire and even in `z`, it is `1` at `z = 0` when
`Γ(ν + 1) ≠ 0`, and `(z/2)^ν 𝔧_ν(z) = Γ(ν + 1) J_ν(z)`. At a negative integer `ν`, Mathlib's
`Γ(ν + 1)` is `0` and `𝔧_ν = 0`.

## Main definitions

* `TauCeti.besselJNormalized`: the normalized Bessel function `𝔧_ν`.

## Main results

* `TauCeti.hasSum_besselJNormalized`, `TauCeti.besselJNormalized_neg`,
  `TauCeti.besselJNormalized_zero_right`: the power series, evenness and the value at `0`.
* `TauCeti.hasDerivAt_besselJNormalized`, `TauCeti.deriv_besselJNormalized`,
  `TauCeti.differentiable_besselJNormalized`: `𝔧_ν` is entire, with
  `𝔧_ν'(z) = −z/(2(ν + 1)) 𝔧_{ν+1}(z)`.
* `TauCeti.cpow_mul_besselJNormalized`, `TauCeti.besselJNormalized_eq_mul_besselJ`,
  `TauCeti.besselJNormalized_eq_zero_iff`: the relation to `J_ν` and to its zeros.
* `TauCeti.besselJNormalized_natCast_div_two_sub_one`: `𝔧_{n/2−1}` is the zonal Bessel function of
  `ℝⁿ`.
* `TauCeti.besselJNormalized_neg_one_half`, `TauCeti.besselJNormalized_one_half`:
  `𝔧_{−1/2}(z) = cos z` and `𝔧_{1/2}(z) = sin z / z`.

## References

* B. Braams, `lean-SFIT`, `SFIT/Hankel/Basic/Convolution.lean`,
  <https://github.com/bjbraams/lean-SFIT>, for the definition and its first properties.
-/

public section

noncomputable section

open Complex
open scoped Nat

namespace TauCeti

/-- The **normalized Bessel function** `𝔧_ν(z) = Γ(ν + 1) ∑ₖ (−(z/2)²)ᵏ / (k! Γ(ν + 1 + k))`. At a
negative integer `ν` it is `0`, because Mathlib's Gamma function vanishes at its poles. -/
def besselJNormalized (ν z : ℂ) : ℂ :=
  Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2)

/-- The normalized Bessel function in terms of the regularized function
`Complex.regularizedHGFun`. -/
theorem besselJNormalized_def (ν z : ℂ) :
    besselJNormalized ν z = Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) := (rfl)

/-- The power series `𝔧_ν(z) = ∑ₖ (Γ(ν + 1) / (k! Γ(ν + 1 + k))) (−(z/2)²)ᵏ`, for all complex `ν`
and `z`. -/
theorem hasSum_besselJNormalized (ν z : ℂ) :
    HasSum (fun k : ℕ ↦ Gamma (ν + 1) / (k ! * Gamma (ν + 1 + k)) * (-(z / 2) ^ 2) ^ k)
      (besselJNormalized ν z) := by
  rw [besselJNormalized_def]
  refine ((hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) _).mul_left _).congr_fun
    fun k ↦ ?_
  rw [regularizedHGFunCoeff_zero_singleton, div_eq_mul_inv, mul_assoc]

/-- The power series of `𝔧_ν` at a real argument, with real coefficients. -/
theorem hasSum_besselJNormalized_ofReal {ν : ℝ} (hν : Real.Gamma (ν + 1) ≠ 0) (w : ℝ) :
    HasSum (fun k : ℕ ↦
      (((-(w / 2) ^ 2) ^ k / (k ! * (ascPochhammer ℝ k).eval (ν + 1)) : ℝ) : ℂ))
      (besselJNormalized ν w) := by
  refine (hasSum_besselJNormalized ν w).congr_fun fun k ↦ ?_
  have hg := Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul (x := ν + 1)
    (fun m h ↦ hν ((Real.Gamma_eq_zero_iff _).2 ⟨m, h⟩)) k
  have hc : Real.Gamma (ν + 1) / (k ! * Real.Gamma (ν + 1 + k)) =
      1 / (k ! * (ascPochhammer ℝ k).eval (ν + 1)) := by
    rw [hg]
    field_simp
  have hcoeff : Gamma ((ν : ℂ) + 1) / (k ! * Gamma (ν + 1 + k)) =
      ((1 / (k ! * (ascPochhammer ℝ k).eval (ν + 1)) : ℝ) : ℂ) := by
    rw [← hc]
    simp only [ofReal_div, ofReal_mul, ofReal_natCast, ofReal_add, ofReal_one, ← Gamma_ofReal]
  rw [hcoeff]
  push_cast
  ring

/-- `𝔧_ν(0) = 1` when `Γ(ν + 1) ≠ 0`, that is when `ν` is not a negative integer. -/
theorem besselJNormalized_zero_right {ν : ℂ} (hν : Gamma (ν + 1) ≠ 0) :
    besselJNormalized ν 0 = 1 := by
  simp [besselJNormalized_def, regularizedHGFunCoeff_zero_singleton, hν]

/-- The normalized Bessel function is even. -/
@[simp]
theorem besselJNormalized_neg (ν z : ℂ) : besselJNormalized ν (-z) = besselJNormalized ν z := by
  simp only [besselJNormalized_def, neg_div, neg_sq]

/-- The derivative `𝔧_ν'(z) = −z/(2(ν + 1)) 𝔧_{ν+1}(z)`. For `ν = −1` both sides are `0`. -/
theorem hasDerivAt_besselJNormalized (ν z : ℂ) :
    HasDerivAt (besselJNormalized ν) (-(z / (2 * (ν + 1))) * besselJNormalized (ν + 1) z) z := by
  have hfun : besselJNormalized ν =
      fun w ↦ Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-4⁻¹ * w ^ 2) := by
    funext w
    rw [besselJNormalized_def]
    ring_nf
  rw [hfun]
  refine ((hasDerivAt_regularizedHGFun_zero_singleton_mul_sq (ν + 1) (-4⁻¹) z).const_mul
    (Gamma (ν + 1))).congr_deriv ?_
  rw [besselJNormalized_def, show -(z / 2) ^ 2 = -4⁻¹ * z ^ 2 by ring]
  rcases eq_or_ne (ν + 1) 0 with h | h
  · simp [h]
  · rw [Gamma_add_one _ h]
    field_simp
    ring

/-- The derivative of the normalized Bessel function, as a function. -/
@[simp] theorem deriv_besselJNormalized (ν : ℂ) :
    deriv (besselJNormalized ν) =
      fun z ↦ -(z / (2 * (ν + 1))) * besselJNormalized (ν + 1) z :=
  funext fun z ↦ (hasDerivAt_besselJNormalized ν z).deriv

/-- The normalized Bessel function is entire. -/
@[fun_prop]
theorem differentiable_besselJNormalized (ν : ℂ) : Differentiable ℂ (besselJNormalized ν) :=
  fun z ↦ (hasDerivAt_besselJNormalized ν z).differentiableAt

/-- `(z/2)^ν 𝔧_ν(z) = Γ(ν + 1) J_ν(z)` for all complex `ν` and `z`, with the principal power. -/
theorem cpow_mul_besselJNormalized (ν z : ℂ) :
    (z / 2) ^ ν * besselJNormalized ν z = Gamma (ν + 1) * besselJ ν z := by
  rw [besselJNormalized_def, besselJ_def]
  ring

/-- `𝔧_ν(z) = Γ(ν + 1) (z/2)^{−ν} J_ν(z)` for `z ≠ 0`, with the principal power. -/
theorem besselJNormalized_eq_mul_besselJ (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJNormalized ν z = Gamma (ν + 1) * (z / 2) ^ (-ν) * besselJ ν z := by
  have h : (z / 2) ^ ν ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hz two_ne_zero))
  rw [mul_right_comm, ← cpow_mul_besselJNormalized, cpow_neg]
  field_simp

/-- For `z ≠ 0`, `𝔧_ν(z) = 0` if and only if `J_ν(z) = 0`, when `ν` is not a negative integer. -/
theorem besselJNormalized_eq_zero_iff {ν z : ℂ} (hν : Gamma (ν + 1) ≠ 0) (hz : z ≠ 0) :
    besselJNormalized ν z = 0 ↔ besselJ ν z = 0 := by
  simp [besselJNormalized_eq_mul_besselJ ν hz, hν, cpow_eq_zero_iff, hz]

/-- At `ν = n/2 − 1` the normalized Bessel function is the zonal Bessel function of `ℝⁿ`:
`𝔧_{n/2−1}(λ r) = Ω_n(λ, r)`. -/
theorem besselJNormalized_natCast_div_two_sub_one (n : ℕ) (lam : ℂ) (r : ℝ) :
    besselJNormalized (n / 2 - 1) (lam * r) = besselZonal n lam r := by
  rw [besselJNormalized_def, besselZonal_eq_gamma_mul_regularizedHGFun, sub_add_cancel]
  ring_nf

/-- `𝔧_{−1/2}(z) = cos z`. -/
@[simp]
theorem besselJNormalized_neg_one_half (z : ℂ) : besselJNormalized (-2⁻¹) z = cos z := by
  rw [besselJNormalized_def, ← cosh_mul_I, ← Gamma_one_half_mul_regularizedHGFun_sq_div_four,
    mul_pow, I_sq]
  ring_nf

/-- `𝔧_{1/2}(z) = sin z / z` for `z ≠ 0`; the value at `0` is `1`, by
`TauCeti.besselJNormalized_zero_right`. -/
theorem besselJNormalized_one_half {z : ℂ} (hz : z ≠ 0) :
    besselJNormalized 2⁻¹ z = sin z / z := by
  have h := Gamma_one_half_mul_mul_regularizedHGFun_three_halves_sq_div_four (z * I)
  rw [sinh_mul_I, mul_pow, I_sq, show z ^ 2 * -1 / 4 = -(z / 2) ^ 2 by ring] at h
  rw [besselJNormalized_def, Gamma_add_one _ (by norm_num), eq_div_iff hz,
    show (2⁻¹ : ℂ) + 1 = 3 / 2 by norm_num, ← one_div]
  exact mul_right_cancel₀ I_ne_zero (by linear_combination h)

/-- The normalized Bessel function is nonzero on the imaginary axis, for real `ν > -1`. -/
theorem besselJNormalized_ofReal_mul_I_ne_zero {ν : ℝ} (hν : -1 < ν) (y : ℝ) :
    besselJNormalized ν (y * I) ≠ 0 := by
  have hν1 : 0 < ν + 1 := by linarith
  have h := regularizedHGFun_zero_singleton_ofReal_re_pos hν1 (sq_nonneg (y / 2))
  have hcast : -((y : ℂ) * I / 2) ^ 2 = ((y / 2) ^ 2 : ℝ) := by
    push_cast
    linear_combination -(y : ℂ) ^ 2 / 4 * I_sq
  rw [besselJNormalized_def, hcast, ← ofReal_one, ← ofReal_add]
  refine mul_ne_zero (Gamma_ne_zero_of_re_pos (by simpa using hν1)) fun h0 ↦ h.ne' ?_
  rw [h0, zero_re]

end TauCeti
