/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Second-order linear equations with constant coefficients

For complex `a` and `r` the equation `φ'' + 2a φ' + (a² - r²) φ = 0` on `[0, ∞)` has the solution

`φ t = e^(-at) (φ(0) cosh (r t) + (φ′(0) + a φ(0)) S)`,

where `S = sinh (r t) / r` for `r ≠ 0` and `S = t` for `r = 0`, and no other solution has the same
initial values (`TauCeti.secondOrder_const_eq_of_hasDerivWithinAt`). Every equation
`φ'' + p φ' + q φ = 0` with constant coefficients has this form, with `a = p / 2` and a root `r` of
`a² - q`. Both sides are even in `r`, so the choice of the root does not matter.

The proof uses no uniqueness theorem. For a solution `φ` the two functions

`e^(at) (φ cosh (r t) - (φ′ + a φ) S)`, `e^(at) ((φ′ + a φ) cosh (r t) - r² φ S)`

have derivative zero. Their values at `0` determine `φ`, since `cosh² (r t) - r² S² = 1`.
-/

public section

open Set

namespace TauCeti

/-- The solution `S` of `S'' = r² S` with `S(0) = 0` and `S′(0) = 1`. -/
private noncomputable def sinhDiv (r : ℂ) (t : ℝ) : ℂ :=
  if r = 0 then (t : ℂ) else Complex.sinh (r * t) / r

private theorem mul_sinhDiv (r : ℂ) (t : ℝ) : r * sinhDiv r t = Complex.sinh (r * t) := by
  rw [sinhDiv]
  split_ifs with h
  · simp [h]
  · field_simp

private theorem hasDerivAt_mul_ofReal (r : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ r * (t : ℂ)) r t := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul r

private theorem hasDerivAt_cosh_mul (r : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cosh (r * t)) (r ^ 2 * sinhDiv r t) t := by
  refine ((Complex.hasDerivAt_cosh (r * t)).comp t (hasDerivAt_mul_ofReal r t)).congr_deriv ?_
  rw [← mul_sinhDiv]
  ring

private theorem hasDerivAt_sinhDiv (r : ℂ) (t : ℝ) :
    HasDerivAt (sinhDiv r) (Complex.cosh (r * t)) t := by
  by_cases h : r = 0
  · have : sinhDiv r = fun t : ℝ ↦ (t : ℂ) := by
      ext t
      simp [sinhDiv, h]
    rw [this, h]
    simpa using hasDerivAt_mul_ofReal 1 t
  · have : sinhDiv r = fun t : ℝ ↦ Complex.sinh (r * t) / r := by
      ext t
      simp [sinhDiv, h]
    rw [this]
    exact (((Complex.hasDerivAt_sinh (r * t)).comp t (hasDerivAt_mul_ofReal r t)).div_const
      r).congr_deriv (mul_div_cancel_right₀ _ h)

/-- **The solution of a second-order linear equation with constant coefficients.** If `φ` solves
`φ'' + 2a φ' + (a² - r²) φ = 0` on `[0, ∞)`, written as a system for `φ` and its derivative `χ`,
then `φ t = e^(-at) (φ(0) cosh (r t) + (χ(0) + a φ(0)) S)` for `t ≥ 0`, where `S = sinh (r t) / r`
for `r ≠ 0` and `S = t` for `r = 0`. In particular `φ` is determined by its initial values. -/
theorem secondOrder_const_eq_of_hasDerivWithinAt {φ χ : ℝ → ℂ} {a r : ℂ}
    (hφ : ∀ t ≥ 0, HasDerivWithinAt φ (χ t) (Ici 0) t)
    (hχ : ∀ t ≥ 0, HasDerivWithinAt χ ((r ^ 2 - a ^ 2) * φ t - 2 * a * χ t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    φ t = Complex.exp (-(a * t)) *
      (φ 0 * Complex.cosh (r * t) +
        (χ 0 + a * φ 0) * if r = 0 then (t : ℂ) else Complex.sinh (r * t) / r) := by
  rw [← sinhDiv]
  have hconst {W : ℝ → ℂ} (hW : ∀ s ≥ 0, HasDerivWithinAt W 0 (Ici 0) s) : W t = W 0 :=
    constant_of_has_deriv_right_zero
      (fun s hs ↦ (hW s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hW s hs.1).mono (Ici_subset_Ici.2 hs.1)) t (right_mem_Icc.2 ht)
  have hexp (s : ℝ) : HasDerivWithinAt (fun s : ℝ ↦ Complex.exp (a * s))
      (Complex.exp (a * s) * a) (Ici 0) s :=
    ((Complex.hasDerivAt_exp (a * s)).comp s (hasDerivAt_mul_ofReal a s)).hasDerivWithinAt
  have h₁ := hconst (W := fun s ↦ Complex.exp (a * s) *
    (φ s * Complex.cosh (r * s) - (χ s + a * φ s) * sinhDiv r s)) fun s hs ↦
      ((hexp s).fun_mul (((hφ s hs).fun_mul (hasDerivAt_cosh_mul r s).hasDerivWithinAt).fun_sub
        (((hχ s hs).fun_add ((hφ s hs).const_mul a)).fun_mul
          (hasDerivAt_sinhDiv r s).hasDerivWithinAt))).congr_deriv (by ring)
  have h₂ := hconst (W := fun s ↦ Complex.exp (a * s) *
    ((χ s + a * φ s) * Complex.cosh (r * s) - r ^ 2 * (φ s * sinhDiv r s))) fun s hs ↦
      ((hexp s).fun_mul ((((hχ s hs).fun_add ((hφ s hs).const_mul a)).fun_mul
        (hasDerivAt_cosh_mul r s).hasDerivWithinAt).fun_sub (((hφ s hs).fun_mul
          (hasDerivAt_sinhDiv r s).hasDerivWithinAt).const_mul (r ^ 2)))).congr_deriv (by ring)
  have h₀ : sinhDiv r 0 = 0 := by simp [sinhDiv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.cosh_zero, h₀, mul_one,
    one_mul, sub_zero] at h₁ h₂
  have hsq : Complex.cosh (r * t) ^ 2 - (r * sinhDiv r t) ^ 2 = 1 := by
    rw [mul_sinhDiv, Complex.cosh_sq_sub_sinh_sq]
  have hexp' : Complex.exp (-(a * t)) * Complex.exp (a * t) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination Complex.exp (-(a * t)) * Complex.cosh (r * t) * h₁ +
    Complex.exp (-(a * t)) * sinhDiv r t * h₂ - φ t * hsq -
    φ t * (Complex.cosh (r * t) ^ 2 - (r * sinhDiv r t) ^ 2) * hexp'

end TauCeti
