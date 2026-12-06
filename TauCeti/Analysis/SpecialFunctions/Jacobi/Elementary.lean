/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary

/-!
# Elementary Jacobi functions

At the parameters `(α, β) = (-1/2, -1/2)`, `(1/2, -1/2)` and `(1/2, 1/2)` the Jacobi function
`φ_λ^{(α,β)}(t)` is elementary:

* `φ_λ^{(-1/2,-1/2)}(t) = cos λt`, the spherical function of the real line;
* `φ_λ^{(1/2,-1/2)}(t) = sin λt / (λ sinh t)`, the spherical function of real hyperbolic
  `3`-space;
* `φ_λ^{(1/2,1/2)}(t) = 2 sin λt / (λ sinh 2t)`.

The definition `Complex.jacobiFunction` evaluates the Gauss function through Pfaff's
transformation, which here reads `φ_λ(t) = (cosh² t)^{-a} Γ(α + 1) 𝐅(a, α + 1 - b; α + 1; tanh² t)`
with `a = (ρ + iλ)/2`, `b = (ρ - iλ)/2`. At these parameters the Gauss function is one of
`𝐅(a', a' + 1/2; c; tanh² t)` with `c = 1/2` or `3/2` (after exchanging the upper parameters in the
last case), given in terms of `(1 ± tanh t)^{…}` by
DLMF 15.4.7 and 15.4.9 on the unit disc
(`Complex.Gamma_one_half_mul_regularizedGaussHGFun_add_one_half_one_half_sq`,
`Complex.Gamma_one_half_mul_mul_regularizedGaussHGFun_add_one_half_three_halves_sq`), and
`cosh t (1 ± tanh t) = e^{±t}`.

The two sine formulas are also stated multiplied out (`λ sinh t φ_λ(t) = sin λt` and
`λ sinh 2t φ_λ(t) = 2 sin λt`), which hold for every complex `λ` and real `t`.

## Main results

* `Complex.jacobiFunction_cos`: `φ_λ^{(-1/2,-1/2)}(t) = cos λt`.
* `Complex.mul_sinh_mul_jacobiFunction_one_half_neg_one_half`,
  `Complex.jacobiFunction_sin`: `φ_λ^{(1/2,-1/2)}(t) = sin λt / (λ sinh t)`.
* `Complex.mul_sinh_two_mul_mul_jacobiFunction_one_half_one_half`,
  `Complex.jacobiFunction_one_half_one_half`: `φ_λ^{(1/2,1/2)}(t) = 2 sin λt / (λ sinh 2t)`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, 15.4.7, 15.4.9, 15.8.1 and 15.9.11.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, §11.3, (11.3.1).
-/

public section

namespace Complex

/-- The Jacobi function in Pfaff's form with the variable `tanh² t` and the prefactor
`(cosh² t)^{-a} = exp(-2 a log cosh t)`. -/
private theorem jacobiFunction_eq_exp_mul_regularizedGaussHGFun_tanh_sq (α β lam : ℂ) (t : ℝ) :
    jacobiFunction α β lam t =
      exp (-(2 * Real.log (Real.cosh t)) * ((α + β + 1 + I * lam) / 2)) *
        (Gamma (α + 1) * regularizedGaussHGFun ((α + β + 1 + I * lam) / 2)
          (α + 1 - (α + β + 1 - I * lam) / 2) (α + 1) ((Real.tanh t : ℂ) ^ 2)) := by
  have hbase : (1 - (-(Real.sinh t : ℂ) ^ 2)) = ((Real.cosh t ^ 2 : ℝ) : ℂ) := by
    rw [Real.cosh_sq]
    push_cast
    ring
  have harg : (-(Real.sinh t : ℂ) ^ 2) / ((-(Real.sinh t : ℂ) ^ 2) - 1) =
      (Real.tanh t : ℂ) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, ofReal_div, div_pow,
      show -(Real.sinh t : ℂ) ^ 2 - 1 = -((Real.cosh t ^ 2 : ℝ) : ℂ) by
        rw [Real.cosh_sq]; push_cast; ring]
    push_cast
    rw [neg_div_neg_eq]
  have hpow : (((Real.cosh t ^ 2 : ℝ) : ℂ)) ^ (-((α + β + 1 + I * lam) / 2)) =
      exp (-(2 * Real.log (Real.cosh t)) * ((α + β + 1 + I * lam) / 2)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), ← ofReal_log (by positivity),
      Real.log_pow]
    push_cast
    ring_nf
  rw [jacobiFunction_def, hbase, harg, hpow]

/-- The prefactor `(cosh² t)^{-s}` of Pfaff's form times `(1 + tanh t)^q`, where
`1 + tanh t = e^t / cosh t`, is `(cosh t)^{-(2s + q)} e^{qt}`. -/
private theorem exp_mul_one_add_tanh_cpow (s q : ℂ) (t : ℝ) :
    exp (-(2 * Real.log (Real.cosh t)) * s) * (1 + (Real.tanh t : ℂ)) ^ q =
      exp (-((2 * s + q) * Real.log (Real.cosh t))) * exp (q * t) := by
  have hC : 0 < Real.cosh t := Real.cosh_pos t
  rw [← ofReal_one, ← ofReal_add, Real.one_add_tanh,
    cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), ← ofReal_log (by positivity),
    Real.log_div (Real.exp_pos t).ne' hC.ne', Real.log_exp, ← exp_add, ← exp_add]
  congr 1
  push_cast
  ring

/-- The prefactor `(cosh² t)^{-s}` of Pfaff's form times `(1 - tanh t)^q`, where
`1 - tanh t = e^{-t} / cosh t`, is `(cosh t)^{-(2s + q)} e^{-qt}`. -/
private theorem exp_mul_one_sub_tanh_cpow (s q : ℂ) (t : ℝ) :
    exp (-(2 * Real.log (Real.cosh t)) * s) * (1 - (Real.tanh t : ℂ)) ^ q =
      exp (-((2 * s + q) * Real.log (Real.cosh t))) * exp (-(q * t)) := by
  have h := exp_mul_one_add_tanh_cpow s q (-t)
  rwa [Real.cosh_neg, Real.tanh_neg, ofReal_neg, ← sub_eq_add_neg, ofReal_neg, mul_neg] at h

/-- `‖tanh t‖ < 1`, which places `tanh² t` in the disc of convergence of the Gauss series. -/
private theorem norm_ofReal_tanh_lt_one (t : ℝ) : ‖(Real.tanh t : ℂ)‖ < 1 := by
  rw [norm_real, Real.norm_eq_abs]
  exact Real.abs_tanh_lt_one t

/-- **The Fourier case**: `φ_λ^{(-1/2,-1/2)}(t) = cos λt`, the spherical function of the real
line, for every complex `λ` and real `t`. -/
theorem jacobiFunction_cos (lam : ℂ) (t : ℝ) :
    jacobiFunction (-1 / 2) (-1 / 2) lam t = cos (lam * t) := by
  have ha : ((-1 / 2 : ℂ) + -1 / 2 + 1 + I * lam) / 2 = I * lam / 2 := by ring
  have hb : (-1 / 2 : ℂ) + 1 - ((-1 / 2 : ℂ) + -1 / 2 + 1 - I * lam) / 2 =
      I * lam / 2 + 1 / 2 := by ring
  have hc : (-1 / 2 : ℂ) + 1 = 1 / 2 := by norm_num
  rw [jacobiFunction_eq_exp_mul_regularizedGaussHGFun_tanh_sq, ha, hb, hc,
    Gamma_one_half_mul_regularizedGaussHGFun_add_one_half_one_half_sq _
      (norm_ofReal_tanh_lt_one t),
    mul_div_assoc', mul_add, exp_mul_one_add_tanh_cpow, exp_mul_one_sub_tanh_cpow,
    show 2 * (I * lam / 2) + -2 * (I * lam / 2) = 0 by ring, zero_mul, neg_zero, exp_zero,
    one_mul, one_mul, cos, add_comm]
  congr 3 <;> ring

/-- Pfaff's form of the Jacobi functions with `α = 1/2` and `β = ∓1/2` in elementary terms:
with `a' = (1 + iλ)/2` the Gauss function is `𝐅(a', a' + 1/2; 3/2; tanh² t)`, and DLMF 15.4.9 turns
`-iλ tanh t (cosh² t)^{-s} Γ(3/2) 𝐅(a', a' + 1/2; 3/2; tanh² t)` into
`-i (cosh t)^{-(2s - iλ)} sin λt`. -/
private theorem neg_I_mul_tanh_mul_exp_mul_Gamma_three_halves_mul_regularizedGaussHGFun
    (lam s : ℂ) (t : ℝ) :
    -(I * lam) * Real.tanh t * (exp (-(2 * Real.log (Real.cosh t)) * s) *
      (Gamma (3 / 2) * regularizedGaussHGFun ((1 + I * lam) / 2) ((1 + I * lam) / 2 + 1 / 2)
        (3 / 2) ((Real.tanh t : ℂ) ^ 2))) =
      -I * exp (-((2 * s - I * lam) * Real.log (Real.cosh t))) * sin (lam * t) := by
  have hF := Gamma_one_half_mul_mul_regularizedGaussHGFun_add_one_half_three_halves_sq
    ((1 + I * lam) / 2) (norm_ofReal_tanh_lt_one t)
  rw [show 1 - 2 * ((1 + I * lam) / 2) = -(I * lam) by ring] at hF
  have hΓ : Gamma (3 / 2) = Gamma (1 / 2) / 2 := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num)]
    ring
  -- The two powers of `1 ± tanh t` combine with the prefactor into
  -- `(cosh t)^{-(2s - iλ)} e^{∓iλt}`.
  have e₁ := exp_mul_one_add_tanh_cpow s (-(I * lam)) t
  have e₂ := exp_mul_one_sub_tanh_cpow s (-(I * lam)) t
  rw [← sub_eq_add_neg, show -(I * lam) * (t : ℂ) = -(lam * t) * I by ring] at e₁ e₂
  rw [show -(-(lam * t) * I) = (lam * t : ℂ) * I by ring] at e₂
  rw [hΓ, sin]
  linear_combination (1 / 2 : ℂ) * exp (-(2 * Real.log (Real.cosh t)) * s) * hF +
    (1 / 2 : ℂ) * e₁ - (1 / 2 : ℂ) * e₂ +
    (1 / 2 : ℂ) * exp (-((2 * s - I * lam) * Real.log (Real.cosh t))) *
      (exp (-(lam * t) * I) - exp ((lam * t) * I)) * I_sq

/-- **The case of real hyperbolic `3`-space**, multiplied out: `λ sinh t φ_λ^{(1/2,-1/2)}(t) =
sin λt` for every complex `λ` and real `t`. -/
theorem mul_sinh_mul_jacobiFunction_one_half_neg_one_half (lam : ℂ) (t : ℝ) :
    lam * Real.sinh t * jacobiFunction (1 / 2) (-1 / 2) lam t = sin (lam * t) := by
  have ha : ((1 / 2 : ℂ) + -1 / 2 + 1 + I * lam) / 2 = (1 + I * lam) / 2 := by ring
  have hb : (1 / 2 : ℂ) + 1 - ((1 / 2 : ℂ) + -1 / 2 + 1 - I * lam) / 2 =
      (1 + I * lam) / 2 + 1 / 2 := by ring
  have hc : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
  have h := neg_I_mul_tanh_mul_exp_mul_Gamma_three_halves_mul_regularizedGaussHGFun lam
    ((1 + I * lam) / 2) t
  rw [show 2 * ((1 + I * lam) / 2) - I * lam = 1 by ring, one_mul] at h
  rw [jacobiFunction_eq_exp_mul_regularizedGaussHGFun_tanh_sq, ha, hb, hc]
  set φ := exp (-(2 * Real.log (Real.cosh t)) * ((1 + I * lam) / 2)) *
    (Gamma (3 / 2) * regularizedGaussHGFun ((1 + I * lam) / 2) ((1 + I * lam) / 2 + 1 / 2)
      (3 / 2) ((Real.tanh t : ℂ) ^ 2))
  have hC : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos t).ne'
  have hexp : exp (-(Real.log (Real.cosh t) : ℂ)) * Real.cosh t = 1 := by
    rw [exp_neg, ofReal_log (Real.cosh_pos t).le, exp_log hC, inv_mul_cancel₀ hC]
  have htanh : (Real.tanh t : ℂ) * Real.cosh t = Real.sinh t := by
    rw [Real.tanh_eq_sinh_div_cosh, ofReal_div, div_mul_cancel₀ _ hC]
  linear_combination (I * Real.cosh t) * h - lam * φ * htanh + sin (lam * t) * hexp +
    (lam * Real.tanh t * Real.cosh t * φ -
      Real.cosh t * exp (-(Real.log (Real.cosh t) : ℂ)) * sin (lam * t)) * I_sq

/-- **The case of real hyperbolic `3`-space**: `φ_λ^{(1/2,-1/2)}(t) = sin λt / (λ sinh t)` for
`λ ≠ 0` and `t ≠ 0`. -/
theorem jacobiFunction_sin {lam : ℂ} (hlam : lam ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    jacobiFunction (1 / 2) (-1 / 2) lam t = sin (lam * t) / (lam * Real.sinh t) := by
  have hs : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sinh_ne_zero.2 ht)
  rw [eq_div_iff (mul_ne_zero hlam hs), mul_comm,
    mul_sinh_mul_jacobiFunction_one_half_neg_one_half]

/-- The Jacobi function with `(α, β) = (1/2, 1/2)`, multiplied out:
`λ sinh 2t φ_λ^{(1/2,1/2)}(t) = 2 sin λt` for every complex `λ` and real `t`. -/
theorem mul_sinh_two_mul_mul_jacobiFunction_one_half_one_half (lam : ℂ) (t : ℝ) :
    lam * Real.sinh (2 * t) * jacobiFunction (1 / 2) (1 / 2) lam t = 2 * sin (lam * t) := by
  have ha : ((1 / 2 : ℂ) + 1 / 2 + 1 + I * lam) / 2 = (1 + I * lam) / 2 + 1 / 2 := by ring
  have hb : (1 / 2 : ℂ) + 1 - ((1 / 2 : ℂ) + 1 / 2 + 1 - I * lam) / 2 = (1 + I * lam) / 2 := by
    ring
  have hc : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
  have h := neg_I_mul_tanh_mul_exp_mul_Gamma_three_halves_mul_regularizedGaussHGFun lam
    ((1 + I * lam) / 2 + 1 / 2) t
  rw [show 2 * ((1 + I * lam) / 2 + 1 / 2) - I * lam = 2 by ring] at h
  -- Here the Gauss function is `𝐅(a' + 1/2, a'; 3/2; tanh² t)` with `a' = (1 + iλ)/2`.
  rw [jacobiFunction_eq_exp_mul_regularizedGaussHGFun_tanh_sq, ha, hb, hc,
    regularizedGaussHGFun_symm ((1 + I * lam) / 2 + 1 / 2)]
  set φ := exp (-(2 * Real.log (Real.cosh t)) * ((1 + I * lam) / 2 + 1 / 2)) *
    (Gamma (3 / 2) * regularizedGaussHGFun ((1 + I * lam) / 2) ((1 + I * lam) / 2 + 1 / 2)
      (3 / 2) ((Real.tanh t : ℂ) ^ 2))
  have hC : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos t).ne'
  have hexp : exp (-(2 * (Real.log (Real.cosh t) : ℂ))) * (Real.cosh t) ^ 2 = 1 := by
    rw [show -(2 * (Real.log (Real.cosh t) : ℂ)) = -Real.log (Real.cosh t) +
      -Real.log (Real.cosh t) by ring, exp_add, exp_neg, ofReal_log (Real.cosh_pos t).le,
      exp_log hC]
    field_simp
  have htanh : (Real.tanh t : ℂ) * Real.cosh t = Real.sinh t := by
    rw [Real.tanh_eq_sinh_div_cosh, ofReal_div, div_mul_cancel₀ _ hC]
  rw [Real.sinh_two_mul, ofReal_mul, ofReal_mul, ofReal_ofNat]
  linear_combination (2 * I * (Real.cosh t : ℂ) ^ 2) * h -
    2 * lam * Real.cosh t * φ * htanh + 2 * sin (lam * t) * hexp +
    2 * (lam * Real.tanh t * (Real.cosh t : ℂ) ^ 2 * φ -
      (Real.cosh t : ℂ) ^ 2 * exp (-(2 * (Real.log (Real.cosh t) : ℂ))) * sin (lam * t)) * I_sq

/-- The Jacobi function with `(α, β) = (1/2, 1/2)`:
`φ_λ^{(1/2,1/2)}(t) = 2 sin λt / (λ sinh 2t)` for `λ ≠ 0` and `t ≠ 0`. -/
theorem jacobiFunction_one_half_one_half {lam : ℂ} (hlam : lam ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    jacobiFunction (1 / 2) (1 / 2) lam t = 2 * sin (lam * t) / (lam * Real.sinh (2 * t)) := by
  have hs : (Real.sinh (2 * t) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sinh_ne_zero.2 (mul_ne_zero two_ne_zero ht))
  rw [eq_div_iff (mul_ne_zero hlam hs), mul_comm,
    mul_sinh_two_mul_mul_jacobiFunction_one_half_one_half]

end Complex
