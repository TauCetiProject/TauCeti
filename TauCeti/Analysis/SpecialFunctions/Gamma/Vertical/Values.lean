/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Conjugation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic

/-!
# Values of the Gamma and digamma functions on vertical lines

The reflection formulas `Γ(z) Γ(1 - z) = π / sin (π z)` and `ψ(1 - z) = ψ(z) + π cot (π z)`,
read on the lines `Re z = 1/2`, `Re z = 1/4` and `Re z = 0`, where `1 - z` is the complex
conjugate of `z`, of `z + 1/2` and of `z + 1`, give closed forms in the hyperbolic functions of
`π y`, for real `y`.

## Main results

* `Complex.Gamma_quarter_add_mul_I`:
  `Γ(1/4 + i y) Γ(3/4 - i y) = π √2 / (cosh (π y) + i sinh (π y))`.
* `Real.Gamma_one_fourth_mul_Gamma_three_fourths`: `Γ(1/4) Γ(3/4) = π √2`, the case `y = 0`.
* `Complex.Gamma_quarter_add_mul_I_div_Gamma_three_quarters_add_mul_I`:
  `Γ(1/4 + i y) / Γ(3/4 + i y) = |Γ(1/4 + i y)|² / (π √2) · (cosh (π y) - i sinh (π y))`.
* `Complex.im_digamma_mul_I`: `Im ψ(i y) = 1 / (2 y) + (π / 2) coth (π y)`.
* `Complex.im_digamma_half_add_mul_I`: `Im ψ(1/2 + i y) = (π / 2) tanh (π y)`.
* `Complex.im_digamma_one_add_mul_I`: `Im ψ(1 + i y) = -1 / (2 y) + (π / 2) coth (π y)`.

The half-line Gamma norm formula (DLMF 5.4.4) is already provided by
`Complex.norm_Gamma_sq_of_re_eq_one_half` in
`TauCeti.Analysis.SpecialFunctions.Gamma.CriticalLine.Basic`. Its product form follows from
`Complex.Gamma_conj`, `Complex.mul_conj` and `Complex.normSq_eq_norm_sq`.

The two formulas with `coth (π y)`, written `cosh (π y) / sinh (π y)`, also hold at `y = 0`, where
both sides are `0`: `ψ(0) = 0` is the value of Mathlib's `Complex.digamma` at the pole, `ψ(1)` is
real, and division by zero is `0`.

The statements and proofs are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/Gamma/SpecialValues.lean`
(`Gamma_quarter_mul_I`, `digamma_mul_I_im`, `digamma_half_add_mul_I_im`,
`digamma_one_add_mul_I_im`). The Gamma quotient reformulates the reflection step in
`value_sq_mul_sin` in the same project's `DLMF/ParabolicCylinder/Weber/Solutions.lean`.

## References

* R. Remmert, *Classical Topics in Complex Function Theory*, Graduate Texts in Mathematics 172,
  Springer, 1998: Ch. 2, §2.1, 3), p. 40.
* [NIST DLMF, equations 5.4.4, 5.4.5 and 5.4.16–5.4.18](https://dlmf.nist.gov/5.4).
-/

public section

open scoped Real ComplexConjugate

namespace Complex

/-- **The Gamma function on the lines `Re z = 1/4` and `Re z = 3/4`** (DLMF 5.4.5): for real `y`,
`Γ(1/4 + i y) Γ(3/4 - i y) = π √2 / (cosh (π y) + i sinh (π y))`. -/
theorem Gamma_quarter_add_mul_I (y : ℝ) :
    Gamma (1 / 4 + I * y) * Gamma (3 / 4 - I * y) =
      (π * Real.sqrt 2 : ℝ) / ((Real.cosh (π * y) : ℂ) + I * Real.sinh (π * y)) := by
  have hsin : sin (π * (1 / 4 + I * y)) =
      (Real.sqrt 2 : ℂ) / 2 * ((Real.cosh (π * y) : ℂ) + I * Real.sinh (π * y)) := by
    -- `sin_add_mul_I` needs a sum with the imaginary factor on the right;
    -- rewriting alone does not distribute π or commute I past y.
    have harg : (π : ℂ) * (1 / 4 + I * y) =
        ((π / 4 : ℝ) : ℂ) + ((π * y : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [harg, sin_add_mul_I]
    simp only [← ofReal_sin, ← ofReal_cos, Real.sin_pi_div_four,
      Real.cos_pi_div_four, ← ofReal_cosh, ← ofReal_sinh]
    push_cast
    ring
  have hsqrt : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := mod_cast Real.mul_self_sqrt zero_le_two
  have hsqrt0 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 zero_lt_two)
  -- Express the second argument as the reflection partner; `rw` does not
  -- normalize the rational constants in this affine expression.
  have hreflect : (3 / 4 - I * y : ℂ) = 1 - (1 / 4 + I * y) := by ring
  rw [hreflect, Gamma_mul_Gamma_one_sub, hsin,
    ← div_div, ofReal_mul]
  congr 1
  field_simp
  linear_combination (-1 : ℂ) * hsqrt

/-- **The reflection formula at `1/4`**: `Γ(1/4) Γ(3/4) = π √2`. -/
theorem _root_.Real.Gamma_one_fourth_mul_Gamma_three_fourths :
    Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = π * √2 := by
  rw [← ofReal_inj, ofReal_mul, ← Gamma_ofReal, ← Gamma_ofReal]
  simpa using Gamma_quarter_add_mul_I 0

/-- **The Gamma quotient on the lines `Re z = 1/4` and `Re z = 3/4`**: for real `y`,
`Γ(1/4 + i y) / Γ(3/4 + i y) = |Γ(1/4 + i y)|² / (π √2) · (cosh (π y) - i sinh (π y))`. -/
theorem Gamma_quarter_add_mul_I_div_Gamma_three_quarters_add_mul_I (y : ℝ) :
    Gamma (1 / 4 + I * y) / Gamma (3 / 4 + I * y) =
      (normSq (Gamma (1 / 4 + I * y)) / (π * Real.sqrt 2) : ℝ) *
        ((Real.cosh (π * y) : ℂ) - I * Real.sinh (π * y)) := by
  have h₃ : Gamma (3 / 4 + I * y) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hc : conj (Gamma (1 / 4 + I * y)) = Gamma (1 / 4 + I * (-y : ℝ)) := by
    rw [← Gamma_conj]
    congr 1
    simp [map_ofNat]
  have hq := Gamma_quarter_add_mul_I (-y)
  rw [← hc, show (3 / 4 - I * ((-y : ℝ) : ℂ)) = 3 / 4 + I * y by push_cast; ring, mul_neg,
    Real.cosh_neg, Real.sinh_neg, ofReal_neg, mul_neg, ← sub_eq_add_neg] at hq
  have hcs : (Real.cosh (π * y) : ℂ) - I * Real.sinh (π * y) ≠ 0 := fun h ↦ by
    have := congrArg re h
    simp only [sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero,
      zero_re] at this
    exact (Real.cosh_pos _).ne' this
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [eq_div_iff hcs] at hq
  rw [ofReal_mul] at hq
  rw [ofReal_div, ← mul_conj, ofReal_mul, div_eq_iff h₃]
  generalize Gamma (1 / 4 + I * y) = g at hq ⊢
  generalize Gamma (3 / 4 + I * y) = g₃ at hq ⊢
  field_simp
  linear_combination (-g) * hq

/-- **The digamma function on the imaginary axis** (DLMF 5.4.16): for real `y`,
`Im ψ(i y) = 1 / (2 y) + (π / 2) coth (π y)`. At `y = 0` both sides are `0`. -/
theorem im_digamma_mul_I (y : ℝ) :
    (digamma (I * y)).im = 1 / (2 * y) + π / 2 * (Real.cosh (π * y) / Real.sinh (π * y)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hint : ∀ n : ℤ, I * (y : ℂ) ≠ n := fun n h ↦ hy (by simpa using congrArg im h)
  have hneg : ∀ m : ℕ, -(I * (y : ℂ)) ≠ -(m : ℂ) := fun m h ↦
    hy (by simpa using congrArg im h)
  -- The reflection formula at `i y` and the recurrence at `-i y` give `ψ(-i y)`.
  have h1 := digamma_one_sub hint
  have h2 := digamma_apply_add_one _ hneg
  rw [neg_add_eq_sub] at h2
  have h3 : digamma (-(I * y)) = conj (digamma (I * y)) := by
    rw [← digamma_conj]
    simp
  have hinv : (-(I * (y : ℂ)))⁻¹ = ((1 / y : ℝ) : ℂ) * I := by
    rw [← neg_inv, mul_inv, inv_I]
    push_cast
    ring
  have hcot : cot (π * (I * y)) = -((Real.cosh (π * y) / Real.sinh (π * y) : ℝ) : ℂ) * I := by
    -- `cot_mul_I` needs I on the right, which requires commutative-ring normalization.
    have harg : (π : ℂ) * (I * y) = ((π * y : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [harg, cot_mul_I, coth_eq_cosh_div_sinh]
    simp
  have hkey : digamma (I * y) - conj (digamma (I * y)) =
      ((π * (Real.cosh (π * y) / Real.sinh (π * y)) + 1 / y : ℝ) : ℂ) * I := by
    rw [← h3, ofReal_add, ofReal_mul]
    linear_combination -h1 + h2 - (π : ℂ) * hcot + hinv
  rw [sub_conj] at hkey
  have him := ofReal_injective (mul_left_injective₀ I_ne_zero hkey)
  rw [one_div, mul_inv, ← one_div y]
  linarith

/-- **The digamma function on the line `Re z = 1/2`** (DLMF 5.4.17): for real `y`,
`Im ψ(1/2 + i y) = (π / 2) tanh (π y)`. -/
theorem im_digamma_half_add_mul_I (y : ℝ) :
    (digamma (1 / 2 + I * y)).im = π / 2 * Real.tanh (π * y) := by
  have hint : ∀ n : ℤ, (1 / 2 + I * (y : ℂ)) ≠ n := fun n h ↦ by
    have hre : (2 : ℝ)⁻¹ = n := by simpa using congrArg re h
    have h2 : (2 * n : ℤ) = 1 := by
      have : (2 : ℝ) * n = 1 := by rw [← hre]; norm_num
      exact_mod_cast this
    omega
  have hconj : conj (1 / 2 + I * (y : ℂ)) = 1 - (1 / 2 + I * y) := by
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, conj_I, conj_ofReal]
    ring
  have h1 := digamma_one_sub hint
  rw [← hconj, digamma_conj] at h1
  have hcot : cot (π * (1 / 2 + I * y)) = -((Real.tanh (π * y) : ℝ) : ℂ) * I := by
    -- The addition formulas need π / 2 + t * I; rewriting alone does not
    -- distribute π or commute I past y in the original argument.
    have harg : (π : ℂ) * (1 / 2 + I * y) =
        (π : ℂ) / 2 + ((π * y : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [cot_eq_cos_div_sin, harg, sin_add_mul_I, cos_add_mul_I]
    simp only [sin_pi_div_two, cos_pi_div_two, ofReal_tanh, tanh_eq_sinh_div_cosh,
      zero_mul, one_mul, add_zero, zero_sub]
    ring
  have hkey : digamma (1 / 2 + I * y) - conj (digamma (1 / 2 + I * y)) =
      ((π * Real.tanh (π * y) : ℝ) : ℂ) * I := by
    rw [ofReal_mul]
    linear_combination -h1 - (π : ℂ) * hcot
  rw [sub_conj] at hkey
  have him := ofReal_injective (mul_left_injective₀ I_ne_zero hkey)
  linarith

/-- **The digamma function on the line `Re z = 1`** (DLMF 5.4.18): for real `y`,
`Im ψ(1 + i y) = -1 / (2 y) + (π / 2) coth (π y)`. At `y = 0` both sides are `0`. -/
theorem im_digamma_one_add_mul_I (y : ℝ) :
    (digamma (1 + I * y)).im = -1 / (2 * y) + π / 2 * (Real.cosh (π * y) / Real.sinh (π * y)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [digamma_one]
  have hneg : ∀ m : ℕ, I * (y : ℂ) ≠ -(m : ℂ) := fun m h ↦ hy (by simpa using congrArg im h)
  have hinv : (I * (y : ℂ))⁻¹ = ((-(1 / y) : ℝ) : ℂ) * I := by
    rw [mul_inv, inv_I]
    push_cast
    ring
  rw [add_comm, digamma_apply_add_one _ hneg, add_im, im_digamma_mul_I, hinv, im_ofReal_mul, I_im]
  ring

end Complex
