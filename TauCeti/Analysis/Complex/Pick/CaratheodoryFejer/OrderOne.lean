/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.CaratheodoryFejer.Basic
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# The Carathéodory–Fejér problem for a value and a derivative

For two Taylor coefficients `c 0`, `c 1`, the Carathéodory–Fejér criterion is the inequality
`‖c 1‖ ≤ 1 - ‖c 0‖ ^ 2`. So a Schur function with `f 0 = a` and `deriv f 0 = b` exists exactly when
`‖b‖ ≤ 1 - ‖a‖ ^ 2`, the derivative form of the Schwarz–Pick lemma at the origin together with its
converse, and there is at most one exactly when this inequality is not strict.

## Main statements

* `TauCeti.posSemidef_one_sub_coeffToeplitz_one_iff`,
  `TauCeti.posDef_one_sub_coeffToeplitz_one_iff`: the criterion at order one and its strict form.
* `TauCeti.exists_isSchurFunction_apply_zero_deriv_iff`: which values and derivatives at `0` occur
  for a Schur function.
* `TauCeti.apply_zero_deriv_interpolant_unique_iff`: when a value and a derivative at `0` determine
  a Schur function.
-/

public section

open Matrix Metric Set
open scoped ComplexOrder Nat

namespace TauCeti

/-- The diagonal entries and the norm of the off-diagonal entry of `1 - Tᴴ * T` for the lower
triangular Toeplitz matrix `T` of two numbers. -/
private lemma one_sub_coeffToeplitz_one_apply (c : ℕ → ℂ) :
    let H := 1 - (coeffToeplitz c 1)ᴴ * coeffToeplitz c 1
    H 0 0 = ((1 - ‖c 0‖ ^ 2 - ‖c 1‖ ^ 2 : ℝ) : ℂ) ∧ H 1 1 = ((1 - ‖c 0‖ ^ 2 : ℝ) : ℂ) ∧
      ‖H 0 1‖ = ‖c 1‖ * ‖c 0‖ := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_mul', sub_sub]

/-- **The Carathéodory–Fejér criterion at order one.** For the lower triangular Toeplitz matrix `T`
of `c 0`, `c 1`, the matrix `1 - Tᴴ * T` is positive semidefinite if and only if
`‖c 1‖ ≤ 1 - ‖c 0‖ ^ 2`. -/
theorem posSemidef_one_sub_coeffToeplitz_one_iff (c : ℕ → ℂ) :
    (1 - (coeffToeplitz c 1)ᴴ * coeffToeplitz c 1).PosSemidef ↔ ‖c 1‖ ≤ 1 - ‖c 0‖ ^ 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := one_sub_coeffToeplitz_one_apply c
  rw [(isHermitian_one.sub (isHermitian_conjTranspose_mul_self _)).posSemidef_fin_two_iff, h₀, h₁,
    h₂, RCLike.re_to_complex, RCLike.re_to_complex, Complex.ofReal_re, Complex.ofReal_re]
  have hc₁ := norm_nonneg (c 1)
  refine ⟨fun ⟨_, h, hd⟩ ↦ abs_le_of_sq_le_sq' (by linear_combination hd) h |>.2,
    fun h ↦ ⟨?_, hc₁.trans h, ?_⟩⟩
  · nlinarith [sq_nonneg ‖c 0‖]
  · nlinarith

/-- For the lower triangular Toeplitz matrix `T` of `c 0`, `c 1`, the matrix `1 - Tᴴ * T` is
positive definite if and only if `‖c 1‖ < 1 - ‖c 0‖ ^ 2`. -/
theorem posDef_one_sub_coeffToeplitz_one_iff (c : ℕ → ℂ) :
    (1 - (coeffToeplitz c 1)ᴴ * coeffToeplitz c 1).PosDef ↔ ‖c 1‖ < 1 - ‖c 0‖ ^ 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := one_sub_coeffToeplitz_one_apply c
  rw [(isHermitian_one.sub (isHermitian_conjTranspose_mul_self _)).posDef_fin_two_iff, h₀, h₁,
    h₂, RCLike.re_to_complex, RCLike.re_to_complex, Complex.ofReal_re, Complex.ofReal_re]
  have hc₁ := norm_nonneg (c 1)
  refine ⟨fun ⟨h, hd⟩ ↦ abs_lt_of_sq_lt_sq' (by linear_combination hd)
    (by linarith [sq_nonneg ‖c 1‖]) |>.2, fun h ↦ ⟨?_, ?_⟩⟩
  · nlinarith [sq_nonneg ‖c 0‖]
  · nlinarith

/-- Prescribing the Taylor coefficients of order at most one at `0` prescribes the value and the
derivative there. -/
private lemma forall_le_one_iteratedDeriv_div_iff {f : ℂ → ℂ} {c : ℕ → ℂ} :
    (∀ k ≤ 1, iteratedDeriv k f 0 / k ! = c k) ↔ f 0 = c 0 ∧ deriv f 0 = c 1 := by
  simp [Nat.le_one_iff_eq_zero_or_eq_one]

/-- There is a Schur function `f` with `f 0 = a` and `deriv f 0 = b` if and only if
`‖b‖ ≤ 1 - ‖a‖ ^ 2`. -/
theorem exists_isSchurFunction_apply_zero_deriv_iff (a b : ℂ) :
    (∃ f, IsSchurFunction f ∧ f 0 = a ∧ deriv f 0 = b) ↔ ‖b‖ ≤ 1 - ‖a‖ ^ 2 := by
  have h := exists_isSchurFunction_taylorCoeff_iff (fun k ↦ if k = 0 then a else b) 1
  rw [posSemidef_one_sub_coeffToeplitz_one_iff] at h
  simpa only [forall_le_one_iteratedDeriv_div_iff, ↓reduceIte, one_ne_zero] using h

/-- Any two Schur functions with value `a` and derivative `b` at `0` agree on the open unit disc if
and only if `1 - ‖a‖ ^ 2 ≤ ‖b‖`. When `1 - ‖a‖ ^ 2 < ‖b‖` there is no such function. -/
theorem apply_zero_deriv_interpolant_unique_iff (a b : ℂ) :
    (∀ f g, IsSchurFunction f → IsSchurFunction g → f 0 = a → deriv f 0 = b → g 0 = a →
      deriv g 0 = b → EqOn f g (ball 0 1)) ↔ 1 - ‖a‖ ^ 2 ≤ ‖b‖ := by
  have h := taylorCoeff_interpolant_unique_iff_not_posDef (fun k ↦ if k = 0 then a else b) 1
  rw [posDef_one_sub_coeffToeplitz_one_iff, not_lt] at h
  simpa only [forall_le_one_iteratedDeriv_div_iff, ↓reduceIte, one_ne_zero, and_imp] using h

end TauCeti
