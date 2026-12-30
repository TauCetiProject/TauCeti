/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Reverse
public import TauCeti.Algebra.Ring.QPochhammer.Basic

import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Polynomial reflection, degree bounds and derivatives of `q`-Pochhammer products

For scalars `x, q` in a commutative ring `A`, the polynomial `q`-Pochhammer product
`TauCeti.qPochhammer (C x * X) (C q) s = ∏ l ∈ range s, (1 - C (x * q ^ l) * X)` has degree
at most `s` and degree-`s` reflection `∏ l ∈ range s, (X - C (x * q ^ l))`. At the root `X = 1`
of its first factor, the derivative of `(X; q)_{n + 1}` is `-(q; q)_n`. The constant and linear
coefficients of the product are `1` and `-x ∑ l ∈ range s, q ^ l` respectively.

## Main results

* `Polynomial.reflect_qPochhammer`: the degree-`s` reflection of `qPochhammer (C x * X) (C q) s`
  is `∏ l ∈ range s, (X - C (x * q ^ l))`.
* `Polynomial.natDegree_qPochhammer_le`: `natDegree (qPochhammer (C x * X) (C q) s) ≤ s`.
* `Polynomial.derivative_qPochhammer_X_succ_eval_one`: the derivative of
  `qPochhammer X (C q) (n + 1)` at `1` is `-qPochhammer q q n`.
* `Polynomial.coeff_zero_qPochhammer_C_mul_X` and `Polynomial.coeff_one_qPochhammer_C_mul_X`:
  the constant and linear coefficients of `qPochhammer (C x * X) (C q) s`.
-/

public section

namespace Polynomial

open Finset TauCeti

/-- The degree-`s` reflection of the `q`-Pochhammer polynomial
`TauCeti.qPochhammer (C x * X) (C q) s` is `∏ l ∈ range s, (X - C (x * q ^ l))`. -/
theorem reflect_qPochhammer {A : Type*} [CommRing A] (x q : A) (s : ℕ) :
    (qPochhammer (C x * X) (C q) s).reflect s = ∏ l ∈ range s, (X - C (x * q ^ l)) := by
  apply (Function.Involutive.injective (f := reflect s) fun _ ↦ reflect_reflect)
  rw [reflect_reflect, qPochhammer_def]
  have href := reflect_prod (range s) (fun l ↦ X - C (x * q ^ l)) (fun _ ↦ 1)
    (fun _ _ ↦ natDegree_X_sub_C_le _)
  rw [sum_const_nat (fun _ _ ↦ rfl), card_range, mul_one] at href
  rw [href]
  refine prod_congr rfl fun l _ ↦ ?_
  rw [reflect_sub, reflect_one_X, reflect_C, pow_one, C_mul, map_pow]
  ring

/-- The polynomial `TauCeti.qPochhammer (C x * X) (C q) s` has degree at most `s`. -/
theorem natDegree_qPochhammer_le {A : Type*} [CommRing A] (x q : A) (s : ℕ) :
    (qPochhammer (C x * X) (C q) s).natDegree ≤ s := by
  rw [← reflect_reflect (N := s) (p := qPochhammer (C x * X) (C q) s), reflect_qPochhammer]
  exact natDegree_reflect_le_of_natDegree_le <|
    (natDegree_prod_le _ _).trans <|
      (sum_le_card_nsmul _ _ 1 fun _ _ ↦ natDegree_X_sub_C_le _).trans (by simp)

/-- The derivative of the polynomial `(X; q)_{n + 1} = (1 - X) (X q; q)_n` at the root `X = 1` of
its first factor is `-(q; q)_n`. -/
@[simp]
theorem derivative_qPochhammer_X_succ_eval_one {A : Type*} [CommRing A] (q : A) (n : ℕ) :
    (derivative (qPochhammer X (C q) (n + 1))).eval 1 = -qPochhammer q q n := by
  rw [qPochhammer_succ', derivative_mul]
  simp

/-- The constant coefficient of the polynomial `q`-Pochhammer product is one. -/
@[simp]
theorem coeff_zero_qPochhammer_C_mul_X {A : Type*} [CommRing A] (x q : A) (s : ℕ) :
    (qPochhammer (C x * X) (C q) s).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [eval_qPochhammer, qPochhammer_zero_left]

/-- The linear coefficient of `(x X; q)_s` is minus `x` times the sum of the first `s`
powers of `q`. -/
theorem coeff_one_qPochhammer_C_mul_X {A : Type*} [CommRing A] (x q : A) (s : ℕ) :
    (qPochhammer (C x * X) (C q) s).coeff 1 = -(x * ∑ l ∈ range s, q ^ l) := by
  have hfactor (l : ℕ) : C x * X * C q ^ l = C (x * q ^ l) * X := by
    rw [← map_pow, C_mul]
    ac_rfl
  rw [qPochhammer_def, coeff_one_prod]
  simp only [hfactor, coeff_sub, coeff_C_mul_X]
  simp [coeff_one, sum_neg_distrib, mul_sum]

end Polynomial
