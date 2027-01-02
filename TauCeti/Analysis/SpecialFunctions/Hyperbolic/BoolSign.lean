/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import TauCeti.Data.Bool.Sign
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic identities for Boolean signs

For a Boolean sign `boolSign b ∈ {-1, 1}` and a real field `a`, the exponential weight
`exp (boolSign b * a)` factors as `2 * cosh a * ((1 + boolSign b * tanh a) / 2)`
(`TauCeti.exp_boolSign_mul_eq`), separating the single-spin partition function `2 * cosh a` from
the strictly positive Bernoulli probability `(1 + boolSign b * tanh a) / 2`
(`TauCeti.one_add_boolSign_mul_tanh_div_two_pos`).

## Main results

* `TauCeti.exp_boolSign_mul_eq`:
  `exp (boolSign b * a) = 2 * cosh a * ((1 + boolSign b * tanh a) / 2)`.
* `TauCeti.one_add_boolSign_mul_tanh_div_two_pos`:
  `0 < (1 + boolSign b * tanh a) / 2`.
-/

public section

open Real

namespace TauCeti

/-- For a Boolean sign `±1` and a real field `a`, the exponential weight `exp (boolSign b * a)`
factors into the partition function `2 * cosh a` times the single-spin probability
`(1 + boolSign b * tanh a) / 2`. -/
theorem exp_boolSign_mul_eq (b : Bool) (a : ℝ) :
    exp (boolSign b * a) = 2 * cosh a * ((1 + boolSign b * tanh a) / 2) := by
  have hc : cosh a ≠ 0 := (cosh_pos a).ne'
  cases b
  · simp only [boolSign_false, one_mul, one_add_tanh]
    field_simp
  · simp only [boolSign_true, neg_one_mul, ← sub_eq_add_neg, one_sub_tanh]
    field_simp

/-- The single-spin hyperbolic-tangent probability `(1 + boolSign b * tanh a) / 2` is strictly
positive for every bit `b` and real field `a`. -/
theorem one_add_boolSign_mul_tanh_div_two_pos (b : Bool) (a : ℝ) :
    0 < (1 + boolSign b * tanh a) / 2 := by
  have h1 := neg_one_lt_tanh a
  have h2 := tanh_lt_one a
  cases b <;> simp only [boolSign_false, boolSign_true] <;> linarith

end TauCeti
