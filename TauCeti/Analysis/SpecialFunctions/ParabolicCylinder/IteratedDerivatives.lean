/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Recurrences

/-!
# Iterated derivatives of the parabolic cylinder functions

Multiplying Weber's functions `U(a, z)` and `V(a, z)` by the Gaussian factors `e^{±z²/4}` turns
the recurrences DLMF 12.8.2, 12.8.3, 12.8.6 and 12.8.7 into pure shifts of the parameter:
differentiating `e^{z²/4} U(a, z)` gives `−(a + ½) e^{z²/4} U(a + 1, z)`, and similarly for the
other three products. Iterating gives the formulas DLMF 12.8.9–12.8.12 for all complex `a` and
`z` and every `m : ℕ`:

* `(d/dz)^m (e^{z²/4} U(a, z)) = (−1)^m (½ + a)_m e^{z²/4} U(a + m, z)`;
* `(d/dz)^m (e^{−z²/4} U(a, z)) = (−1)^m e^{−z²/4} U(a − m, z)`;
* `(d/dz)^m (e^{z²/4} V(a, z)) = e^{z²/4} V(a + m, z)`;
* `(d/dz)^m (e^{−z²/4} V(a, z)) = (−1)^m (½ − a)_m e^{−z²/4} V(a − m, z)`.

The Pochhammer symbol `(s)_m` is `(ascPochhammer ℂ m).eval s`. These formulas express the
functions with parameter shifted by an integer through derivatives of one of them; they give the
complementary error function cases DLMF 12.7.6 and the Taylor expansions DLMF 12.13.1–12.13.4.

## Main results

* `TauCeti.hasDerivAt_exp_mul_parabolicCylinderU`,
  `TauCeti.hasDerivAt_exp_neg_mul_parabolicCylinderU`,
  `TauCeti.hasDerivAt_exp_mul_parabolicCylinderV`,
  `TauCeti.hasDerivAt_exp_neg_mul_parabolicCylinderV`: the first derivatives of the four
  products;
* `TauCeti.iteratedDeriv_exp_mul_parabolicCylinderU`,
  `TauCeti.iteratedDeriv_exp_neg_mul_parabolicCylinderU`,
  `TauCeti.iteratedDeriv_exp_mul_parabolicCylinderV`,
  `TauCeti.iteratedDeriv_exp_neg_mul_parabolicCylinderV`: DLMF 12.8.9–12.8.12.

## References

* NIST Digital Library of Mathematical Functions, §12.8(ii), <https://dlmf.nist.gov/12.8.ii>.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.3, pp. 326–327.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### First derivatives -/

/-- The derivative of `e^{z²/4} U(a, z)` is `−(a + ½) e^{z²/4} U(a + 1, z)`, for all complex
`a` and `z`. -/
theorem hasDerivAt_exp_mul_parabolicCylinderU (a z : ℂ) :
    HasDerivAt (fun w => exp (w ^ 2 / 4) * parabolicCylinderU a w)
      (-(a + 1 / 2) * (exp (z ^ 2 / 4) * parabolicCylinderU (a + 1) z)) z := by
  have hE : HasDerivAt (fun w => exp (w ^ 2 / 4)) (exp (z ^ 2 / 4) * (2 * z / 4)) z := by
    simpa using ((hasDerivAt_pow 2 z).div_const 4).cexp
  refine (hE.mul (differentiable_parabolicCylinderU a z).hasDerivAt).congr_deriv ?_
  rw [deriv_parabolicCylinderU]
  ring

/-- The derivative of `e^{−z²/4} U(a, z)` is `−e^{−z²/4} U(a − 1, z)`, for all complex `a`
and `z`. -/
theorem hasDerivAt_exp_neg_mul_parabolicCylinderU (a z : ℂ) :
    HasDerivAt (fun w => exp (-w ^ 2 / 4) * parabolicCylinderU a w)
      (-(exp (-z ^ 2 / 4) * parabolicCylinderU (a - 1) z)) z := by
  have hE : HasDerivAt (fun w => exp (-w ^ 2 / 4)) (exp (-z ^ 2 / 4) * (-(2 * z) / 4)) z := by
    simpa using ((hasDerivAt_pow 2 z).neg.div_const 4).cexp
  refine (hE.mul (differentiable_parabolicCylinderU a z).hasDerivAt).congr_deriv ?_
  rw [deriv_parabolicCylinderU_eq_mul_sub]
  ring

/-- The derivative of `e^{z²/4} V(a, z)` is `e^{z²/4} V(a + 1, z)`, for all complex `a` and
`z`. -/
theorem hasDerivAt_exp_mul_parabolicCylinderV (a z : ℂ) :
    HasDerivAt (fun w => exp (w ^ 2 / 4) * parabolicCylinderV a w)
      (exp (z ^ 2 / 4) * parabolicCylinderV (a + 1) z) z := by
  have hE : HasDerivAt (fun w => exp (w ^ 2 / 4)) (exp (z ^ 2 / 4) * (2 * z / 4)) z := by
    simpa using ((hasDerivAt_pow 2 z).div_const 4).cexp
  refine (hE.mul (differentiable_parabolicCylinderV a z).hasDerivAt).congr_deriv ?_
  rw [deriv_parabolicCylinderV]
  ring

/-- The derivative of `e^{−z²/4} V(a, z)` is `(a − ½) e^{−z²/4} V(a − 1, z)`, for all complex
`a` and `z`. -/
theorem hasDerivAt_exp_neg_mul_parabolicCylinderV (a z : ℂ) :
    HasDerivAt (fun w => exp (-w ^ 2 / 4) * parabolicCylinderV a w)
      ((a - 1 / 2) * (exp (-z ^ 2 / 4) * parabolicCylinderV (a - 1) z)) z := by
  have hE : HasDerivAt (fun w => exp (-w ^ 2 / 4)) (exp (-z ^ 2 / 4) * (-(2 * z) / 4)) z := by
    simpa using ((hasDerivAt_pow 2 z).neg.div_const 4).cexp
  refine (hE.mul (differentiable_parabolicCylinderV a z).hasDerivAt).congr_deriv ?_
  rw [deriv_parabolicCylinderV_eq_mul_add]
  ring

/-! ### Iterated derivatives -/

/-- **DLMF 12.8.9**: `(d/dz)^m (e^{z²/4} U(a, z)) = (−1)^m (½ + a)_m e^{z²/4} U(a + m, z)`, for
all complex `a` and `z` and every `m : ℕ`. -/
theorem iteratedDeriv_exp_mul_parabolicCylinderU (a z : ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => exp (w ^ 2 / 4) * parabolicCylinderU a w) z =
      (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 + a) * exp (z ^ 2 / 4) *
        parabolicCylinderU (a + m) z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have h : iteratedDeriv m (fun w => exp (w ^ 2 / 4) * parabolicCylinderU a w) =
        fun w => (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 + a) *
          (exp (w ^ 2 / 4) * parabolicCylinderU (a + m) w) :=
      funext fun w => by rw [ih]; ring
    rw [iteratedDeriv_succ, h,
      ((hasDerivAt_exp_mul_parabolicCylinderU (a + m) z).const_mul _).deriv,
      ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc]
    ring

/-- **DLMF 12.8.10**: `(d/dz)^m (e^{−z²/4} U(a, z)) = (−1)^m e^{−z²/4} U(a − m, z)`, for all
complex `a` and `z` and every `m : ℕ`. -/
theorem iteratedDeriv_exp_neg_mul_parabolicCylinderU (a z : ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => exp (-w ^ 2 / 4) * parabolicCylinderU a w) z =
      (-1) ^ m * exp (-z ^ 2 / 4) * parabolicCylinderU (a - m) z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have h : iteratedDeriv m (fun w => exp (-w ^ 2 / 4) * parabolicCylinderU a w) =
        fun w => (-1) ^ m * (exp (-w ^ 2 / 4) * parabolicCylinderU (a - m) w) :=
      funext fun w => by rw [ih]; ring
    rw [iteratedDeriv_succ, h,
      ((hasDerivAt_exp_neg_mul_parabolicCylinderU (a - m) z).const_mul _).deriv,
      Nat.cast_succ, ← sub_sub]
    ring

/-- **DLMF 12.8.11**: `(d/dz)^m (e^{z²/4} V(a, z)) = e^{z²/4} V(a + m, z)`, for all complex `a`
and `z` and every `m : ℕ`. -/
theorem iteratedDeriv_exp_mul_parabolicCylinderV (a z : ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => exp (w ^ 2 / 4) * parabolicCylinderV a w) z =
      exp (z ^ 2 / 4) * parabolicCylinderV (a + m) z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, funext ih, (hasDerivAt_exp_mul_parabolicCylinderV (a + m) z).deriv,
      Nat.cast_succ, ← add_assoc]

/-- **DLMF 12.8.12**: `(d/dz)^m (e^{−z²/4} V(a, z)) = (−1)^m (½ − a)_m e^{−z²/4} V(a − m, z)`,
for all complex `a` and `z` and every `m : ℕ`. -/
theorem iteratedDeriv_exp_neg_mul_parabolicCylinderV (a z : ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => exp (-w ^ 2 / 4) * parabolicCylinderV a w) z =
      (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 - a) * exp (-z ^ 2 / 4) *
        parabolicCylinderV (a - m) z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have h : iteratedDeriv m (fun w => exp (-w ^ 2 / 4) * parabolicCylinderV a w) =
        fun w => (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 - a) *
          (exp (-w ^ 2 / 4) * parabolicCylinderV (a - m) w) :=
      funext fun w => by rw [ih]; ring
    rw [iteratedDeriv_succ, h,
      ((hasDerivAt_exp_neg_mul_parabolicCylinderV (a - m) z).const_mul _).deriv,
      ascPochhammer_succ_eval, Nat.cast_succ, ← sub_sub]
    ring

end TauCeti
