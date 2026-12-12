/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Recurrences

/-!
# Iterated derivatives of the parabolic cylinder functions

Multiplying Weber's functions `U(a, z)` and `V(a, z)` by the Gaussian factors `e^{±z²/4}` turns
the first-order recurrences DLMF 12.8.2, 12.8.3, 12.8.6 and 12.8.7 into pure shifts of the
parameter, and iterating them gives DLMF 12.8.9–12.8.12: for `m : ℕ` and all complex `a`, `z`,

* `(d/dz)^m (e^{z²/4} U(a, z)) = (−1)^m (½ + a)_m e^{z²/4} U(a + m, z)`;
* `(d/dz)^m (e^{−z²/4} U(a, z)) = (−1)^m e^{−z²/4} U(a − m, z)`;
* `(d/dz)^m (e^{z²/4} V(a, z)) = e^{z²/4} V(a + m, z)`;
* `(d/dz)^m (e^{−z²/4} V(a, z)) = (−1)^m (½ − a)_m e^{−z²/4} V(a − m, z)`,

where `(x)_m` is the rising factorial `(ascPochhammer ℂ m).eval x` and the iterated derivative is
Mathlib's `iteratedDeriv`.

## Main results

* `TauCeti.hasDerivAt_exp_mul_parabolicCylinderU`,
  `TauCeti.hasDerivAt_exp_neg_mul_parabolicCylinderU`,
  `TauCeti.hasDerivAt_exp_mul_parabolicCylinderV`,
  `TauCeti.hasDerivAt_exp_neg_mul_parabolicCylinderV`: the case `m = 1`, as `HasDerivAt`;
* `TauCeti.iteratedDeriv_exp_mul_parabolicCylinderU` (DLMF 12.8.9),
  `TauCeti.iteratedDeriv_exp_neg_mul_parabolicCylinderU` (DLMF 12.8.10),
  `TauCeti.iteratedDeriv_exp_mul_parabolicCylinderV` (DLMF 12.8.11),
  `TauCeti.iteratedDeriv_exp_neg_mul_parabolicCylinderV` (DLMF 12.8.12).

The statements and their structure follow B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/ParabolicCylinder/ElementaryProperties.lean`
(`iteratedDeriv_exp_mul_parabolicCylinderU`, `iteratedDeriv_exp_neg_mul_parabolicCylinderU`,
`iteratedDeriv_exp_mul_parabolicCylinderV`, `iteratedDeriv_exp_neg_mul_parabolicCylinderV`);
here the induction is the derivative tower `TauCeti.iteratedDeriv_eq_of_derivative_tower`.

## References

* NIST Digital Library of Mathematical Functions, §12.8(ii), <https://dlmf.nist.gov/12.8.ii>.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.3, pp. 326–327.
-/

public section

open Complex Polynomial

namespace TauCeti

/-! ### First derivatives -/

/-- DLMF 12.8.9 at `m = 1`: `(e^{z²/4} U(a, z))′ = −(a + ½) e^{z²/4} U(a + 1, z)`. -/
theorem hasDerivAt_exp_mul_parabolicCylinderU (a z : ℂ) :
    HasDerivAt (fun w => exp (w ^ 2 / 4) * parabolicCylinderU a w)
      (-(a + 1 / 2) * (exp (z ^ 2 / 4) * parabolicCylinderU (a + 1) z)) z := by
  refine (((hasDerivAt_pow 2 z).div_const 4).cexp.mul
    (differentiable_parabolicCylinderU a z).hasDerivAt).congr_deriv ?_
  rw [deriv_parabolicCylinderU]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- DLMF 12.8.10 at `m = 1`: `(e^{−z²/4} U(a, z))′ = −e^{−z²/4} U(a − 1, z)`. -/
theorem hasDerivAt_exp_neg_mul_parabolicCylinderU (a z : ℂ) :
    HasDerivAt (fun w => exp (-w ^ 2 / 4) * parabolicCylinderU a w)
      (-(exp (-z ^ 2 / 4) * parabolicCylinderU (a - 1) z)) z := by
  refine (((hasDerivAt_pow 2 z).fun_neg.div_const 4).cexp.mul
    (differentiable_parabolicCylinderU a z).hasDerivAt).congr_deriv ?_
  rw [deriv_parabolicCylinderU_eq_mul_sub]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- DLMF 12.8.11 at `m = 1`: `(e^{z²/4} V(a, z))′ = e^{z²/4} V(a + 1, z)`. -/
theorem hasDerivAt_exp_mul_parabolicCylinderV (a z : ℂ) :
    HasDerivAt (fun w => exp (w ^ 2 / 4) * parabolicCylinderV a w)
      (exp (z ^ 2 / 4) * parabolicCylinderV (a + 1) z) z := by
  refine (((hasDerivAt_pow 2 z).div_const 4).cexp.mul
    (differentiable_parabolicCylinderV a z).hasDerivAt).congr_deriv ?_
  rw [deriv_parabolicCylinderV]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- DLMF 12.8.12 at `m = 1`: `(e^{−z²/4} V(a, z))′ = (a − ½) e^{−z²/4} V(a − 1, z)`. -/
theorem hasDerivAt_exp_neg_mul_parabolicCylinderV (a z : ℂ) :
    HasDerivAt (fun w => exp (-w ^ 2 / 4) * parabolicCylinderV a w)
      ((a - 1 / 2) * (exp (-z ^ 2 / 4) * parabolicCylinderV (a - 1) z)) z := by
  refine (((hasDerivAt_pow 2 z).fun_neg.div_const 4).cexp.mul
    (differentiable_parabolicCylinderV a z).hasDerivAt).congr_deriv ?_
  rw [deriv_parabolicCylinderV_eq_mul_add]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-! ### Iterated derivatives -/

/-- **DLMF 12.8.9**: `(d/dz)^m (e^{z²/4} U(a, z)) = (−1)^m (½ + a)_m e^{z²/4} U(a + m, z)` for
`m : ℕ` and all complex `a`, `z`. -/
theorem iteratedDeriv_exp_mul_parabolicCylinderU (a z : ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => exp (w ^ 2 / 4) * parabolicCylinderU a w) z =
      (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 + a) * exp (z ^ 2 / 4) *
        parabolicCylinderU (a + m) z := by
  have h := iteratedDeriv_eq_of_derivative_tower (F := fun k w => (-1) ^ k *
    (ascPochhammer ℂ k).eval (1 / 2 + a) * (exp (w ^ 2 / 4) * parabolicCylinderU (a + k) w))
    (fun k w => by
      simp only [Nat.cast_succ, ← add_assoc, ascPochhammer_succ_eval, pow_succ (-1 : ℂ)]
      exact ((hasDerivAt_exp_mul_parabolicCylinderU (a + k) w).const_mul _).congr_deriv
        (by ring)) m
  simp only [pow_zero, ascPochhammer_zero, eval_one, one_mul, Nat.cast_zero, add_zero] at h
  rw [h, mul_assoc]

/-- **DLMF 12.8.10**: `(d/dz)^m (e^{−z²/4} U(a, z)) = (−1)^m e^{−z²/4} U(a − m, z)` for `m : ℕ`
and all complex `a`, `z`. -/
theorem iteratedDeriv_exp_neg_mul_parabolicCylinderU (a z : ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => exp (-w ^ 2 / 4) * parabolicCylinderU a w) z =
      (-1) ^ m * exp (-z ^ 2 / 4) * parabolicCylinderU (a - m) z := by
  have h := iteratedDeriv_eq_of_derivative_tower (F := fun k w => (-1) ^ k *
    (exp (-w ^ 2 / 4) * parabolicCylinderU (a - k) w))
    (fun k w => by
      simp only [Nat.cast_succ, ← sub_sub, pow_succ (-1 : ℂ)]
      exact ((hasDerivAt_exp_neg_mul_parabolicCylinderU (a - k) w).const_mul _).congr_deriv
        (by ring)) m
  simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero] at h
  rw [h, mul_assoc]

/-- **DLMF 12.8.11**: `(d/dz)^m (e^{z²/4} V(a, z)) = e^{z²/4} V(a + m, z)` for `m : ℕ` and all
complex `a`, `z`. -/
theorem iteratedDeriv_exp_mul_parabolicCylinderV (a z : ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => exp (w ^ 2 / 4) * parabolicCylinderV a w) z =
      exp (z ^ 2 / 4) * parabolicCylinderV (a + m) z := by
  have h := iteratedDeriv_eq_of_derivative_tower
    (F := fun k w => exp (w ^ 2 / 4) * parabolicCylinderV (a + k) w)
    (fun k w => by
      simp only [Nat.cast_succ, ← add_assoc]
      exact hasDerivAt_exp_mul_parabolicCylinderV (a + k) w) m
  simp only [Nat.cast_zero, add_zero] at h
  rw [h]

/-- **DLMF 12.8.12**: `(d/dz)^m (e^{−z²/4} V(a, z)) = (−1)^m (½ − a)_m e^{−z²/4} V(a − m, z)` for
`m : ℕ` and all complex `a`, `z`. -/
theorem iteratedDeriv_exp_neg_mul_parabolicCylinderV (a z : ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => exp (-w ^ 2 / 4) * parabolicCylinderV a w) z =
      (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 - a) * exp (-z ^ 2 / 4) *
        parabolicCylinderV (a - m) z := by
  have h := iteratedDeriv_eq_of_derivative_tower (F := fun k w => (-1) ^ k *
    (ascPochhammer ℂ k).eval (1 / 2 - a) * (exp (-w ^ 2 / 4) * parabolicCylinderV (a - k) w))
    (fun k w => by
      simp only [Nat.cast_succ, ← sub_sub, ascPochhammer_succ_eval, pow_succ (-1 : ℂ)]
      exact ((hasDerivAt_exp_neg_mul_parabolicCylinderV (a - k) w).const_mul _).congr_deriv
        (by ring)) m
  simp only [pow_zero, ascPochhammer_zero, eval_one, one_mul, Nat.cast_zero, sub_zero] at h
  rw [h, mul_assoc]

end TauCeti
