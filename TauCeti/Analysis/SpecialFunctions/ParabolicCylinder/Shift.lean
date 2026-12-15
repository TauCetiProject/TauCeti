/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.IteratedDerivatives

/-!
# Taylor expansions of the parabolic cylinder functions in a shift of the argument

The functions `e^{∓w²/4} U(a, w)` and `e^{∓w²/4} V(a, w)` are entire, and their iterated
derivatives are again parabolic cylinder functions with shifted parameter (DLMF 12.8.9–12.8.12,
in `TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.IteratedDerivatives`). Their Taylor series
about `x`, evaluated at `x + y`, give the addition theorems DLMF 12.13.1–12.13.4: for all complex
`a`, `x`, `y`,

* `U(a, x + y) = e^{xy/2 + y²/4} ∑_m (−y)^m/m! · U(a − m, x)`,
* `U(a, x + y) = e^{−xy/2 − y²/4} ∑_m (−1)^m (½ + a)_m y^m/m! · U(a + m, x)`,
* `V(a, x + y) = e^{xy/2 + y²/4} ∑_m (−1)^m (½ − a)_m y^m/m! · V(a − m, x)`,
* `V(a, x + y) = e^{−xy/2 − y²/4} ∑_m y^m/m! · V(a + m, x)`,

with the rising factorial `(c)_m = (ascPochhammer ℂ m).eval c`. The factor in front is
`e^{±(x + y)²/4} e^{∓x²/4}`.

## Main results

* `TauCeti.hasSum_parabolicCylinderU_add` (DLMF 12.13.1)
* `TauCeti.hasSum_parabolicCylinderU_add_ascPochhammer` (DLMF 12.13.2)
* `TauCeti.hasSum_parabolicCylinderV_add_ascPochhammer` (DLMF 12.13.3)
* `TauCeti.hasSum_parabolicCylinderV_add` (DLMF 12.13.4)

## References

* NIST *Digital Library of Mathematical Functions*, §12.13(i), <https://dlmf.nist.gov/12.13.i>.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.3, p. 327.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ParabolicCylinder/Relations.lean` (`hasSum_parabolicCylinderU_add_sub`,
`hasSum_parabolicCylinderU_add_add`, `hasSum_parabolicCylinderV_add_sub`,
`hasSum_parabolicCylinderV_add_add`).
-/

public section

open Complex Polynomial
open scoped Nat

namespace TauCeti

/-- The Gaussian factors: `e^{(x + y)²/4} e^{−x²/4} = e^{xy/2 + y²/4}`. -/
private theorem exp_sq_div_four_mul_exp_neg (x y : ℂ) :
    exp ((x + y) ^ 2 / 4) * exp (-x ^ 2 / 4) = exp (x * y / 2 + y ^ 2 / 4) := by
  rw [← exp_add]
  congr 1
  ring

/-- `e^{−(x + y)²/4} e^{x²/4} = e^{−(xy/2 + y²/4)}`. -/
private theorem exp_neg_sq_div_four_mul_exp (x y : ℂ) :
    exp (-(x + y) ^ 2 / 4) * exp (x ^ 2 / 4) = exp (-(x * y / 2 + y ^ 2 / 4)) := by
  rw [← exp_add]
  congr 1
  ring

/-- `e^{±w²/4} e^{∓w²/4} = 1`. -/
private theorem exp_sq_div_four_mul_exp_neg_sq_div_four (w : ℂ) :
    exp (w ^ 2 / 4) * exp (-w ^ 2 / 4) = 1 := by
  rw [← exp_add, show w ^ 2 / 4 + -w ^ 2 / 4 = 0 by ring, exp_zero]

/-- **The addition theorem DLMF 12.13.1**: for all complex `a`, `x`, `y`,
`U(a, x + y) = e^{xy/2 + y²/4} ∑_m (−y)^m/m! · U(a − m, x)`. -/
theorem hasSum_parabolicCylinderU_add (a x y : ℂ) :
    HasSum (fun m : ℕ => exp (x * y / 2 + y ^ 2 / 4) * ((-y) ^ m / m !) *
      parabolicCylinderU (a - m) x) (parabolicCylinderU a (x + y)) := by
  have hf : Differentiable ℂ fun w => exp (-w ^ 2 / 4) * parabolicCylinderU a w :=
    fun w => (hasDerivAt_exp_neg_mul_parabolicCylinderU a w).differentiableAt
  have h := (Complex.hasSum_taylorSeries_of_entire hf x (x + y)).mul_left (exp ((x + y) ^ 2 / 4))
  simp only [smul_eq_mul, add_sub_cancel_left, iteratedDeriv_exp_neg_mul_parabolicCylinderU] at h
  rw [← mul_assoc, exp_sq_div_four_mul_exp_neg_sq_div_four, one_mul] at h
  refine h.congr_fun fun m => ?_
  rw [← exp_sq_div_four_mul_exp_neg, neg_pow]
  ring

/-- **The addition theorem DLMF 12.13.2**: for all complex `a`, `x`, `y`,
`U(a, x + y) = e^{−xy/2 − y²/4} ∑_m (−1)^m (½ + a)_m y^m/m! · U(a + m, x)`. -/
theorem hasSum_parabolicCylinderU_add_ascPochhammer (a x y : ℂ) :
    HasSum (fun m : ℕ => exp (-(x * y / 2 + y ^ 2 / 4)) *
      ((-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 + a) * y ^ m / m !) *
        parabolicCylinderU (a + m) x) (parabolicCylinderU a (x + y)) := by
  have hf : Differentiable ℂ fun w => exp (w ^ 2 / 4) * parabolicCylinderU a w :=
    fun w => (hasDerivAt_exp_mul_parabolicCylinderU a w).differentiableAt
  have h := (Complex.hasSum_taylorSeries_of_entire hf x (x + y)).mul_left (exp (-(x + y) ^ 2 / 4))
  simp only [smul_eq_mul, add_sub_cancel_left, iteratedDeriv_exp_mul_parabolicCylinderU] at h
  rw [← mul_assoc, mul_comm (exp _), exp_sq_div_four_mul_exp_neg_sq_div_four, one_mul] at h
  refine h.congr_fun fun m => ?_
  rw [← exp_neg_sq_div_four_mul_exp]
  ring

/-- **The addition theorem DLMF 12.13.3**: for all complex `a`, `x`, `y`,
`V(a, x + y) = e^{xy/2 + y²/4} ∑_m (−1)^m (½ − a)_m y^m/m! · V(a − m, x)`. -/
theorem hasSum_parabolicCylinderV_add_ascPochhammer (a x y : ℂ) :
    HasSum (fun m : ℕ => exp (x * y / 2 + y ^ 2 / 4) *
      ((-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2 - a) * y ^ m / m !) *
        parabolicCylinderV (a - m) x) (parabolicCylinderV a (x + y)) := by
  have hf : Differentiable ℂ fun w => exp (-w ^ 2 / 4) * parabolicCylinderV a w :=
    fun w => (hasDerivAt_exp_neg_mul_parabolicCylinderV a w).differentiableAt
  have h := (Complex.hasSum_taylorSeries_of_entire hf x (x + y)).mul_left (exp ((x + y) ^ 2 / 4))
  simp only [smul_eq_mul, add_sub_cancel_left, iteratedDeriv_exp_neg_mul_parabolicCylinderV] at h
  rw [← mul_assoc, exp_sq_div_four_mul_exp_neg_sq_div_four, one_mul] at h
  refine h.congr_fun fun m => ?_
  rw [← exp_sq_div_four_mul_exp_neg]
  ring

/-- **The addition theorem DLMF 12.13.4**: for all complex `a`, `x`, `y`,
`V(a, x + y) = e^{−xy/2 − y²/4} ∑_m y^m/m! · V(a + m, x)`. -/
theorem hasSum_parabolicCylinderV_add (a x y : ℂ) :
    HasSum (fun m : ℕ => exp (-(x * y / 2 + y ^ 2 / 4)) * (y ^ m / m !) *
      parabolicCylinderV (a + m) x) (parabolicCylinderV a (x + y)) := by
  have hf : Differentiable ℂ fun w => exp (w ^ 2 / 4) * parabolicCylinderV a w :=
    fun w => (hasDerivAt_exp_mul_parabolicCylinderV a w).differentiableAt
  have h := (Complex.hasSum_taylorSeries_of_entire hf x (x + y)).mul_left (exp (-(x + y) ^ 2 / 4))
  simp only [smul_eq_mul, add_sub_cancel_left, iteratedDeriv_exp_mul_parabolicCylinderV] at h
  rw [← mul_assoc, mul_comm (exp _), exp_sq_div_four_mul_exp_neg_sq_div_four, one_mul] at h
  refine h.congr_fun fun m => ?_
  rw [← exp_neg_sq_div_four_mul_exp]
  ring

end TauCeti
