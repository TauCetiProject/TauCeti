/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.RealSolutions
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Maclaurin

/-!
# Kummer forms of the solutions of the oscillatory Weber equation

The oscillatory Weber equation `w'' + (x²/4 − a) w = 0` (DLMF 12.2.3) has the even and odd
solutions

`w₁(a, x) = u₁(−ia, e^{iπ/4} x)`, `w₂(a, x) = e^{−iπ/4} u₂(−ia, e^{iπ/4} x)`,

where `u₁`, `u₂` are the even and odd solutions of Weber's equation
(`TauCeti.parabolicCylinderEven`, `TauCeti.parabolicCylinderOdd`). Write
`𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z` for Olver's regularized Kummer function. Since
`(e^{iπ/4} x)² = i x²`, the definitions of `u₁` and `u₂` become

`w₁(a, x) = e^{−ix²/4} Γ(½) 𝐌(¼ − ia/2, ½, ix²/2) = e^{ix²/4} Γ(½) 𝐌(¼ + ia/2, ½, −ix²/2)`,
`w₂(a, x) = x e^{−ix²/4} Γ(3/2) 𝐌(¾ − ia/2, 3/2, ix²/2)
          = x e^{ix²/4} Γ(3/2) 𝐌(¾ + ia/2, 3/2, −ix²/2)`

(DLMF 12.14.15–12.14.16), the second form of each being Kummer's transformation of the first.
These hold for all complex `a` and `x`. For real `a` and `x` the solutions `w₁` and `w₂` are real,
and `W(a, x) = W(a, 0) w₁(a, x) + W′(a, 0) w₂(a, x)`.

## Main results

* `TauCeti.parabolicCylinderEven_exp_pi_mul_I_div_four_mul`,
  `TauCeti.parabolicCylinderEven_exp_pi_mul_I_div_four_mul_eq_exp_mul`: the two Kummer forms of
  `w₁` (DLMF 12.14.15).
* `TauCeti.exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd`,
  `TauCeti.exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd_eq_exp_mul`: the two Kummer forms of
  `w₂` (DLMF 12.14.16).
* `Real.ofReal_re_parabolicCylinderEven_exp_pi_mul_I_div_four_mul`,
  `Real.ofReal_re_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd`: `w₁(a, x)` and `w₂(a, x)`
  are real for real `a` and `x`.
* `Real.ofReal_parabolicCylinderW_eq_regularizedHGFun`: the Kummer form of `W(a, x)`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.14(vii)](https://dlmf.nist.gov/12.14.vii).
-/

public section

noncomputable section

open Complex

open scoped Real

namespace TauCeti

/-- `(e^{iπ/4} z)² = i z²`. -/
private theorem exp_pi_mul_I_div_four_mul_sq (z : ℂ) :
    (cexp (π * I / 4) * z) ^ 2 = I * z ^ 2 := by
  rw [mul_pow, ← Complex.exp_natCast_mul,
    show ((2 : ℕ) : ℂ) * (π * I / 4) = π / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]

/-- `e^{−iπ/4} e^{iπ/4} = 1`. -/
private theorem exp_neg_pi_mul_I_div_four_mul_exp :
    cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- **The Kummer form of the even solution of the oscillatory Weber equation** (DLMF 12.14.15):
`u₁(−ia, e^{iπ/4} z) = e^{−iz²/4} Γ(½) 𝐌(¼ − ia/2, ½, iz²/2)`. -/
theorem parabolicCylinderEven_exp_pi_mul_I_div_four_mul (a z : ℂ) :
    parabolicCylinderEven (-(I * a)) (cexp (π * I / 4) * z) = cexp (-(I * z ^ 2 / 4)) *
      (Gamma (1 / 2) * regularizedHGFun {1 / 4 - I * a / 2} {1 / 2} (I * z ^ 2 / 2)) := by
  rw [parabolicCylinderEven_def, exp_pi_mul_I_div_four_mul_sq,
    show -(I * a) / 2 + 1 / 4 = 1 / 4 - I * a / 2 by ring, neg_div]

/-- **The second Kummer form of the even solution of the oscillatory Weber equation**
(DLMF 12.14.15): `u₁(−ia, e^{iπ/4} z) = e^{iz²/4} Γ(½) 𝐌(¼ + ia/2, ½, −iz²/2)`. -/
theorem parabolicCylinderEven_exp_pi_mul_I_div_four_mul_eq_exp_mul (a z : ℂ) :
    parabolicCylinderEven (-(I * a)) (cexp (π * I / 4) * z) = cexp (I * z ^ 2 / 4) *
      (Gamma (1 / 2) * regularizedHGFun {1 / 4 + I * a / 2} {1 / 2} (-(I * z ^ 2 / 2))) := by
  rw [parabolicCylinderEven_eq_exp_mul, exp_pi_mul_I_div_four_mul_sq,
    show 1 / 4 - -(I * a) / 2 = 1 / 4 + I * a / 2 by ring]

/-- **The Kummer form of the odd solution of the oscillatory Weber equation** (DLMF 12.14.16):
`e^{−iπ/4} u₂(−ia, e^{iπ/4} z) = z e^{−iz²/4} Γ(3/2) 𝐌(¾ − ia/2, 3/2, iz²/2)`. -/
theorem exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd (a z : ℂ) :
    cexp (-(π * I / 4)) * parabolicCylinderOdd (-(I * a)) (cexp (π * I / 4) * z) =
      z * cexp (-(I * z ^ 2 / 4)) *
        (Gamma (3 / 2) * regularizedHGFun {3 / 4 - I * a / 2} {3 / 2} (I * z ^ 2 / 2)) := by
  rw [parabolicCylinderOdd_def, exp_pi_mul_I_div_four_mul_sq,
    show -(I * a) / 2 + 3 / 4 = 3 / 4 - I * a / 2 by ring, neg_div]
  simp only [← mul_assoc, exp_neg_pi_mul_I_div_four_mul_exp, one_mul]

/-- **The second Kummer form of the odd solution of the oscillatory Weber equation**
(DLMF 12.14.16): `e^{−iπ/4} u₂(−ia, e^{iπ/4} z) = z e^{iz²/4} Γ(3/2) 𝐌(¾ + ia/2, 3/2, −iz²/2)`. -/
theorem exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd_eq_exp_mul (a z : ℂ) :
    cexp (-(π * I / 4)) * parabolicCylinderOdd (-(I * a)) (cexp (π * I / 4) * z) =
      z * cexp (I * z ^ 2 / 4) *
        (Gamma (3 / 2) * regularizedHGFun {3 / 4 + I * a / 2} {3 / 2} (-(I * z ^ 2 / 2))) := by
  rw [parabolicCylinderOdd_eq_exp_mul, exp_pi_mul_I_div_four_mul_sq,
    show 3 / 4 - -(I * a) / 2 = 3 / 4 + I * a / 2 by ring]
  simp only [← mul_assoc, exp_neg_pi_mul_I_div_four_mul_exp, one_mul]

end TauCeti

namespace Real

open TauCeti

/-- The even solution `u₁(−ia, e^{iπ/4} x)` of the oscillatory Weber equation is real for real `a`
and `x`. -/
theorem ofReal_re_parabolicCylinderEven_exp_pi_mul_I_div_four_mul (a x : ℝ) :
    ((parabolicCylinderEven (-(I * a)) (cexp (π * I / 4) * x)).re : ℂ) =
      parabolicCylinderEven (-(I * a)) (cexp (π * I / 4) * x) := by
  refine (Complex.hasSum_ofReal.2
    (hasSum_re_parabolicCylinderEven_exp_pi_mul_I_div_four_mul a x)).unique ?_
  simpa using hasSum_parabolicCylinderEven_exp_pi_mul_I_div_four_mul a x

/-- The odd solution `e^{−iπ/4} u₂(−ia, e^{iπ/4} x)` of the oscillatory Weber equation is real for
real `a` and `x`. -/
theorem ofReal_re_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd (a x : ℝ) :
    ((cexp (-(π * I / 4)) * parabolicCylinderOdd (-(I * a)) (cexp (π * I / 4) * x)).re : ℂ) =
      cexp (-(π * I / 4)) * parabolicCylinderOdd (-(I * a)) (cexp (π * I / 4) * x) := by
  refine (Complex.hasSum_ofReal.2
    (hasSum_re_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd a x)).unique ?_
  simpa using hasSum_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd a x

/-- **The Kummer form of `W(a, x)`** (DLMF 12.14.8 with 12.14.15–12.14.16), for real `a` and `x`:
`W(a, x) = e^{−ix²/4} (W(a, 0) Γ(½) 𝐌(¼ − ia/2, ½, ix²/2)
  + W′(a, 0) x Γ(3/2) 𝐌(¾ − ia/2, 3/2, ix²/2))`. -/
theorem ofReal_parabolicCylinderW_eq_regularizedHGFun (a x : ℝ) :
    (parabolicCylinderW a x : ℂ) = cexp (-(I * x ^ 2 / 4)) *
      (parabolicCylinderWZero a *
          (Complex.Gamma (1 / 2) * regularizedHGFun {1 / 4 - I * a / 2} {1 / 2} (I * x ^ 2 / 2)) +
        parabolicCylinderWDerivZero a * (x * (Complex.Gamma (3 / 2) *
          regularizedHGFun {3 / 4 - I * a / 2} {3 / 2} (I * x ^ 2 / 2)))) := by
  rw [ofReal_parabolicCylinderW, parabolicCylinderEven_exp_pi_mul_I_div_four_mul,
    exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd]
  ring

end Real
