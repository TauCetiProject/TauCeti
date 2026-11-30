/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Basic
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous

/-!
# Weber's equation for the even and odd solutions

Write `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z` for Olver's regularized Kummer function.
The even and odd solutions

`u₁(a, z) = e^{−z²/4} Γ(½) 𝐌(a/2 + ¼, ½, z²/2)`,
`u₂(a, z) = z e^{−z²/4} Γ(3/2) 𝐌(a/2 + ¾, 3/2, z²/2)`

(`TauCeti.parabolicCylinderEven`, `TauCeti.parabolicCylinderOdd`) solve Weber's equation
`w'' = (z²/4 + a) w` (DLMF 12.2.2) for all complex `a`, with initial values
`u₁(a, 0) = 1`, `u₁'(a, 0) = 0`, `u₂(a, 0) = 0`, `u₂'(a, 0) = 1`; `u₁` is even and `u₂` is odd
in `z`. With `w = z²/2`, Kummer's equation for `𝐌(c, b, w)` (DLMF 13.2.1) becomes Weber's
equation after the substitution, the factor `e^{−z²/4}` removing the first-derivative term
exactly for `b = ½` (and, with the extra factor `z`, for `b = 3/2`).

## Main results

* `TauCeti.hasDerivAt_parabolicCylinderEven`, `TauCeti.hasDerivAt_parabolicCylinderOdd`: the
  derivatives of `u₁` and `u₂` in `z`, in terms of `𝐌`.
* `TauCeti.deriv_deriv_parabolicCylinderEven`, `TauCeti.deriv_deriv_parabolicCylinderOdd`:
  Weber's equation `deriv^[2] u = (z²/4 + a) u` (DLMF 12.2.2).
* `TauCeti.deriv_parabolicCylinderEven_zero_right`,
  `TauCeti.deriv_parabolicCylinderOdd_zero_right`: `u₁'(a, 0) = 0` and `u₂'(a, 0) = 1`.
* `TauCeti.parabolicCylinderEven_neg_right`, `TauCeti.parabolicCylinderOdd_neg_right`:
  `u₁(a, −z) = u₁(a, z)` and `u₂(a, −z) = −u₂(a, z)`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.2](https://dlmf.nist.gov/12.2) and
  [§12.7(iv)](https://dlmf.nist.gov/12.7.iv).
* N. M. Temme, *Asymptotic Methods for Integrals*, World Scientific, 2015, (7.20), p. 179.

The computation is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/ParabolicCylinder/Basic/WeberEquation.lean`
(`hasDerivAt_parabolicCylinderEven`, `hasDerivAt_parabolicCylinderEvenDeriv`,
`hasDerivAt_parabolicCylinderOdd`, `hasDerivAt_parabolicCylinderOddDeriv` and the initial
values), where it is stated with the unregularized Kummer function.
-/

public section

noncomputable section

open Complex

namespace Complex

/-- The chain rule for `z ↦ 𝐌(c, b, z²/2)`: its derivative is `z c 𝐌(c + 1, b + 1, z²/2)`
(DLMF 13.3.15). -/
theorem hasDerivAt_regularizedHGFun_sq_div_two (c b z : ℂ) :
    HasDerivAt (fun z => regularizedHGFun {c} {b} (z ^ 2 / 2))
      (z * (c * regularizedHGFun {c + 1} {b + 1} (z ^ 2 / 2))) z := by
  have h := (hasDerivAt_regularizedHGFun_singleton c b (z ^ 2 / 2)).comp z
    (TauCeti.hasDerivAt_sq_div_const 2 z)
  exact h.congr_deriv (by ring)

end Complex

namespace TauCeti

/-- The derivative of the even solution in `z`:
`u₁'(a, z) = z e^{−z²/4} Γ(½) ((a/2 + ¼) 𝐌(a/2 + 5/4, 3/2, z²/2) − 𝐌(a/2 + ¼, ½, z²/2)/2)`. -/
theorem hasDerivAt_parabolicCylinderEven (a z : ℂ) :
    HasDerivAt (parabolicCylinderEven a) (z * exp (-z ^ 2 / 4) * (Gamma (1 / 2) *
      ((a / 2 + 1 / 4) * regularizedHGFun {a / 2 + 5 / 4} {3 / 2} (z ^ 2 / 2) -
        regularizedHGFun {a / 2 + 1 / 4} {1 / 2} (z ^ 2 / 2) / 2))) z := by
  -- The Gaussian factor: `d/dz e^{−z²/4} = −(z/2) e^{−z²/4}`.
  have hG : HasDerivAt (fun z => exp (-z ^ 2 / 4)) (-(z / 2) * exp (-z ^ 2 / 4)) z := by
    convert hasDerivAt_cexp_mul_sub_sq (-(1 / 4)) 0 z using 1 <;> ring_nf
  have hM := hasDerivAt_regularizedHGFun_sq_div_two (a / 2 + 1 / 4) (1 / 2) z
  rw [show a / 2 + 1 / 4 + 1 = a / 2 + 5 / 4 by ring, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num]
    at hM
  rw [show parabolicCylinderEven a = _ from funext (parabolicCylinderEven_def a)]
  exact (hG.mul (hM.const_mul (Gamma (1 / 2)))).congr_deriv
    (by ring)

/-- The derivative of the odd solution in `z`:
`u₂'(a, z) = e^{−z²/4} Γ(3/2) ((1 − z²/2) 𝐌(a/2 + ¾, 3/2, z²/2) +
(a/2 + ¾) z² 𝐌(a/2 + 7/4, 5/2, z²/2))`. -/
theorem hasDerivAt_parabolicCylinderOdd (a z : ℂ) :
    HasDerivAt (parabolicCylinderOdd a) (exp (-z ^ 2 / 4) * (Gamma (3 / 2) *
      ((1 - z ^ 2 / 2) * regularizedHGFun {a / 2 + 3 / 4} {3 / 2} (z ^ 2 / 2) +
        (a / 2 + 3 / 4) * z ^ 2 * regularizedHGFun {a / 2 + 7 / 4} {5 / 2} (z ^ 2 / 2)))) z := by
  -- The Gaussian factor: `d/dz e^{−z²/4} = −(z/2) e^{−z²/4}`.
  have hG : HasDerivAt (fun z => exp (-z ^ 2 / 4)) (-(z / 2) * exp (-z ^ 2 / 4)) z := by
    convert hasDerivAt_cexp_mul_sub_sq (-(1 / 4)) 0 z using 1 <;> ring_nf
  have hM := hasDerivAt_regularizedHGFun_sq_div_two (a / 2 + 3 / 4) (3 / 2) z
  rw [show a / 2 + 3 / 4 + 1 = a / 2 + 7 / 4 by ring, show (3 / 2 : ℂ) + 1 = 5 / 2 by norm_num]
    at hM
  rw [show parabolicCylinderOdd a = _ from funext (parabolicCylinderOdd_def a)]
  exact (((hasDerivAt_id z).mul hG).mul
    (hM.const_mul (Gamma (3 / 2)))).congr_deriv (by simp only [Pi.mul_apply, id]; ring)

/-- **Weber's equation** (DLMF 12.2.2) for the even solution:
`u₁''(a, z) = (z²/4 + a) u₁(a, z)` for all complex `a` and `z`. -/
theorem deriv_deriv_parabolicCylinderEven (a z : ℂ) :
    deriv^[2] (parabolicCylinderEven a) z = (z ^ 2 / 4 + a) * parabolicCylinderEven a z := by
  -- The Gaussian factor: `d/dz e^{−z²/4} = −(z/2) e^{−z²/4}`.
  have hG : HasDerivAt (fun z => exp (-z ^ 2 / 4)) (-(z / 2) * exp (-z ^ 2 / 4)) z := by
    convert hasDerivAt_cexp_mul_sub_sq (-(1 / 4)) 0 z using 1 <;> ring_nf
  have h0 := hasDerivAt_regularizedHGFun_sq_div_two (a / 2 + 1 / 4) (1 / 2) z
  have h1 := hasDerivAt_regularizedHGFun_sq_div_two (a / 2 + 5 / 4) (3 / 2) z
  have hK := regularizedHGFun_singleton_ode_contiguous (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2)
  rw [show a / 2 + 1 / 4 + 1 = a / 2 + 5 / 4 by ring, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num]
    at h0 hK
  rw [show a / 2 + 5 / 4 + 1 = a / 2 + 9 / 4 by ring, show (3 / 2 : ℂ) + 1 = 5 / 2 by norm_num]
    at h1
  rw [show a / 2 + 1 / 4 + 2 = a / 2 + 9 / 4 by ring, show (1 / 2 : ℂ) + 2 = 5 / 2 by norm_num]
    at hK
  have h := (((hasDerivAt_id z).mul hG).mul
    (((h1.const_mul (a / 2 + 1 / 4)).sub (h0.div_const 2)).const_mul (Gamma (1 / 2))))
  rw [Function.iterate_succ_apply', Function.iterate_one,
    funext fun z => (hasDerivAt_parabolicCylinderEven a z).deriv, parabolicCylinderEven_def]
  refine ((h.congr_deriv ?_).congr_of_eventuallyEq (.of_eq (funext fun t => ?_))).deriv
  · simp only [id, Pi.mul_apply, Pi.sub_apply]
    linear_combination 2 * exp (-z ^ 2 / 4) * Gamma (1 / 2) * hK
  · simp only [id, Pi.mul_apply, Pi.sub_apply]

/-- **Weber's equation** (DLMF 12.2.2) for the odd solution:
`u₂''(a, z) = (z²/4 + a) u₂(a, z)` for all complex `a` and `z`. -/
theorem deriv_deriv_parabolicCylinderOdd (a z : ℂ) :
    deriv^[2] (parabolicCylinderOdd a) z = (z ^ 2 / 4 + a) * parabolicCylinderOdd a z := by
  -- The Gaussian factor: `d/dz e^{−z²/4} = −(z/2) e^{−z²/4}`.
  have hG : HasDerivAt (fun z => exp (-z ^ 2 / 4)) (-(z / 2) * exp (-z ^ 2 / 4)) z := by
    convert hasDerivAt_cexp_mul_sub_sq (-(1 / 4)) 0 z using 1 <;> ring_nf
  have h0 := hasDerivAt_regularizedHGFun_sq_div_two (a / 2 + 3 / 4) (3 / 2) z
  have h1 := hasDerivAt_regularizedHGFun_sq_div_two (a / 2 + 7 / 4) (5 / 2) z
  have hK := regularizedHGFun_singleton_ode_contiguous (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2)
  rw [show a / 2 + 3 / 4 + 1 = a / 2 + 7 / 4 by ring, show (3 / 2 : ℂ) + 1 = 5 / 2 by norm_num]
    at h0 hK
  rw [show a / 2 + 7 / 4 + 1 = a / 2 + 11 / 4 by ring, show (5 / 2 : ℂ) + 1 = 7 / 2 by norm_num]
    at h1
  rw [show a / 2 + 3 / 4 + 2 = a / 2 + 11 / 4 by ring, show (3 / 2 : ℂ) + 2 = 7 / 2 by norm_num]
    at hK
  have hp := TauCeti.hasDerivAt_sq_div_const (2 : ℂ) z
  have h := hG.mul
    ((((((hasDerivAt_const z (1 : ℂ)).sub hp).mul h0).add
      (((hasDerivAt_pow 2 z).const_mul (a / 2 + 3 / 4)).mul h1))).const_mul (Gamma (3 / 2)))
  rw [Function.iterate_succ_apply', Function.iterate_one,
    funext fun z => (hasDerivAt_parabolicCylinderOdd a z).deriv, parabolicCylinderOdd_def]
  refine ((h.congr_deriv ?_).congr_of_eventuallyEq (.of_eq (funext fun t => ?_))).deriv
  · simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    push_cast
    linear_combination 2 * z * exp (-z ^ 2 / 4) * Gamma (3 / 2) * hK
  · simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]

/-- The even solution has derivative `0` at the origin: `u₁'(a, 0) = 0`. -/
@[simp]
theorem deriv_parabolicCylinderEven_zero_right (a : ℂ) : deriv (parabolicCylinderEven a) 0 = 0 := by
  simp [(hasDerivAt_parabolicCylinderEven a 0).deriv]

/-- The odd solution has derivative `1` at the origin: `u₂'(a, 0) = 1`. -/
@[simp]
theorem deriv_parabolicCylinderOdd_zero_right (a : ℂ) : deriv (parabolicCylinderOdd a) 0 = 1 := by
  have hΓ : Gamma (3 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  rw [(hasDerivAt_parabolicCylinderOdd a 0).deriv, zero_pow two_ne_zero, zero_div,
    regularizedHGFun_zero, regularizedHGFunCoeff_singleton_zero]
  simp [hΓ]

/-- The even solution is even in `z`: `u₁(a, −z) = u₁(a, z)`. -/
@[simp]
theorem parabolicCylinderEven_neg_right (a z : ℂ) :
    parabolicCylinderEven a (-z) = parabolicCylinderEven a z := by
  simp only [parabolicCylinderEven_def, neg_sq]

/-- The odd solution is odd in `z`: `u₂(a, −z) = −u₂(a, z)`. -/
@[simp]
theorem parabolicCylinderOdd_neg_right (a z : ℂ) :
    parabolicCylinderOdd a (-z) = -parabolicCylinderOdd a z := by
  simp only [parabolicCylinderOdd_def, neg_sq, neg_mul]

end TauCeti
