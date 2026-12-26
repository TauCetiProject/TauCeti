/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Basic
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Wronskian

/-!
# The real solutions `W(a, ±x)` of the oscillatory Weber equation

For real `a`, the oscillatory Weber equation `w'' + (x²/4 − a) w = 0` (DLMF 12.2.3) has the
standard real solution `W(a, x)` of DLMF §12.14, with the initial values

`W(a, 0) = 2^{−3/4} |Γ(¼ + ia/2) / Γ(¾ + ia/2)|^{1/2}`,
`W′(a, 0) = −2^{−1/4} |Γ(¾ + ia/2) / Γ(¼ + ia/2)|^{1/2}`

(DLMF 12.14.1–12.14.2). It is defined from the even and odd solutions `u₁`, `u₂` of Weber's
equation (`TauCeti.parabolicCylinderEven`, `TauCeti.parabolicCylinderOdd`) at the parameter `−ia`,
rotated by `e^{iπ/4}`:

`W(a, x) = Re (W(a, 0) u₁(−ia, e^{iπ/4} x) + W′(a, 0) e^{−iπ/4} u₂(−ia, e^{iπ/4} x))`.

The complex expression inside the real part is real for real `x`, so taking the real part loses
nothing. This file proves that, the equation, the initial values and the Wronskian
`𝒲{W(a, x), W(a, −x)} = 1` (DLMF 12.14.3), for every real `a` and `x`.

## Main definitions

* `Real.parabolicCylinderWZero`, `Real.parabolicCylinderWDerivZero`: the initial values
  `W(a, 0)` and `W′(a, 0)` (DLMF 12.14.1–12.14.2).
* `Real.parabolicCylinderW`: the real solution `W(a, x)`.

## Main results

* `Real.ofReal_re_parabolicCylinderEven_exp_pi_mul_I_div_four_mul`,
  `Real.ofReal_re_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd`: the even and odd solutions
  `u₁(−ia, e^{iπ/4} x)` and `e^{−iπ/4} u₂(−ia, e^{iπ/4} x)` are real for real `a` and `x`.
* `Real.ofReal_parabolicCylinderW`: the complex expression defining `W(a, x)` is real, and
  equals `W(a, x)`.
* `Real.contDiff_parabolicCylinderW`: `W(a, ·)` is `C^n` on `ℝ` for every `n`, including
  analytic.
* `Real.hasDerivAt_deriv_parabolicCylinderW`, `Real.deriv_deriv_parabolicCylinderW`: the
  equation `W'' = (a − x²/4) W` (DLMF 12.2.3).
* `Real.parabolicCylinderW_zero_right`, `Real.deriv_parabolicCylinderW_zero_right`: the
  initial values DLMF 12.14.1–12.14.2.
* `Real.parabolicCylinderWZero_pos`, `Real.parabolicCylinderWDerivZero_neg`,
  `Real.parabolicCylinderWZero_mul_parabolicCylinderWDerivZero`: `W(a, 0) > 0`,
  `W′(a, 0) < 0` and `W(a, 0) W′(a, 0) = −½`.
* `Real.continuous_parabolicCylinderWZero`, `Real.continuous_parabolicCylinderWDerivZero`:
  `W(a, 0)` and `W′(a, 0)` are continuous in `a`.
* `Real.parabolicCylinderW_mul_deriv_neg_sub`: the Wronskian `𝒲{W(a, x), W(a, −x)} = 1`
  (DLMF 12.14.3).

## References

* *NIST Digital Library of Mathematical Functions*, [§12.2](https://dlmf.nist.gov/12.2) and
  [§12.14](https://dlmf.nist.gov/12.14).

The definitions and proofs are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/ParabolicCylinder/Weber/Solutions.lean`
(`pcfWZero`, `pcfWDerivZero`, `pcfW`, `pcfW_initial`, `pcfW_ode`, `conj_pcfW_conj`,
`pcfWZero_mul_pcfWDerivZero`, `pcfW_wronskian`).
-/

public section

noncomputable section

open Complex

open scoped Real ComplexConjugate

namespace Real

open TauCeti

/-- The initial value `W(a, 0) = 2^{−3/4} |Γ(¼ + ia/2) / Γ(¾ + ia/2)|^{1/2}` of the real solution
`W(a, x)` (DLMF 12.14.1). -/
def parabolicCylinderWZero (a : ℝ) : ℝ :=
  2 ^ (-3 / 4 : ℝ) *
    Real.sqrt ‖Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)‖

/-- The defining formula of `W(a, 0)`. -/
theorem parabolicCylinderWZero_def (a : ℝ) : parabolicCylinderWZero a =
    2 ^ (-3 / 4 : ℝ) *
      Real.sqrt ‖Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)‖ :=
  (rfl)

/-- The initial derivative `W′(a, 0) = −2^{−1/4} |Γ(¾ + ia/2) / Γ(¼ + ia/2)|^{1/2}` of the real
solution `W(a, x)` (DLMF 12.14.2). -/
def parabolicCylinderWDerivZero (a : ℝ) : ℝ :=
  -(2 ^ (-1 / 4 : ℝ)) *
    Real.sqrt ‖Complex.Gamma (3 / 4 + I * a / 2) / Complex.Gamma (1 / 4 + I * a / 2)‖

/-- The defining formula of `W′(a, 0)`. -/
theorem parabolicCylinderWDerivZero_def (a : ℝ) : parabolicCylinderWDerivZero a =
    -(2 ^ (-1 / 4 : ℝ)) *
      Real.sqrt ‖Complex.Gamma (3 / 4 + I * a / 2) / Complex.Gamma (1 / 4 + I * a / 2)‖ :=
  (rfl)

/-- The real solution `W(a, x)` of the oscillatory Weber equation `w'' + (x²/4 − a) w = 0`
(DLMF 12.2.3) with the initial values `W(a, 0)` and `W′(a, 0)` of DLMF 12.14.1–12.14.2: the real
part of `W(a, 0) u₁(−ia, e^{iπ/4} x) + W′(a, 0) e^{−iπ/4} u₂(−ia, e^{iπ/4} x)`. That expression is
real (`Real.ofReal_parabolicCylinderW`). -/
def parabolicCylinderW (a x : ℝ) : ℝ :=
  (parabolicCylinderWZero a * parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * x) +
    parabolicCylinderWDerivZero a *
      (Complex.exp (-(π * I / 4)) *
        parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * x))).re

/-- The defining formula of `W(a, x)`. -/
theorem parabolicCylinderW_def (a x : ℝ) : parabolicCylinderW a x =
    (parabolicCylinderWZero a * parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * x) +
      parabolicCylinderWDerivZero a *
        (Complex.exp (-(π * I / 4)) *
          parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * x))).re :=
  (rfl)

/-- The entire function whose real part on the real line is `W(a, x)`. -/
private def weberW (a : ℝ) (z : ℂ) : ℂ :=
  parabolicCylinderWZero a * parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * z) +
    parabolicCylinderWDerivZero a *
      (Complex.exp (-(π * I / 4)) * parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * z))

/-- `W(a, x)` is the real part of `weberW a x`. -/
private theorem parabolicCylinderW_eq_re (a : ℝ) :
    parabolicCylinderW a = fun x : ℝ => (weberW a x).re :=
  funext fun x => by rw [parabolicCylinderW_def, weberW]

/-- `weberW a` is a combination of `u₁(−ia, ·)` and `u₂(−ia, ·)`, rotated by `e^{iπ/4}`. -/
private theorem weberW_eq_comp (a : ℝ) :
    weberW a = fun u => (fun w => (parabolicCylinderWZero a : ℂ) *
      parabolicCylinderEven (-(I * a)) w + parabolicCylinderWDerivZero a *
        Complex.exp (-(π * I / 4)) * parabolicCylinderOdd (-(I * a)) w)
          (Complex.exp (π * I / 4) * u) :=
  funext fun u => by simp only [weberW, mul_assoc]

/-- `weberW a` is entire. -/
private theorem differentiable_weberW (a : ℝ) : Differentiable ℂ (weberW a) := by
  have h₁ := differentiable_parabolicCylinderEven (-(I * a))
  have h₂ := differentiable_parabolicCylinderOdd (-(I * a))
  unfold weberW
  fun_prop

/-- `weberW a` solves the oscillatory Weber equation in the complex plane. -/
private theorem deriv_deriv_weberW (a : ℝ) (z : ℂ) :
    deriv^[2] (weberW a) z = (a - z ^ 2 / 4) * weberW a z := by
  rw [weberW_eq_comp]
  exact weber_ode_comp_exp_pi_mul_I_div_four
    (deriv_deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd _ _ _) z

/-- `weberW a 0 = W(a, 0)`. -/
private theorem weberW_zero (a : ℝ) : weberW a 0 = parabolicCylinderWZero a := by
  simp [weberW]

/-- The derivative of `weberW a` at `0` is `W′(a, 0)`. -/
private theorem deriv_weberW_zero (a : ℝ) :
    deriv (weberW a) 0 = parabolicCylinderWDerivZero a := by
  set g : ℂ → ℂ := fun w => (parabolicCylinderWZero a : ℂ) *
    parabolicCylinderEven (-(I * a)) w + parabolicCylinderWDerivZero a *
      Complex.exp (-(π * I / 4)) * parabolicCylinderOdd (-(I * a)) w with hg
  have hw : weberW a = fun u => g (Complex.exp (π * I / 4) * u) := weberW_eq_comp a
  rw [hw, deriv_comp_mul_left, hg,
    deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd]
  simp only [mul_zero, deriv_parabolicCylinderEven_zero_right,
    deriv_parabolicCylinderOdd_zero_right, smul_eq_mul, zero_add, mul_one]
  linear_combination (parabolicCylinderWDerivZero a : ℂ) *
    exp_neg_pi_mul_I_div_four_mul_exp_pi_mul_I_div_four

/-- The even solution `u₁(−ia, e^{iπ/4} x)` of the oscillatory Weber equation is real for real `a`
and `x`. -/
theorem ofReal_re_parabolicCylinderEven_exp_pi_mul_I_div_four_mul (a x : ℝ) :
    ((parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * x)).re : ℂ) =
      parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * x) := by
  have hb : conj (-(I * (a : ℂ))) = I * a := by simp
  have hz : conj (Complex.exp (π * I / 4) * x) = Complex.exp (-(π * I / 4)) * x := by
    simp [← exp_conj, neg_div, map_ofNat]
  rw [← conj_eq_iff_re, ← parabolicCylinderEven_conj, hz, hb,
    exp_pi_mul_I_div_four_eq_I_mul_exp_neg_pi_mul_I_div_four, mul_assoc,
    parabolicCylinderEven_neg_I_mul]

/-- The odd solution `e^{−iπ/4} u₂(−ia, e^{iπ/4} x)` of the oscillatory Weber equation is real for
real `a` and `x`. -/
theorem ofReal_re_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd (a x : ℝ) :
    ((Complex.exp (-(π * I / 4)) *
        parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * x)).re : ℂ) =
      Complex.exp (-(π * I / 4)) *
        parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * x) := by
  have hb : conj (-(I * (a : ℂ))) = I * a := by simp
  have hc : conj (Complex.exp (-(π * I / 4))) = Complex.exp (π * I / 4) := by
    simp [← exp_conj, neg_div, map_ofNat]
  have hz : conj (Complex.exp (π * I / 4) * x) = Complex.exp (-(π * I / 4)) * x := by
    simp [← exp_conj, neg_div, map_ofNat]
  rw [← conj_eq_iff_re, map_mul, hc, ← parabolicCylinderOdd_conj, hz, hb,
    exp_pi_mul_I_div_four_eq_I_mul_exp_neg_pi_mul_I_div_four, mul_assoc I _ (x : ℂ),
    parabolicCylinderOdd_neg_I_mul]
  ring

/-- The complex expression defining `W(a, x)` is real for real `x`: it equals `W(a, x)`. -/
theorem ofReal_parabolicCylinderW (a x : ℝ) : (parabolicCylinderW a x : ℂ) =
    parabolicCylinderWZero a * parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * x) +
      parabolicCylinderWDerivZero a *
        (Complex.exp (-(π * I / 4)) *
          parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * x)) := by
  rw [parabolicCylinderW_def, add_re, re_ofReal_mul, re_ofReal_mul, ofReal_add, ofReal_mul,
    ofReal_mul, ofReal_re_parabolicCylinderEven_exp_pi_mul_I_div_four_mul,
    ofReal_re_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd]

/-- `W(a, ·)` is `C^n` on `ℝ` for every `n`; with `n = ω` it is analytic. -/
theorem contDiff_parabolicCylinderW (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (parabolicCylinderW a) := by
  rw [parabolicCylinderW_eq_re]
  exact (differentiable_weberW a).contDiff.real_of_complex

/-- The derivative of `W(a, ·)` is the real part of the derivative of `weberW a`. -/
private theorem deriv_parabolicCylinderW_eq_re (a : ℝ) :
    deriv (parabolicCylinderW a) = fun x : ℝ => (deriv (weberW a) x).re := by
  rw [parabolicCylinderW_eq_re]
  exact funext fun x => ((differentiable_weberW a) x).hasDerivAt.real_of_complex.deriv

/-- **The oscillatory Weber equation** (DLMF 12.2.3) in `HasDerivAt` form: the derivative of
`W(a, ·)` has derivative `(a − x²/4) W(a, x)` at every real `x`. -/
theorem hasDerivAt_deriv_parabolicCylinderW (a x : ℝ) :
    HasDerivAt (deriv (parabolicCylinderW a)) ((a - x ^ 2 / 4) * parabolicCylinderW a x) x := by
  rw [deriv_parabolicCylinderW_eq_re]
  refine ((differentiable_weberW a).deriv x).hasDerivAt.real_of_complex.congr_deriv ?_
  have h := deriv_deriv_weberW a x
  rw [Function.iterate_succ_apply', Function.iterate_one] at h
  -- Express the ODE coefficient as a real cast before taking the real part of its product.
  have hcoeff : (a : ℂ) - (x : ℂ) ^ 2 / 4 = ((a - x ^ 2 / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, parabolicCylinderW_eq_re, hcoeff, re_ofReal_mul]

/-- **The oscillatory Weber equation** (DLMF 12.2.3): `W''(a, x) = (a − x²/4) W(a, x)`, that is,
`w'' + (x²/4 − a) w = 0`, for all real `a` and `x`. -/
theorem deriv_deriv_parabolicCylinderW (a x : ℝ) :
    deriv^[2] (parabolicCylinderW a) x = (a - x ^ 2 / 4) * parabolicCylinderW a x := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_parabolicCylinderW a x).deriv

/-- The initial value DLMF 12.14.1: `W(a, 0) = parabolicCylinderWZero a`. -/
@[simp]
theorem parabolicCylinderW_zero_right (a : ℝ) :
    parabolicCylinderW a 0 = parabolicCylinderWZero a := by
  simp only [parabolicCylinderW_eq_re, ofReal_zero, weberW_zero, ofReal_re]

/-- The initial derivative DLMF 12.14.2: `W′(a, 0) = parabolicCylinderWDerivZero a`. -/
@[simp]
theorem deriv_parabolicCylinderW_zero_right (a : ℝ) :
    deriv (parabolicCylinderW a) 0 = parabolicCylinderWDerivZero a := by
  simp only [deriv_parabolicCylinderW_eq_re, ofReal_zero, deriv_weberW_zero, ofReal_re]

/-- The Gamma quotient in `W(a, 0)` is nonzero. -/
private theorem norm_Gamma_div_pos (a : ℝ) :
    0 < ‖Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)‖ :=
  norm_pos_iff.mpr (div_ne_zero (Gamma_ne_zero_of_re_pos (by simp))
    (Gamma_ne_zero_of_re_pos (by simp)))

/-- `W(a, 0) > 0`. -/
theorem parabolicCylinderWZero_pos (a : ℝ) : 0 < parabolicCylinderWZero a := by
  rw [parabolicCylinderWZero_def]
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr (norm_Gamma_div_pos a))

/-- `W(a, 0)` is continuous in `a`. -/
@[fun_prop]
theorem continuous_parabolicCylinderWZero : Continuous parabolicCylinderWZero := by
  have hΓ {c : ℂ} (hc : 0 < c.re) : Continuous fun a : ℝ => Complex.Gamma (c + I * a / 2) :=
    continuous_iff_continuousAt.2 fun a =>
      (Complex.continuousAt_Gamma _ (ne_neg_natCast_of_re_pos (by simpa using hc))).comp
        (f := fun a : ℝ => c + I * a / 2) (by fun_prop)
  rw [funext parabolicCylinderWZero_def]
  exact continuous_const.mul (((hΓ (by simp)).div (hΓ (by simp)) fun a =>
    Gamma_ne_zero_of_re_pos (by simp)).norm.sqrt)

/-- `W′(a, 0) < 0`. -/
theorem parabolicCylinderWDerivZero_neg (a : ℝ) : parabolicCylinderWDerivZero a < 0 := by
  rw [parabolicCylinderWDerivZero_def, ← inv_div (Complex.Gamma (1 / 4 + I * a / 2)), norm_inv,
    neg_mul, neg_neg_iff_pos]
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr (inv_pos.mpr (norm_Gamma_div_pos a)))

/-- `W(a, 0) W′(a, 0) = −½`: the Gamma quotients in DLMF 12.14.1–12.14.2 cancel. -/
theorem parabolicCylinderWZero_mul_parabolicCylinderWDerivZero (a : ℝ) :
    parabolicCylinderWZero a * parabolicCylinderWDerivZero a = -1 / 2 := by
  have hpos := norm_Gamma_div_pos a
  rw [parabolicCylinderWZero_def, parabolicCylinderWDerivZero_def,
    ← inv_div (Complex.Gamma (1 / 4 + I * a / 2)), norm_inv]
  -- `√r √r⁻¹ = 1` and `2^{−3/4} 2^{−1/4} = ½`
  have hs : Real.sqrt ‖Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)‖ *
      Real.sqrt ‖Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)‖⁻¹ = 1 := by
    rw [← Real.sqrt_mul hpos.le, mul_inv_cancel₀ hpos.ne', Real.sqrt_one]
  have h2 : (2 : ℝ) ^ (-3 / 4 : ℝ) * 2 ^ (-1 / 4 : ℝ) = 1 / 2 := by
    rw [← Real.rpow_add two_pos]
    norm_num
  linear_combination (-(2 : ℝ) ^ (-3 / 4 : ℝ) * 2 ^ (-1 / 4 : ℝ)) * hs - h2

/-- `W′(a, 0)` is continuous in `a`. -/
@[fun_prop]
theorem continuous_parabolicCylinderWDerivZero : Continuous parabolicCylinderWDerivZero := by
  -- `W′(a, 0) = −½ / W(a, 0)`
  have h : parabolicCylinderWDerivZero = fun a => -1 / 2 / parabolicCylinderWZero a :=
    funext fun a => eq_div_of_mul_eq (parabolicCylinderWZero_pos a).ne' <| by
      rw [mul_comm, parabolicCylinderWZero_mul_parabolicCylinderWDerivZero]
  rw [h]
  exact continuous_const.div continuous_parabolicCylinderWZero fun a =>
    (parabolicCylinderWZero_pos a).ne'

/-- **The Wronskian** DLMF 12.14.3: `𝒲{W(a, x), W(a, −x)} = 1`, that is,
`W(a, x) (d/dx) W(a, −x) − W′(a, x) W(a, −x) = 1` for all real `a` and `x`. -/
theorem parabolicCylinderW_mul_deriv_neg_sub (a x : ℝ) :
    parabolicCylinderW a x * deriv (fun t => parabolicCylinderW a (-t)) x -
      deriv (parabolicCylinderW a) x * parabolicCylinderW a (-x) = 1 := by
  have hψ (t : ℝ) : HasDerivAt (parabolicCylinderW a) (deriv (parabolicCylinderW a) t) t :=
    ((contDiff_parabolicCylinderW a (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have hφ (t : ℝ) : HasDerivAt (fun t => parabolicCylinderW a (-t))
      (-deriv (parabolicCylinderW a) (-t)) t :=
    ((hψ (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  have hφ' (t : ℝ) : HasDerivAt (fun t => -deriv (parabolicCylinderW a) (-t))
      ((a - t ^ 2 / 4) * parabolicCylinderW a (-t)) t :=
    ((hasDerivAt_deriv_parabolicCylinderW a (-t)).comp t (hasDerivAt_neg t)).neg.congr_deriv
      (by ring)
  have h := wronskian_eq_of_hasDerivAt isOpen_univ isPreconnected_univ (fun t _ => hφ t)
    (fun t _ => hφ' t) (fun t _ => hψ t) (fun t _ => hasDerivAt_deriv_parabolicCylinderW a t)
    (Set.mem_univ x) (Set.mem_univ 0)
  rw [neg_zero, parabolicCylinderW_zero_right, deriv_parabolicCylinderW_zero_right] at h
  rw [(hφ x).deriv]
  linear_combination h - 2 * parabolicCylinderWZero_mul_parabolicCylinderWDerivZero a

end Real
