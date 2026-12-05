/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Basic
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters

/-!
# Weber's equation for the even and odd solutions

Write `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z` for Olver's regularized Kummer function.
The even and odd solutions

`u₁(a, z) = e^{−z²/4} Γ(½) 𝐌(a/2 + ¼, ½, z²/2)`,
`u₂(a, z) = z e^{−z²/4} Γ(3/2) 𝐌(a/2 + ¾, 3/2, z²/2)`

(`TauCeti.parabolicCylinderEven`, `TauCeti.parabolicCylinderOdd`) solve Weber's equation
`w'' = (z²/4 + a) w` (DLMF 12.2.2) for all complex `a`, with initial values
`u₁(a, 0) = 1`, `u₁'(a, 0) = 0`, `u₂(a, 0) = 0`, `u₂'(a, 0) = 1`. Each solution is a prefactor
`p` times `𝐌(c, b, ·)` composed with the chart `w = z²/2`, so the product and chain rule
`AnalyticAt.hasDerivAt_deriv_mul_comp` gives its second derivative, and Kummer's equation for
`𝐌(c, b, w)` (DLMF 13.2.1, `Complex.regularizedHGFun_singleton_ode`) turns it into Weber's
equation: the factor `e^{−z²/4}` removes the first-derivative term exactly for `b = ½` (and, with
the extra factor `z`, for `b = 3/2`).

## Main results

* `TauCeti.differentiable_parabolicCylinderEven`, `TauCeti.differentiable_parabolicCylinderOdd`:
  both solutions are entire in `z`.
* `TauCeti.differentiable_uncurry_parabolicCylinderEven` and its odd counterpart: both solutions
  are holomorphic in `(a, z)` jointly, hence jointly continuous.
* `TauCeti.differentiable_parabolicCylinderEven_left` and its odd counterpart: both solutions
  are entire in the parameter `a`.
* `TauCeti.hasDerivAt_deriv_parabolicCylinderEven`,
  `TauCeti.hasDerivAt_deriv_parabolicCylinderOdd`: the first derivatives have derivative
  `(z²/4 + a) u`.
* `TauCeti.deriv_deriv_parabolicCylinderEven`, `TauCeti.deriv_deriv_parabolicCylinderOdd`:
  Weber's equation `deriv^[2] u = (z²/4 + a) u` (DLMF 12.2.2).
* `TauCeti.deriv_parabolicCylinderEven_zero_right`,
  `TauCeti.deriv_parabolicCylinderOdd_zero_right`: `u₁'(a, 0) = 0` and `u₂'(a, 0) = 1`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.2](https://dlmf.nist.gov/12.2) and
  [§12.7(iv)](https://dlmf.nist.gov/12.7.iv).
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §7.3.3, p. 179, equation (7.20).

The computation is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/ParabolicCylinder/Basic/WeberEquation.lean`
(`hasDerivAt_parabolicCylinderEven`, `hasDerivAt_parabolicCylinderEvenDeriv`,
`hasDerivAt_parabolicCylinderOdd`, `hasDerivAt_parabolicCylinderOddDeriv` and the initial
values), where it is stated with the unregularized Kummer function.
-/

public section

noncomputable section

open Complex

namespace TauCeti

/-- The Gaussian factor: `d/dz e^{−z²/4} = e^{−z²/4} · (−z/2)`. -/
private theorem hasDerivAt_exp_neg_sq_div_four (z : ℂ) :
    HasDerivAt (fun z => exp (-z ^ 2 / 4)) (exp (-z ^ 2 / 4) * -(z / 2)) z := by
  convert hasDerivAt_cexp_mul_sub_sq (-(1 / 4)) 0 z using 1 <;> ring_nf

/-- `𝐌(c, b, ·)` is entire, hence analytic at every point. -/
private theorem analyticAt_regularizedHGFun_singleton (c b w : ℂ) :
    AnalyticAt ℂ (regularizedHGFun {c} {b}) w :=
  analyticAt_regularizedHGFun_of_card_le (by simp) w

/-- The chart `w = z²/2` has first derivative `z`. -/
private theorem deriv_sq_div_two : deriv (fun z : ℂ => z ^ 2 / 2) = fun z => z :=
  funext fun z => (hasDerivAt_sq_div_const 2 z).deriv.trans (by ring)

/-- The chart `w = z²/2` is analytic. -/
private theorem analyticAt_sq_div_two {z : ℂ} : AnalyticAt ℂ (fun w : ℂ => w ^ 2 / 2) z :=
  (analyticAt_id.pow 2).div_const

/-- The even solution as the prefactor `e^{−z²/4} Γ(½)` times `𝐌(a/2 + ¼, ½, ·)` at `z²/2`. -/
private theorem parabolicCylinderEven_eq_mul_comp (a : ℂ) :
    parabolicCylinderEven a = fun z => exp (-z ^ 2 / 4) * Gamma (1 / 2) *
      regularizedHGFun {a / 2 + 1 / 4} {1 / 2} (z ^ 2 / 2) :=
  funext fun z => by rw [parabolicCylinderEven_def, mul_assoc]

/-- The odd solution as the prefactor `z e^{−z²/4} Γ(3/2)` times `𝐌(a/2 + ¾, 3/2, ·)` at
`z²/2`. -/
private theorem parabolicCylinderOdd_eq_mul_comp (a : ℂ) :
    parabolicCylinderOdd a = fun z => z * exp (-z ^ 2 / 4) * Gamma (3 / 2) *
      regularizedHGFun {a / 2 + 3 / 4} {3 / 2} (z ^ 2 / 2) :=
  funext fun z => by rw [parabolicCylinderOdd_def]; ring

/-- The derivative of the odd prefactor: `(z e^{−z²/4} Γ(3/2))' = e^{−z²/4} Γ(3/2) (1 − z²/2)`. -/
private theorem hasDerivAt_odd_prefactor (z : ℂ) :
    HasDerivAt (fun z => z * exp (-z ^ 2 / 4) * Gamma (3 / 2))
      (exp (-z ^ 2 / 4) * Gamma (3 / 2) * (1 - z ^ 2 / 2)) z :=
  (((hasDerivAt_id z).mul (hasDerivAt_exp_neg_sq_div_four z)).mul_const _).congr_deriv
    (by simp only [id]; ring)

/-- The even solution is entire in `z`. -/
theorem differentiable_parabolicCylinderEven (a : ℂ) :
    Differentiable ℂ (parabolicCylinderEven a) := by
  rw [parabolicCylinderEven_eq_mul_comp]
  exact fun z => ((hasDerivAt_exp_neg_sq_div_four z).differentiableAt.mul_const _).mul
    ((analyticAt_regularizedHGFun_singleton _ _ _).differentiableAt.comp z
      (hasDerivAt_sq_div_const 2 z).differentiableAt)

/-- The odd solution is entire in `z`. -/
theorem differentiable_parabolicCylinderOdd (a : ℂ) :
    Differentiable ℂ (parabolicCylinderOdd a) := by
  rw [parabolicCylinderOdd_eq_mul_comp]
  exact fun z => (hasDerivAt_odd_prefactor z).differentiableAt.mul
    ((analyticAt_regularizedHGFun_singleton _ _ _).differentiableAt.comp z
      (hasDerivAt_sq_div_const 2 z).differentiableAt)

/-! ### Analyticity of the even and odd solutions in the parameter -/

/-- The even solution `u₁(a, z)` is holomorphic in `(a, z)` jointly; in particular it is jointly
continuous. -/
theorem differentiable_uncurry_parabolicCylinderEven :
    Differentiable ℂ (Function.uncurry parabolicCylinderEven) := by
  have h : Function.uncurry parabolicCylinderEven = fun q : ℂ × ℂ => exp (-q.2 ^ 2 / 4) *
      (Gamma (1 / 2) * regularizedHGFun {q.1 / 2 + 1 / 4} {1 / 2} (q.2 ^ 2 / 2)) :=
    funext fun q => parabolicCylinderEven_def q.1 q.2
  rw [h]
  exact (by fun_prop : Differentiable ℂ fun q : ℂ × ℂ => exp (-q.2 ^ 2 / 4)).mul
    (((by fun_prop : Differentiable ℂ fun q : ℂ × ℂ => q.1 / 2 + 1 / 4).regularizedHGFun_singleton
      (differentiable_const _) (by fun_prop)).const_mul _)

/-- The odd solution `u₂(a, z)` is holomorphic in `(a, z)` jointly; in particular it is jointly
continuous. -/
theorem differentiable_uncurry_parabolicCylinderOdd :
    Differentiable ℂ (Function.uncurry parabolicCylinderOdd) := by
  have h : Function.uncurry parabolicCylinderOdd = fun q : ℂ × ℂ => q.2 * exp (-q.2 ^ 2 / 4) *
      (Gamma (3 / 2) * regularizedHGFun {q.1 / 2 + 3 / 4} {3 / 2} (q.2 ^ 2 / 2)) :=
    funext fun q => parabolicCylinderOdd_def q.1 q.2
  rw [h]
  exact (by fun_prop : Differentiable ℂ fun q : ℂ × ℂ => q.2 * exp (-q.2 ^ 2 / 4)).mul
    (((by fun_prop : Differentiable ℂ fun q : ℂ × ℂ => q.1 / 2 + 3 / 4).regularizedHGFun_singleton
      (differentiable_const _) (by fun_prop)).const_mul _)

/-- `a ↦ u₁(a, z)` is entire, for every `z`. -/
theorem differentiable_parabolicCylinderEven_left (z : ℂ) :
    Differentiable ℂ fun a => parabolicCylinderEven a z :=
  by simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
    differentiable_uncurry_parabolicCylinderEven.comp
      (differentiable_id.prodMk (differentiable_const z))

/-- `a ↦ u₂(a, z)` is entire, for every `z`. -/
theorem differentiable_parabolicCylinderOdd_left (z : ℂ) :
    Differentiable ℂ fun a => parabolicCylinderOdd a z :=
  by simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
    differentiable_uncurry_parabolicCylinderOdd.comp
      (differentiable_id.prodMk (differentiable_const z))

/-- The derivative of the even solution has derivative `(z²/4 + a) u₁(a, z)`: Weber's equation
(DLMF 12.2.2) in `HasDerivAt` form. -/
theorem hasDerivAt_deriv_parabolicCylinderEven (a z : ℂ) :
    HasDerivAt (deriv (parabolicCylinderEven a))
      ((z ^ 2 / 4 + a) * parabolicCylinderEven a z) z := by
  have hp (w : ℂ) : HasDerivAt (fun z => exp (-z ^ 2 / 4) * Gamma (1 / 2))
      (exp (-w ^ 2 / 4) * Gamma (1 / 2) * -(w / 2)) w :=
    ((hasDerivAt_exp_neg_sq_div_four w).mul_const _).congr_deriv (by ring)
  have hp' := hasDerivAt_deriv_of_eventually_hasDerivAt_mul (.of_forall hp)
    ((hasDerivAt_id' z).div_const 2).neg
  have hpa : AnalyticAt ℂ (fun z => exp (-z ^ 2 / 4) * Gamma (1 / 2)) z :=
    ((analyticAt_id.pow 2).neg.div_const.cexp).mul analyticAt_const
  have hK := regularizedHGFun_singleton_ode (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2)
  rw [Function.iterate_succ_apply', Function.iterate_one] at hK
  rw [parabolicCylinderEven_eq_mul_comp]
  refine (hpa.hasDerivAt_deriv_mul_comp analyticAt_sq_div_two
    (analyticAt_regularizedHGFun_singleton _ _ _)).congr_deriv ?_
  rw [hp'.deriv, funext fun w => (hp w).deriv, deriv_sq_div_two, deriv_id'']
  linear_combination 2 * exp (-z ^ 2 / 4) * Gamma (1 / 2) * hK

/-- The derivative of the odd solution has derivative `(z²/4 + a) u₂(a, z)`: Weber's equation
(DLMF 12.2.2) in `HasDerivAt` form. -/
theorem hasDerivAt_deriv_parabolicCylinderOdd (a z : ℂ) :
    HasDerivAt (deriv (parabolicCylinderOdd a))
      ((z ^ 2 / 4 + a) * parabolicCylinderOdd a z) z := by
  have hp' : HasDerivAt (fun z => exp (-z ^ 2 / 4) * Gamma (3 / 2) * (1 - z ^ 2 / 2))
      (exp (-z ^ 2 / 4) * Gamma (3 / 2) * (z ^ 3 / 4 - 3 * z / 2)) z :=
    (((hasDerivAt_exp_neg_sq_div_four z).mul_const _).mul
      ((hasDerivAt_sq_div_const 2 z).const_sub 1)).congr_deriv (by ring)
  have hpa : AnalyticAt ℂ (fun z => z * exp (-z ^ 2 / 4) * Gamma (3 / 2)) z :=
    (analyticAt_id.mul (analyticAt_id.pow 2).neg.div_const.cexp).mul analyticAt_const
  have hK := regularizedHGFun_singleton_ode (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2)
  rw [Function.iterate_succ_apply', Function.iterate_one] at hK
  rw [parabolicCylinderOdd_eq_mul_comp]
  refine (hpa.hasDerivAt_deriv_mul_comp analyticAt_sq_div_two
    (analyticAt_regularizedHGFun_singleton _ _ _)).congr_deriv ?_
  rw [funext fun w => (hasDerivAt_odd_prefactor w).deriv, hp'.deriv, deriv_sq_div_two,
    deriv_id'']
  linear_combination 2 * z * exp (-z ^ 2 / 4) * Gamma (3 / 2) * hK

/-- **Weber's equation** (DLMF 12.2.2) for the even solution:
`u₁''(a, z) = (z²/4 + a) u₁(a, z)` for all complex `a` and `z`. -/
theorem deriv_deriv_parabolicCylinderEven (a z : ℂ) :
    deriv^[2] (parabolicCylinderEven a) z = (z ^ 2 / 4 + a) * parabolicCylinderEven a z := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_parabolicCylinderEven a z).deriv

/-- **Weber's equation** (DLMF 12.2.2) for the odd solution:
`u₂''(a, z) = (z²/4 + a) u₂(a, z)` for all complex `a` and `z`. -/
theorem deriv_deriv_parabolicCylinderOdd (a z : ℂ) :
    deriv^[2] (parabolicCylinderOdd a) z = (z ^ 2 / 4 + a) * parabolicCylinderOdd a z := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_parabolicCylinderOdd a z).deriv

/-- The derivative of a linear combination `c u₁(a, ·) + d u₂(a, ·)` of the even and odd
solutions. -/
theorem deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd (a c d : ℂ) :
    deriv (fun z => c * parabolicCylinderEven a z + d * parabolicCylinderOdd a z) =
      fun z => c * deriv (parabolicCylinderEven a) z + d * deriv (parabolicCylinderOdd a) z :=
  funext fun z => ((((differentiable_parabolicCylinderEven a) z).hasDerivAt.const_mul c).add
    (((differentiable_parabolicCylinderOdd a) z).hasDerivAt.const_mul d)).deriv

/-- **Weber's equation** (DLMF 12.2.2) for every linear combination `c u₁(a, ·) + d u₂(a, ·)` of
the even and odd solutions. -/
theorem deriv_deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd (a c d z : ℂ) :
    deriv^[2] (fun z => c * parabolicCylinderEven a z + d * parabolicCylinderOdd a z) z =
      (z ^ 2 / 4 + a) * (c * parabolicCylinderEven a z + d * parabolicCylinderOdd a z) := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd]
  exact (((hasDerivAt_deriv_parabolicCylinderEven a z).const_mul c).add
    ((hasDerivAt_deriv_parabolicCylinderOdd a z).const_mul d)).deriv.trans (by ring)

/-- The even solution has derivative `0` at the origin: `u₁'(a, 0) = 0`. -/
@[simp]
theorem deriv_parabolicCylinderEven_zero_right (a : ℂ) : deriv (parabolicCylinderEven a) 0 = 0 :=
  Function.Even.deriv_zero (parabolicCylinderEven_neg_right a)

/-- The odd solution has derivative `1` at the origin: `u₂'(a, 0) = 1`. -/
@[simp]
theorem deriv_parabolicCylinderOdd_zero_right (a : ℂ) : deriv (parabolicCylinderOdd a) 0 = 1 := by
  have hΓ : Gamma (3 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have h : HasDerivAt (fun z => z * exp (-z ^ 2 / 4) * Gamma (3 / 2) *
      regularizedHGFun {a / 2 + 3 / 4} {3 / 2} (z ^ 2 / 2)) _ 0 :=
    (hasDerivAt_odd_prefactor 0).mul
      ((analyticAt_regularizedHGFun_singleton _ _ _).differentiableAt.hasDerivAt.comp 0
        (hasDerivAt_sq_div_const 2 0))
  rw [parabolicCylinderOdd_eq_mul_comp, h.deriv]
  simp [regularizedHGFun_zero, regularizedHGFunCoeff_singleton_zero, hΓ]

end TauCeti
