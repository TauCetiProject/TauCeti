/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# Derivatives of trigonometric expressions

The derivative of `t ↦ sin (c t)` is `c cos (c t)` (`TauCeti.deriv_sin_mul`), so for `c ≠ 0`
that of `t ↦ sin (c t) / c` is `cos (c t)` (`TauCeti.deriv_sin_mul_div`). The first and
second derivatives of `t ↦ cos (c t)` are `-c sin (c t)` and `-c² cos (c t)`
(`TauCeti.deriv_cos_mul`, `TauCeti.deriv_deriv_cos_mul`), and the second derivative of
`t ↦ sin (c t)` is `-c² sin (c t)` (`TauCeti.deriv_deriv_sin_mul`). For a `C²` function `ζ`, the
second derivative of `t ↦ ζ(t) cos(k t + θ)` is
`ζ'' cos(k t + θ) - 2 k ζ' sin(k t + θ) - k² ζ cos(k t + θ)` (`TauCeti.iteratedDeriv_two_mul_cos`).
The shifted waves `t ↦ sin (c (t - a))` and `t ↦ cos (c (t - a))` have derivatives
`c cos (c (t - a))` and `-c sin (c (t - a))` (`TauCeti.hasDerivAt_sin_mul_sub`,
`TauCeti.hasDerivAt_cos_mul_sub`). The same holds for a complex frequency `c` and complex
values (`TauCeti.hasDerivAt_csin_mul_sub`, `TauCeti.hasDerivAt_ccos_mul_sub`, with `deriv` in
`TauCeti.deriv_csin_mul_sub`, `TauCeti.deriv_ccos_mul_sub`); the second derivatives are
`-c² sin (c (t - a))` and `-c² cos (c (t - a))` (`TauCeti.deriv_deriv_csin_mul_sub`,
`TauCeti.deriv_deriv_ccos_mul_sub`), and both waves are smooth (`TauCeti.contDiff_csin_mul_sub`,
`TauCeti.contDiff_ccos_mul_sub`). For `c ≠ 0` the wave `sin (c (t - s))` does not vanish
identically on any nonempty open interval (`TauCeti.exists_mem_Ioo_csin_mul_sub_ne_zero`).
Where `cos t ≠ 0`, the first and second derivatives of `log (cos t)` are `-tan t` and
`-(1 / cos t ^ 2)` (`TauCeti.deriv_log_cos`, `TauCeti.iteratedDeriv_two_log_cos`).

The derivative of `z ↦ sin (π z)` at an integer `n` is `π (−1)ⁿ`
(`Complex.hasDerivAt_sin_pi_mul_intCast`, `Complex.deriv_sin_pi_mul_intCast`).

At `0`, the derivative of `cos (t / 2) ^ a * sin (t / 2) ^ b` is `1 / 2` when `b = 1`,
and zero otherwise (`TauCeti.hasDerivAt_cos_half_pow_mul_sin_half_pow_zero`).

The derivative of cotangent is `-1 / sin z ^ 2` away from its poles
(`Complex.hasDerivAt_cot`, `Real.hasDerivAt_cot`), so that of `z ↦ cot (π z)` is
`-π / sin (π z) ^ 2` (`Complex.hasDerivAt_cot_pi_mul`).

For `c : ℂ` with `cosh a < ‖c‖`, the reciprocal `1 / (c - cos z)` is differentiable on the strip
`|Im z| ≤ a` (`Complex.differentiableOn_one_div_sub_cos`).

For every real exponent `p`, the map `(k, θ) ↦ (1 - k² sin² θ) ^ p` is smooth on the open set
`{(k, θ) | k ^ 2 < 1}`, where its base is positive, and its partial derivative in `k` there is
`-2 p k sin² θ (1 - k² sin² θ) ^ (p - 1)`. The exponents `p = -1/2` and `p = 1/2` give the
integrands of Legendre's elliptic integrals of the first and second kind.

Every iterated derivative of `sin` is a translate of `sin` by quarter periods
(`TauCeti.iteratedDeriv_sin_eq_sin_add`), and so is `±sin` or `±cos`. Hence it is bounded by `1`
(`TauCeti.nnnorm_iteratedDeriv_sin_le_one`, `TauCeti.norm_iteratedFDeriv_sin_le_one`), `1`-Lipschitz
(`TauCeti.lipschitzWith_iteratedDeriv_sin`), changes sign under the shift by `π`
(`TauCeti.iteratedDeriv_sin_add_pi`) and attains the absolute value `1`
(`TauCeti.exists_abs_iteratedDeriv_sin_eq_one`).

If `(f² + g²) θ' = f' g - f g'` on `ℝ`, with `f² + g²` nowhere zero, and the polar form
`f = √(f² + g²) sin θ`, `g = √(f² + g²) cos θ` holds at one point, then it holds everywhere
(`TauCeti.eq_sqrt_mul_sin_and_eq_sqrt_mul_cos_of_hasDerivAt`).

Away from `f x = ±1`, the chain rule for `Real.arccos` gives the derivative
`-(1 / √(1 - f x ^ 2)) * f'` of `y ↦ arccos (f y)` (`HasDerivAt.arccos`), the counterpart of
Mathlib's `HasDerivAt.arctan`.

Differentiating Mathlib's `Real.deriv_arctan` twice more gives the second and third derivatives
`-2x / (1 + x²)²` and `(6x² - 2) / (1 + x²)³` of `Real.arctan` (`Real.iteratedDeriv_two_arctan`,
`Real.iteratedDeriv_three_arctan`).
-/

public section

namespace Complex

open scoped Real

/-- `z ↦ sin (π z)` has derivative `π (−1)ⁿ` at an integer `n`. -/
theorem hasDerivAt_sin_pi_mul_intCast (n : ℤ) :
    HasDerivAt (fun z : ℂ ↦ sin (π * z)) (π * (-1) ^ n) n :=
  ((hasDerivAt_id' (n : ℂ)).const_mul (π : ℂ)).csin.congr_deriv <| by
    rw [mul_comm (π : ℂ) n, cos_int_mul_pi]
    ring

/-- The derivative of `z ↦ sin (π z)` at an integer `n` is `π (−1)ⁿ`. -/
theorem deriv_sin_pi_mul_intCast (n : ℤ) :
    deriv (fun z : ℂ => sin (π * z)) n = π * (-1) ^ n :=
  (hasDerivAt_sin_pi_mul_intCast n).deriv

/-- The derivative of the complex cotangent at a point where the sine is nonzero. -/
theorem hasDerivAt_cot {z : ℂ} (hz : sin z ≠ 0) : HasDerivAt cot (-1 / sin z ^ 2) z := by
  have hcot : cot = (fun w ↦ cos w / sin w) := funext cot_eq_cos_div_sin
  rw [hcot]
  refine ((hasDerivAt_cos z).fun_div (hasDerivAt_sin z) hz).congr_deriv ?_
  congr 1
  linear_combination -(sin_sq_add_cos_sq z)

/-- Where `sin (π z) ≠ 0`, the function `w ↦ cot (π w)` has derivative `-π / sin (π z) ^ 2` at
`z`. -/
theorem hasDerivAt_cot_pi_mul {z : ℂ} (hz : sin (π * z) ≠ 0) :
    HasDerivAt (fun w ↦ cot (π * w)) (-π / sin (π * z) ^ 2) z :=
  ((hasDerivAt_cot hz).comp z ((hasDerivAt_id' z).const_mul (π : ℂ))).congr_deriv (by ring)

end Complex

namespace Real

private theorem cot_eq_reflected_tan : cot = fun t ↦ tan (π / 2 - t) :=
  funext fun t ↦ by rw [tan_pi_div_two_sub, tan_inv_eq_cot]

/-- The derivative of real cotangent where the sine is nonzero. -/
theorem hasDerivAt_cot {x : ℝ} (hx : sin x ≠ 0) : HasDerivAt cot (-(sin x ^ 2)⁻¹) x := by
  have hcos : cos (π / 2 - x) ≠ 0 := by rwa [cos_pi_div_two_sub]
  rw [cot_eq_reflected_tan]
  simpa only [cos_pi_div_two_sub, one_div] using
    (hasDerivAt_tan hcos).comp_const_sub (π / 2) x

/-- The derivative function of real cotangent, with value `0` at its poles. -/
@[simp]
theorem deriv_cot (x : ℝ) : deriv cot x = -(sin x ^ 2)⁻¹ := by
  rw [cot_eq_reflected_tan, deriv_comp_const_sub, deriv_tan, cos_pi_div_two_sub, one_div]

/-- The second derivative of `arctan` is `x ↦ -2x / (1 + x²)²`. -/
theorem iteratedDeriv_two_arctan :
    iteratedDeriv 2 arctan = fun x => -(2 * x) / (1 + x ^ 2) ^ 2 := by
  ext x
  have hx : 1 + x ^ 2 ≠ 0 := by positivity
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_arctan]
  refine ((hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_pow 2 x).const_add 1)
    hx).deriv.trans ?_
  field_simp
  ring

/-- The third derivative of `arctan` is `x ↦ (6x² - 2) / (1 + x²)³`. -/
theorem iteratedDeriv_three_arctan :
    iteratedDeriv 3 arctan = fun x => (6 * x ^ 2 - 2) / (1 + x ^ 2) ^ 3 := by
  ext x
  have hx : (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  rw [iteratedDeriv_succ, iteratedDeriv_two_arctan]
  refine ((((hasDerivAt_id' x).const_mul 2).fun_neg).fun_div
    (((hasDerivAt_pow 2 x).const_add 1).fun_pow 2) hx).deriv.trans ?_
  field_simp
  ring

end Real

open Real
open scoped Topology

namespace TauCeti

/-- The derivative at `0` of `cos (t / 2) ^ a * sin (t / 2) ^ b` is `1 / 2` if `b = 1` and `0`
otherwise. -/
theorem hasDerivAt_cos_half_pow_mul_sin_half_pow_zero (a b : ℕ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2) ^ a * Real.sin (t / 2) ^ b)
      (if b = 1 then 1 / 2 else 0) 0 := by
  have hc := ((hasDerivAt_id' (0 : ℝ)).div_const 2).cos
  have hs := ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin
  refine ((hc.pow a).mul (hs.pow b)).congr_deriv ?_
  rcases b with _ | _ | b <;> simp

/-- For every real exponent `p`, the map `(k, θ) ↦ (1 - k² sin² θ) ^ p` is smooth on
`{(k, θ) | k ^ 2 < 1}`. -/
theorem contDiffOn_one_sub_sq_mul_sin_sq_rpow {n : WithTop ℕ∞} (p : ℝ) :
    ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ (1 - z.1 ^ 2 * sin z.2 ^ 2) ^ p)
      {z : ℝ × ℝ | z.1 ^ 2 < 1} :=
  (by fun_prop : ContDiff ℝ n fun z : ℝ × ℝ ↦ 1 - z.1 ^ 2 * sin z.2 ^ 2).contDiffOn
    |>.rpow_const_of_ne fun z hz ↦ (one_sub_mul_sin_sq_pos hz z.2).ne'

/-- The derivative of `t ↦ sin (c t)` is `c cos (c t)`. -/
theorem deriv_sin_mul (c t : ℝ) : deriv (fun s ↦ sin (c * s)) t = c * cos (c * t) := by
  rw [deriv_comp_mul_left (f := sin), Real.deriv_sin, smul_eq_mul]

/-- For `c ≠ 0`, the derivative of `t ↦ sin (c t) / c` is `cos (c t)`. -/
theorem deriv_sin_mul_div {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    deriv (fun s ↦ sin (c * s) / c) t = cos (c * t) := by
  rw [deriv_div_const, deriv_sin_mul, mul_div_cancel_left₀ _ hc]

/-- The derivative of `t ↦ cos (c t)` is `-c sin (c t)`. -/
theorem deriv_cos_mul (c t : ℝ) : deriv (fun s ↦ cos (c * s)) t = -(c * sin (c * t)) := by
  rw [deriv_comp_mul_left (f := cos), Real.deriv_cos, smul_eq_mul, mul_neg]

/-- `t ↦ sin (c (t - a))` has derivative `c cos (c (t - a))`. -/
theorem hasDerivAt_sin_mul_sub (c a t : ℝ) :
    HasDerivAt (fun s ↦ sin (c * (s - a))) (c * cos (c * (t - a))) t := by
  convert (((hasDerivAt_id' t).sub_const a).const_mul c).sin using 1
  ring

/-- `t ↦ cos (c (t - a))` has derivative `-c sin (c (t - a))`. -/
theorem hasDerivAt_cos_mul_sub (c a t : ℝ) :
    HasDerivAt (fun s ↦ cos (c * (s - a))) (-c * sin (c * (t - a))) t := by
  convert (((hasDerivAt_id' t).sub_const a).const_mul c).cos using 1
  ring

/-- The shifted wave `s ↦ cos (c (s - a))` of a real variable with complex frequency `c` has
derivative `-c sin (c (t - a))`. -/
theorem hasDerivAt_ccos_mul_sub (c : ℂ) (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.cos (c * (s - a))) (-c * Complex.sin (c * (t - a))) t := by
  have h : HasDerivAt (fun s : ℝ ↦ c * ((s : ℂ) - a)) c t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.sub_const (a : ℂ)).const_mul c
  exact ((Complex.hasDerivAt_cos _).comp t h).congr_deriv (by ring)

/-- The shifted wave `s ↦ sin (c (s - a))` of a real variable with complex frequency `c` has
derivative `c cos (c (t - a))`. -/
theorem hasDerivAt_csin_mul_sub (c : ℂ) (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.sin (c * (s - a))) (c * Complex.cos (c * (t - a))) t := by
  have h : HasDerivAt (fun s : ℝ ↦ c * ((s : ℂ) - a)) c t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.sub_const (a : ℂ)).const_mul c
  exact ((Complex.hasDerivAt_sin _).comp t h).congr_deriv (by ring)

/-- The shifted wave `t ↦ sin (c (t - s))` of a real variable with complex frequency `c ≠ 0` does
not vanish identically on a nonempty open interval `(a, b)`. -/
theorem exists_mem_Ioo_csin_mul_sub_ne_zero {c : ℂ} (hc : c ≠ 0) {a b : ℝ} (hab : a < b) (s : ℝ) :
    ∃ t ∈ Set.Ioo a b, Complex.sin (c * (t - s)) ≠ 0 := by
  by_contra! h
  obtain ⟨t, ht⟩ := Set.nonempty_Ioo.2 hab
  -- the derivative `c cos (c (t - s))` vanishes too, so `sin` and `cos` have a common zero
  have h0 := (hasDerivAt_csin_mul_sub c s t).unique <|
    (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) h
  have hcos := (mul_eq_zero.1 h0).resolve_left hc
  simpa [h t ht, hcos] using Complex.sin_sq_add_cos_sq (c * (t - s))

/-- The derivative of the shifted wave `s ↦ cos (c (s - a))` of a real variable is
`-c sin (c (t - a))`. -/
theorem deriv_ccos_mul_sub (c : ℂ) (a : ℝ) :
    deriv (fun s : ℝ ↦ Complex.cos (c * (s - a))) = fun t : ℝ ↦ -c * Complex.sin (c * (t - a)) :=
  funext fun t ↦ (hasDerivAt_ccos_mul_sub c a t).deriv

/-- The derivative of the shifted wave `s ↦ sin (c (s - a))` of a real variable is
`c cos (c (t - a))`. -/
theorem deriv_csin_mul_sub (c : ℂ) (a : ℝ) :
    deriv (fun s : ℝ ↦ Complex.sin (c * (s - a))) = fun t : ℝ ↦ c * Complex.cos (c * (t - a)) :=
  funext fun t ↦ (hasDerivAt_csin_mul_sub c a t).deriv

/-- The second derivative of the shifted wave `s ↦ cos (c (s - a))` of a real variable is
`-c² cos (c (t - a))`, so it solves `φ'' + c² φ = 0`. -/
theorem deriv_deriv_ccos_mul_sub (c : ℂ) (a t : ℝ) :
    deriv (deriv fun s : ℝ ↦ Complex.cos (c * (s - a))) t =
      -(c ^ 2 * Complex.cos (c * (t - a))) := by
  rw [deriv_ccos_mul_sub, ((hasDerivAt_csin_mul_sub c a t).const_mul (-c)).deriv]
  ring

/-- The second derivative of the shifted wave `s ↦ sin (c (s - a))` of a real variable is
`-c² sin (c (t - a))`, so it solves `φ'' + c² φ = 0`. -/
theorem deriv_deriv_csin_mul_sub (c : ℂ) (a t : ℝ) :
    deriv (deriv fun s : ℝ ↦ Complex.sin (c * (s - a))) t =
      -(c ^ 2 * Complex.sin (c * (t - a))) := by
  rw [deriv_csin_mul_sub, ((hasDerivAt_ccos_mul_sub c a t).const_mul c).deriv]
  ring

/-- The shifted wave `s ↦ cos (c (s - a))` of a real variable is smooth. -/
theorem contDiff_ccos_mul_sub (c : ℂ) (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun s : ℝ ↦ Complex.cos (c * (s - a))) :=
  (Complex.contDiff_cos.restrict_scalars ℝ).comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.sub contDiff_const))

/-- The shifted wave `s ↦ sin (c (s - a))` of a real variable is smooth. -/
theorem contDiff_csin_mul_sub (c : ℂ) (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun s : ℝ ↦ Complex.sin (c * (s - a))) :=
  (Complex.contDiff_sin.restrict_scalars ℝ).comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.sub contDiff_const))

/-- The second derivative of `t ↦ cos (c t)` is `-c² cos (c t)`. -/
theorem deriv_deriv_cos_mul (c t : ℝ) :
    deriv (deriv fun s ↦ cos (c * s)) t = -(c ^ 2 * cos (c * t)) := by
  have hderiv : (deriv fun s ↦ cos (c * s)) = fun s ↦ -(c * sin (c * s)) :=
    funext (deriv_cos_mul c)
  rw [hderiv, deriv.fun_neg, deriv_const_mul _ (by fun_prop), deriv_comp_mul_left (f := sin),
    Real.deriv_sin, smul_eq_mul]
  ring

/-- The second derivative of `t ↦ sin (c t)` is `-c² sin (c t)`. -/
theorem deriv_deriv_sin_mul (c t : ℝ) :
    deriv (deriv fun s ↦ sin (c * s)) t = -(c ^ 2 * sin (c * t)) := by
  rw [funext (deriv_sin_mul c), deriv_const_mul _ (by fun_prop), deriv_cos_mul]
  ring

/-- The second derivative of a `C²` function modulated by a cosine, `t ↦ ζ(t) cos(k t + θ)`, is
`ζ'' cos(k t + θ) - 2 k ζ' sin(k t + θ) - k² ζ cos(k t + θ)`. -/
theorem iteratedDeriv_two_mul_cos {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 2 ζ) (k θ t : ℝ) :
    iteratedDeriv 2 (fun t => ζ t * cos (k * t + θ)) t =
      iteratedDeriv 2 ζ t * cos (k * t + θ) -
        2 * k * (deriv ζ t * sin (k * t + θ)) - k ^ 2 * (ζ t * cos (k * t + θ)) := by
  have hζ1 : Differentiable ℝ ζ := hζ.differentiable two_ne_zero
  have hζ2 : Differentiable ℝ (deriv ζ) :=
    (hζ.iterate_deriv' 1 1).differentiable one_ne_zero
  have hc (t : ℝ) : HasDerivAt (fun t => k * t + θ) k t := by
    simpa using ((hasDerivAt_id' t).const_mul k).add_const θ
  have hd : deriv (fun t => ζ t * cos (k * t + θ)) =
      fun t => deriv ζ t * cos (k * t + θ) - k * (ζ t * sin (k * t + θ)) := by
    ext t
    refine ((hζ1 t).hasDerivAt.mul (hc t).cos).deriv.trans ?_
    ring
  have hd2 := ((hζ2 t).hasDerivAt.mul (hc t).cos).sub
    (((hζ1 t).hasDerivAt.mul (hc t).sin).const_mul k)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, iteratedDeriv_succ, iteratedDeriv_one]
  refine hd2.deriv.trans ?_
  ring

/-- For `k ^ 2 < 1` and every real exponent `p`, the derivative in `k` of
`(1 - k² sin² θ) ^ p` is `-2 p k sin² θ (1 - k² sin² θ) ^ (p - 1)`. -/
theorem hasDerivAt_one_sub_sq_mul_sin_sq_rpow {k : ℝ} (hk : k ^ 2 < 1) (p θ : ℝ) :
    HasDerivAt (fun k ↦ (1 - k ^ 2 * sin θ ^ 2) ^ p)
      (-(2 * p * k * sin θ ^ 2 * (1 - k ^ 2 * sin θ ^ 2) ^ (p - 1))) k := by
  have h := (((hasDerivAt_pow 2 k).mul_const (sin θ ^ 2)).const_sub 1).rpow_const
    (p := p) (Or.inl (one_sub_mul_sin_sq_pos hk θ).ne')
  exact h.congr_deriv (by push_cast; ring)

/-- The derivative of `log (cos t)` is `-tan t` wherever the cosine is nonzero. -/
theorem deriv_log_cos {t : ℝ} (hc : cos t ≠ 0) :
    deriv (fun s : ℝ ↦ log (cos s)) t = -tan t := by
  simpa [Real.tan_eq_sin_div_cos, neg_div] using ((Real.hasDerivAt_cos t).log hc).deriv

/-- The second derivative of `log (cos t)` is `-(1 / cos t ^ 2)` wherever the cosine is nonzero. -/
theorem iteratedDeriv_two_log_cos {t : ℝ} (hc : cos t ≠ 0) :
    iteratedDeriv 2 (fun s : ℝ ↦ log (cos s)) t = -(1 / cos t ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hne : ∀ᶠ s in 𝓝 t, cos s ≠ 0 :=
    Real.continuous_cos.continuousAt.eventually_ne hc
  have heq : deriv (fun s : ℝ ↦ log (cos s)) =ᶠ[𝓝 t] fun s ↦ -tan s :=
    hne.mono fun s hs ↦ deriv_log_cos hs
  rw [heq.deriv_eq]
  exact (Real.hasDerivAt_tan hc).neg.deriv

/-- Every iterated derivative of `sin` has `‖·‖₊` at most `1`. -/
theorem nnnorm_iteratedDeriv_sin_le_one (n : ℕ) (x : ℝ) : ‖iteratedDeriv n sin x‖₊ ≤ 1 := by
  simpa [← NNReal.coe_le_coe] using abs_iteratedDeriv_sin_le_one n x

/-- Every iterated Fréchet derivative of `sin` has norm at most `1`. -/
theorem norm_iteratedFDeriv_sin_le_one (n : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ n sin x‖ ≤ 1 := by
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using abs_iteratedDeriv_sin_le_one n x

/-- Every iterated derivative of `sin` is `1`-Lipschitz. -/
theorem lipschitzWith_iteratedDeriv_sin (n : ℕ) : LipschitzWith 1 (iteratedDeriv n sin) :=
  lipschitzWith_of_nnNorm_deriv_le (differentiable_iteratedDeriv_sin n) fun x ↦ by
    simpa [iteratedDeriv_succ] using nnnorm_iteratedDeriv_sin_le_one (n + 1) x

/-- The `n`-th derivative of `sin` is its translate by `n` quarter periods. -/
theorem iteratedDeriv_sin_eq_sin_add (n : ℕ) (x : ℝ) :
    iteratedDeriv n sin x = sin (x + n * (π / 2)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, deriv_comp_add_const, Real.deriv_sin, ← sin_add_pi_div_two]
    push_cast
    congr 1
    ring

/-- Every iterated derivative of `sin` changes sign under the shift by `π`. -/
theorem iteratedDeriv_sin_add_pi (n : ℕ) (x : ℝ) :
    iteratedDeriv n sin (x + π) = -iteratedDeriv n sin x := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp [sin_add_pi, cos_add_pi]

/-- Every iterated derivative of `sin` attains the absolute value `1`. -/
theorem exists_abs_iteratedDeriv_sin_eq_one (n : ℕ) : ∃ x, |iteratedDeriv n sin x| = 1 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ⟨π / 2, by simp⟩
  · exact ⟨0, by simp⟩

/-- **Polar form along a curve.** Let `f`, `g`, `θ` be differentiable on `ℝ` with `f² + g²`
nowhere zero and `(f² + g²) θ' = f' g - f g'`, the derivative of the angle of the point `(g, f)`.
If `f = r sin θ` and `g = r cos θ` hold at one point `x₀`, with `r = √(f² + g²)`, then they hold
everywhere. -/
theorem eq_sqrt_mul_sin_and_eq_sqrt_mul_cos_of_hasDerivAt {f g θ f' g' θ' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hθ : ∀ x, HasDerivAt θ (θ' x) x) (h : ∀ x, f x ^ 2 + g x ^ 2 ≠ 0)
    (hθ' : ∀ x, (f x ^ 2 + g x ^ 2) * θ' x = f' x * g x - f x * g' x) {x₀ : ℝ}
    (hf₀ : f x₀ = √(f x₀ ^ 2 + g x₀ ^ 2) * sin (θ x₀))
    (hg₀ : g x₀ = √(f x₀ ^ 2 + g x₀ ^ 2) * cos (θ x₀)) (x : ℝ) :
    f x = √(f x ^ 2 + g x ^ 2) * sin (θ x) ∧ g x = √(f x ^ 2 + g x ^ 2) * cos (θ x) := by
  have hr (y : ℝ) : √(f y ^ 2 + g y ^ 2) ≠ 0 :=
    sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) (h y).symm)
  have hr2 (y : ℝ) : √(f y ^ 2 + g y ^ 2) ^ 2 = f y ^ 2 + g y ^ 2 := sq_sqrt (by positivity)
  -- For every shift `α`, the function `(f cos (θ + α) - g sin (θ + α)) / r` is constant.
  have key (α y : ℝ) :
      (f y * cos (θ y + α) - g y * sin (θ y + α)) / √(f y ^ 2 + g y ^ 2) =
        (f x₀ * cos (θ x₀ + α) - g x₀ * sin (θ x₀ + α)) / √(f x₀ ^ 2 + g x₀ ^ 2) := by
    have hd (y : ℝ) := (((hf y).mul ((hθ y).add_const α).cos).sub
      ((hg y).mul ((hθ y).add_const α).sin)).div ((hf y).sqrt_sq_add_sq (hg y) (h y)) (hr y)
    refine is_const_of_deriv_eq_zero (f := fun y ↦
      (f y * cos (θ y + α) - g y * sin (θ y + α)) / √(f y ^ 2 + g y ^ 2))
      (fun y ↦ (hd y).differentiableAt) (fun y ↦ (hd y).deriv.trans ?_) y x₀
    have h1 := hθ' y
    have h2 := hr2 y
    have h3 := hr y
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination (cos (θ y + α) * f' y - sin (θ y + α) * g' y) * h2 -
      (f y * sin (θ y + α) + g y * cos (θ y + α)) * (h1 + θ' y * h2)
  have hc := key 0 x
  have hs := key (-(π / 2)) x
  simp only [add_zero, ← sub_eq_add_neg, cos_sub_pi_div_two, sin_sub_pi_div_two] at hc hs
  rw [div_eq_div_iff (hr x) (hr x₀)] at hc hs
  have h5 := sin_sq_add_cos_sq (θ x₀)
  have h6 := sin_sq_add_cos_sq (θ x)
  -- At `x₀` the two constants are `0` and `1`.
  have hc' : f x * cos (θ x) - g x * sin (θ x) = 0 :=
    mul_right_cancel₀ (hr x₀) <| by
      linear_combination hc + √(f x ^ 2 + g x ^ 2) * (cos (θ x₀) * hf₀ - sin (θ x₀) * hg₀)
  have hs' : f x * sin (θ x) + g x * cos (θ x) = √(f x ^ 2 + g x ^ 2) :=
    mul_right_cancel₀ (hr x₀) <| by
      linear_combination hs + √(f x ^ 2 + g x ^ 2) *
        (sin (θ x₀) * hf₀ + cos (θ x₀) * hg₀ + √(f x₀ ^ 2 + g x₀ ^ 2) * h5)
  exact ⟨by linear_combination sin (θ x) * hs' + cos (θ x) * hc' - f x * h6,
    by linear_combination cos (θ x) * hs' - sin (θ x) * hc' - g x * h6⟩

/-- A finite sum of cosines has derivative zero at `0`. -/
theorem hasDerivAt_sum_mul_ccos_zero {ι : Type*} [Fintype ι] (v : ι → ℂ) (f : ι → ℂ) :
    HasDerivAt (fun z ↦ ∑ i, v i * Complex.cos (f i * z)) 0 0 := by
  have h (i : ι) : HasDerivAt (fun z ↦ v i * Complex.cos (f i * z)) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (f i)).ccos).const_mul (v i)
  simpa using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ h i

/-- The derivative at `0` of a finite sum of sines. -/
theorem hasDerivAt_sum_mul_csin_zero {ι : Type*} [Fintype ι] (v : ι → ℂ) (f : ι → ℂ) :
    HasDerivAt (fun z ↦ ∑ i, v i * Complex.sin (f i * z)) (∑ i, v i * f i) 0 := by
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (f i)).csin).const_mul (v i)

end TauCeti

namespace Complex

/-- The reciprocal `1 / (c - cos z)` is differentiable on `|Im z| ≤ a` if `cosh a < ‖c‖`. -/
theorem differentiableOn_one_div_sub_cos {c : ℂ} {a : ℝ} (ha : Real.cosh a < ‖c‖) :
    DifferentiableOn ℂ (fun z ↦ 1 / (c - cos z)) {z | |z.im| ≤ a} :=
  DifferentiableOn.fun_div (differentiableOn_const _) (by fun_prop)
    (fun _ hz ↦ norm_pos_iff.mp ((sub_pos.mpr ha).trans_le (norm_sub_cosh_le_norm_sub_cos c hz)))

end Complex

/-- **The chain rule for `Real.arccos`.** If `f` has derivative `f'` at `x` and `f x ≠ ±1`, then
`y ↦ arccos (f y)` has derivative `-(1 / √(1 - f x ^ 2)) * f'` at `x`. The `Real.arccos`
counterpart of Mathlib's `HasDerivAt.arctan`. -/
theorem HasDerivAt.arccos {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h₁ : f x ≠ -1)
    (h₂ : f x ≠ 1) : HasDerivAt (fun y ↦ Real.arccos (f y)) (-(1 / √(1 - f x ^ 2)) * f') x :=
  (Real.hasDerivAt_arccos h₁ h₂).comp x hf
