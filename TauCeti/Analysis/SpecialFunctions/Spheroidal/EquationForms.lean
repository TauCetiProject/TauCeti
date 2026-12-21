/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Other forms of the spheroidal equation

The spheroidal differential equation (DLMF 30.2.1) is
`(1 - z²) w'' - 2z w' + (λ + γ²(1 - z²) - μ²/(1 - z²)) w = 0`. This file proves, as identities
between differential expressions, that the standard substitutions turn it into its other forms:

* **the Liouville form** (DLMF 30.2.2–30.2.3): with `z = cos t` and `w = (sin t)^{-1/2} g`,
  `g'' + (λ + 1/4 + γ² sin² t + (1/4 - μ²)/sin² t) g` is `(sin t)^{1/2}` times the left side of
  30.2.1 at `cos t`;
* **the form in `ζ = γz`** (DLMF 30.2.4): for `γ ≠ 0` and `v(ζ) = w(ζ/γ)`,
  `(ζ² - γ²) v'' + 2ζ v' + (ζ² - λ - γ² - γ²μ²/(ζ² - γ²)) v` at `ζ = γz` is minus the left side of
  30.2.1 at `z`;
* **Mathieu's equation** (DLMF §30.2(iii)): for `μ² = 1/4` the Liouville form is Mathieu's
  equation `g'' + (a - 2q cos 2t) g = 0` with `a = λ + 1/4 + γ²/2` and `q = γ²/4`;
* **Legendre's equation** (DLMF §30.2(iii)): for `γ = 0` and `λ = ν(ν + 1)`, 30.2.1 is the
  associated Legendre equation, in the form of `TauCeti/Analysis/SpecialFunctions/Legendre/`.

The equations are written out explicitly with Mathlib's `deriv`; no predicate is introduced.

## Main statements

* `TauCeti.spheroidal_liouville_form`: the Liouville form 30.2.2 under 30.2.3.
* `TauCeti.spheroidal_zeta_form`: the form 30.2.4 in `ζ = γz`.
* `TauCeti.spheroidal_mathieu_form`: Mathieu's equation at `μ² = 1/4`.
* `TauCeti.spheroidal_legendre_form`: Legendre's equation at `γ = 0`.

## References

* *NIST Digital Library of Mathematical Functions*, equations 30.2.1–30.2.4 and §30.2(iii).
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, §8.6.3, p. 161.

The computation is adapted from the prior formalization lean-DLMF of B. Braams
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Spheroidal/Basic/Equation.lean`
(`isSpheroidalLiouvilleSolution_of_isSpheroidalSolutionOn`,
`isSpheroidalZetaSolution_of_isSpheroidalSolutionOn`, `spheroidalLiouville_coeff_mathieu`),
restated here as pointwise identities without the source's solution predicates.
-/

public section

open Complex Filter Topology

namespace TauCeti

/-- The derivative of `(sin t)^{1/2}` where `sin t` lies in the slit plane. -/
private theorem hasDerivAt_sin_cpow_half {t : ℂ} (ht : sin t ∈ slitPlane) :
    HasDerivAt (fun s ↦ sin s ^ (1 / 2 : ℂ)) (sin t ^ (1 / 2 : ℂ) * (cos t / (2 * sin t))) t := by
  refine ((hasDerivAt_sin t).cpow_const ht).congr_deriv ?_
  rw [Complex.cpow_sub _ _ (slitPlane_ne_zero ht), Complex.cpow_one]
  field_simp

/-- The first derivative of `g(s) = (sin s)^{1/2} w(cos s)` near `t`. -/
private theorem deriv_sin_cpow_half_mul_comp_cos {w : ℂ → ℂ} {t : ℂ} (hw : AnalyticAt ℂ w (cos t))
    (ht : sin t ∈ slitPlane) :
    deriv (fun s ↦ sin s ^ (1 / 2 : ℂ) * w (cos s)) =ᶠ[𝓝 t] fun s ↦ sin s ^ (1 / 2 : ℂ) *
      (cos s / (2 * sin s) * w (cos s) - sin s * deriv w (cos s)) := by
  filter_upwards [continuous_sin.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds ht),
    (continuous_cos.tendsto t).eventually hw.eventually_analyticAt] with s hs hws
  exact (((hasDerivAt_sin_cpow_half hs).fun_mul
    (hws.differentiableAt.hasDerivAt.comp s (hasDerivAt_cos s))).deriv).trans
    (by simp only [Function.comp_apply]; ring)

/-- **The Liouville form** (DLMF 30.2.2, 30.2.3): for `w` analytic at `cos t` and `sin t` in the
slit plane, `g(s) = (sin s)^{1/2} w(cos s)` satisfies
`g''(t) + (λ + 1/4 + γ² sin² t + (1/4 - μ²)/sin² t) g(t) = (sin t)^{1/2} E(cos t)`, where `E` is
the left side of the spheroidal equation 30.2.1. In particular `w` solves 30.2.1 at `cos t`
exactly when `g` solves 30.2.2 at `t`. -/
theorem spheroidal_liouville_form (lam γ2 μ : ℂ) {w : ℂ → ℂ} {t : ℂ}
    (hw : AnalyticAt ℂ w (cos t)) (ht : sin t ∈ slitPlane) :
    deriv (deriv fun s ↦ sin s ^ (1 / 2 : ℂ) * w (cos s)) t +
        (lam + 1 / 4 + γ2 * sin t ^ 2 + (1 / 4 - μ ^ 2) / sin t ^ 2) *
          (sin t ^ (1 / 2 : ℂ) * w (cos t)) =
      sin t ^ (1 / 2 : ℂ) * ((1 - cos t ^ 2) * deriv (deriv w) (cos t) -
        2 * cos t * deriv w (cos t) +
          (lam + γ2 * (1 - cos t ^ 2) - μ ^ 2 / (1 - cos t ^ 2)) * w (cos t)) := by
  have hs := slitPlane_ne_zero ht
  have hq : HasDerivAt (fun s ↦ cos s / (2 * sin s))
      ((-sin t * (2 * sin t) - cos t * (2 * cos t)) / (2 * sin t) ^ 2) t :=
    (hasDerivAt_cos t).div ((hasDerivAt_sin t).const_mul 2) (mul_ne_zero two_ne_zero hs)
  have hW := hw.differentiableAt.hasDerivAt.comp t (hasDerivAt_cos t)
  have hW' := hw.deriv.differentiableAt.hasDerivAt.comp t (hasDerivAt_cos t)
  have h := (hasDerivAt_sin_cpow_half ht).mul ((hq.mul hW).sub ((hasDerivAt_sin t).mul hW'))
  rw [(h.congr_of_eventuallyEq (deriv_sin_cpow_half_mul_comp_cos hw ht)).deriv,
    show 1 - cos t ^ 2 = sin t ^ 2 by linear_combination -sin_sq_add_cos_sq t]
  simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp
  linear_combination (-4 * sin t ^ (1 / 2 : ℂ) * w (cos t)) * sin_sq_add_cos_sq t

/-- **Mathieu's equation** (DLMF §30.2(iii); Kristensson §8.6.3, p. 161): for `μ² = 1/4`, the
Liouville form of 30.2.1 is Mathieu's equation `g'' + (a - 2q cos 2t) g = 0` with
`a = λ + 1/4 + γ²/2` and `q = γ²/4`: for `g(s) = (sin s)^{1/2} w(cos s)`,
`g''(t) + (a - 2q cos 2t) g(t) = (sin t)^{1/2} E(cos t)`, where `E` is the left side of the
spheroidal equation 30.2.1. -/
theorem spheroidal_mathieu_form (lam γ2 : ℂ) {μ : ℂ} (hμ : μ ^ 2 = 1 / 4) {w : ℂ → ℂ} {t : ℂ}
    (hw : AnalyticAt ℂ w (cos t)) (ht : sin t ∈ slitPlane) :
    deriv (deriv fun s ↦ sin s ^ (1 / 2 : ℂ) * w (cos s)) t +
        (lam + 1 / 4 + γ2 / 2 - 2 * (γ2 / 4) * cos (2 * t)) *
          (sin t ^ (1 / 2 : ℂ) * w (cos t)) =
      sin t ^ (1 / 2 : ℂ) * ((1 - cos t ^ 2) * deriv (deriv w) (cos t) -
        2 * cos t * deriv w (cos t) +
          (lam + γ2 * (1 - cos t ^ 2) - μ ^ 2 / (1 - cos t ^ 2)) * w (cos t)) := by
  rw [← spheroidal_liouville_form lam γ2 μ hw ht, hμ, sub_self, zero_div, add_zero, cos_two_mul]
  linear_combination -γ2 * (sin t ^ (1 / 2 : ℂ) * w (cos t)) * sin_sq_add_cos_sq t

/-- **The form in `ζ = γz`** (DLMF 30.2.4): for `γ ≠ 0` and `v(ζ) = w(ζ/γ)`, the left side
`(ζ² - γ²) v'' + 2ζ v' + (ζ² - λ - γ² - γ²μ²/(ζ² - γ²)) v` of 30.2.4 at `ζ = γz` is minus the
left side of the spheroidal equation 30.2.1 at `z`, with `γ²` in place of `γ2`. -/
theorem spheroidal_zeta_form (lam μ : ℂ) {γ : ℂ} (hγ : γ ≠ 0) (w : ℂ → ℂ) (z : ℂ) :
    ((γ * z) ^ 2 - γ ^ 2) * deriv (deriv fun ζ ↦ w (ζ / γ)) (γ * z) +
        2 * (γ * z) * deriv (fun ζ ↦ w (ζ / γ)) (γ * z) +
          ((γ * z) ^ 2 - lam - γ ^ 2 - γ ^ 2 * μ ^ 2 / ((γ * z) ^ 2 - γ ^ 2)) * w (γ * z / γ) =
      -((1 - z ^ 2) * deriv (deriv w) z - 2 * z * deriv w z +
        (lam + γ ^ 2 * (1 - z ^ 2) - μ ^ 2 / (1 - z ^ 2)) * w z) := by
  have hv (f : ℂ → ℂ) : (fun ζ ↦ f (ζ / γ)) = fun ζ ↦ f (γ⁻¹ * ζ) := by
    simp only [div_eq_inv_mul]
  have hd (f : ℂ → ℂ) : deriv (fun ζ ↦ f (ζ / γ)) = fun ζ ↦ γ⁻¹ * deriv f (ζ / γ) := by
    funext ζ
    rw [hv, deriv_comp_mul_left, smul_eq_mul, div_eq_inv_mul]
  have hz : γ * z / γ = z := by field_simp
  simp only [hd, deriv_const_mul_field', hz]
  rw [show (γ * z) ^ 2 - γ ^ 2 = γ ^ 2 * (z ^ 2 - 1) by ring,
    show 1 - z ^ 2 = -(z ^ 2 - 1) by ring, div_neg, mul_div_mul_left _ _ (pow_ne_zero 2 hγ)]
  field_simp
  ring

/-- **Legendre's equation** (DLMF §30.2(iii)): for `γ = 0` and `λ = ν(ν + 1)`, the spheroidal
equation 30.2.1 is the associated Legendre equation
`(1 - z²) w'' - 2z w' + (ν(ν + 1) - μ²/(1 - z²)) w = 0`, in the form of
`TauCeti.hasDerivAt_one_sub_sq_mul_wronskian_of_legendreEquation`. -/
theorem spheroidal_legendre_form (ν μ : ℂ) (w : ℂ → ℂ) (z : ℂ) :
    (1 - z ^ 2) * deriv (deriv w) z - 2 * z * deriv w z +
        (ν * (ν + 1) + 0 * (1 - z ^ 2) - μ ^ 2 / (1 - z ^ 2)) * w z =
      (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
        (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z := by
  rw [zero_mul, add_zero, Function.iterate_succ_apply', Function.iterate_one]

end TauCeti
