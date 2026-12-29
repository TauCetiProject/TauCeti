/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Derivative.Basic
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch

/-!
# The generalized associated Legendre equation

The generalized associated Legendre equation (DLMF 14.29.1) of degree `ν` and orders `μ₁`, `μ₂` is

`(1 − z²) w′′ − 2 z w′ + (ν (ν + 1) − μ₁² / (2 (1 − z)) − μ₂² / (2 (1 + z))) w = 0`.

It is Riemann's equation with singular points `1`, `−1`, `∞` and exponent pairs `{±½μ₁}`,
`{±½μ₂}`, `{ν + 1, −ν}`. With the variable `t = (1 − z)/2` and the prefactor
`(1 − z)^{−μ₁/2} (1 + z)^{−μ₂/2}` it becomes the hypergeometric equation (DLMF 15.10.1) with
parameters `a = ν + 1 − ½(μ₁ + μ₂)`, `b = −ν − ½(μ₁ + μ₂)`, `c = 1 − μ₁`. Hence, with
`𝐅 = Complex.regularizedGaussHypergeometric` (the principal branch),

`w(z) = (1 − z)^{−μ₁/2} (1 + z)^{−μ₂/2} 𝐅(ν + 1 − ½(μ₁ + μ₂), −ν − ½(μ₁ + μ₂); 1 − μ₁; (1 − z)/2)`

solves the equation on the doubly cut plane `1 − z, 1 + z ∈ slitPlane`, as does the function
with `μ₁` replaced by `−μ₁`. With equal orders `μ₁ = μ₂ = μ` the equation is the associated
Legendre equation (DLMF 14.2.2).

## Main results

* `AnalyticAt.generalizedLegendreEquation_mul_comp_of_hypergeometricEquation`: if `u` solves the
  hypergeometric equation with the parameters above at `(1 − z)/2` and the prefactor `p` has the
  logarithmic derivative `μ₁ / (2 (1 − z)) − μ₂ / (2 (1 + z))` near `z`, then `p(z) u((1 − z)/2)`
  solves 14.29.1 at `z`; the prefactor may be any branch, such as the one of the associated
  Legendre function of the first kind on the cut plane `ℂ \ (−∞, 1]`.
* `TauCeti.generalizedLegendreEquation_of_hypergeometricEquation`: the case of the prefactor
  `(1 − z)^{−μ₁/2} (1 + z)^{−μ₂/2}`.
* `Complex.generalizedLegendre_solution`: the principal-branch solution of DLMF 14.29.1.
  On the additional real ray `(−∞, −1]`, `w` vanishes identically, so both `deriv w` and
  `deriv^[2] w` vanish there.
* `TauCeti.generalizedLegendreEquation_self_iff`: with equal orders, 14.29.1 is the associated
  Legendre equation.

## References

* NIST *Digital Library of Mathematical Functions*, 14.29.1, 14.2.2 and 15.10.1,
  <https://dlmf.nist.gov/14.29>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 5 §12.
-/

public section

noncomputable section

open Complex Filter
open scoped Topology

namespace AnalyticAt

/-- **The generalized associated Legendre equation from the hypergeometric equation**, for any
prefactor with the right logarithmic derivative (DLMF 14.29.1, 15.10.1). Let `z ≠ ±1`, let `p`
satisfy `p′(y) = p(y) (μ₁ / (2 (1 − y)) − μ₂ / (2 (1 + y)))` for `y` near `z`, and let `u` be
analytic at `t = (1 − z)/2` and solve the hypergeometric equation
`t (1 − t) u′′ + (c − (a + b + 1) t) u′ − a b u = 0` there, with `a = ν + 1 − ½(μ₁ + μ₂)`,
`b = −ν − ½(μ₁ + μ₂)`, `c = 1 − μ₁`. Then `w(z) = p(z) u((1 − z)/2)` solves the generalized
associated Legendre equation
`(1 − z²) w′′ − 2 z w′ + (ν (ν + 1) − μ₁² / (2 (1 − z)) − μ₂² / (2 (1 + z))) w = 0` at `z`.

The prefactor `(1 − z)^{−μ₁/2} (1 + z)^{−μ₂/2}` of
`TauCeti.generalizedLegendreEquation_of_hypergeometricEquation` is one such `p`; so is
`((z + 1) / (z − 1))^{μ/2}` with `μ₁ = μ`, `μ₂ = −μ` on the cut plane `ℂ \ (−∞, 1]`, which is the
prefactor of the associated Legendre function of the first kind. -/
theorem generalizedLegendreEquation_mul_comp_of_hypergeometricEquation {ν μ₁ μ₂ z : ℂ}
    {p u : ℂ → ℂ} (hu : AnalyticAt ℂ u ((1 - z) / 2)) (hz₁ : 1 - z ≠ 0) (hz₂ : 1 + z ≠ 0)
    (hp : ∀ᶠ y in 𝓝 z, HasDerivAt p (p y * (μ₁ / (2 * (1 - y)) - μ₂ / (2 * (1 + y)))) y)
    (h : (1 - z) / 2 * (1 - (1 - z) / 2) * deriv^[2] u ((1 - z) / 2) +
        (1 - μ₁ - (ν + 1 - (μ₁ + μ₂) / 2 + (-ν - (μ₁ + μ₂) / 2) + 1) * ((1 - z) / 2)) *
          deriv u ((1 - z) / 2) -
        (ν + 1 - (μ₁ + μ₂) / 2) * (-ν - (μ₁ + μ₂) / 2) * u ((1 - z) / 2) = 0) :
    let w : ℂ → ℂ := fun z => p z * u ((1 - z) / 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ₁ ^ 2 / (2 * (1 - z)) - μ₂ ^ 2 / (2 * (1 + z))) * w z = 0 := by
  intro w
  have hpa : AnalyticAt ℂ p z :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 (hp.mono fun _ hy => hy.differentiableAt)
  -- The logarithmic derivative of `p` and its derivative.
  have hℓ : HasDerivAt (fun y : ℂ => μ₁ / (2 * (1 - y)) - μ₂ / (2 * (1 + y)))
      (μ₁ / (2 * (1 - z) ^ 2) + μ₂ / (2 * (1 + z) ^ 2)) z := by
    refine (((hasDerivAt_const z μ₁).fun_div (((hasDerivAt_id' z).const_sub 1).const_mul 2)
      (mul_ne_zero two_ne_zero hz₁)).fun_sub ((hasDerivAt_const z μ₂).fun_div
      (((hasDerivAt_id' z).const_add 1).const_mul 2) (mul_ne_zero two_ne_zero hz₂))).congr_deriv ?_
    field_simp
    ring
  have hφa : AnalyticAt ℂ (fun y => (1 - y) / 2) z :=
    (analyticAt_const.sub analyticAt_id).div_const
  have hφ : deriv (fun y : ℂ => (1 - y) / 2) = fun _ => -1 / 2 :=
    funext fun y => (((hasDerivAt_id' y).const_sub 1).div_const 2).deriv
  rw [Function.iterate_succ_apply, Function.iterate_one] at h ⊢
  -- Unfold only the local abbreviation `w` to expose the product for the chain rule.
  change (1 - z ^ 2) * deriv (deriv (fun y => p y * u ((1 - y) / 2))) z - _ + _ = 0
  rw [(hpa.hasDerivAt_deriv_mul_comp hφa hu).deriv,
    (hpa.deriv_mul_comp_eventuallyEq hφa hu).self_of_nhds]
  beta_reduce
  rw [(TauCeti.hasDerivAt_deriv_of_eventually_hasDerivAt_mul hp hℓ).deriv,
    hp.self_of_nhds.deriv, hφ]
  simp only [deriv_const, w]
  linear_combination (norm := skip) p z * h
  field_simp [hz₁, hz₂]
  ring

end AnalyticAt

namespace TauCeti

/-- **The generalized associated Legendre equation from the hypergeometric equation**
(DLMF 14.29.1, 15.10.1). Let `1 − z` and `1 + z` lie in the slit plane, and let `u` be analytic at
`t = (1 − z)/2` and solve the hypergeometric equation
`t (1 − t) u′′ + (c − (a + b + 1) t) u′ − a b u = 0` there, with `a = ν + 1 − ½(μ₁ + μ₂)`,
`b = −ν − ½(μ₁ + μ₂)`, `c = 1 − μ₁`. Then `w(z) = (1 − z)^{−μ₁/2} (1 + z)^{−μ₂/2} u((1 − z)/2)`
solves the generalized associated Legendre equation
`(1 − z²) w′′ − 2 z w′ + (ν (ν + 1) − μ₁² / (2 (1 − z)) − μ₂² / (2 (1 + z))) w = 0` at `z`. -/
theorem generalizedLegendreEquation_of_hypergeometricEquation {ν μ₁ μ₂ z : ℂ} {u : ℂ → ℂ}
    (hz₁ : 1 - z ∈ slitPlane) (hz₂ : 1 + z ∈ slitPlane) (hu : AnalyticAt ℂ u ((1 - z) / 2))
    (h : (1 - z) / 2 * (1 - (1 - z) / 2) * deriv^[2] u ((1 - z) / 2) +
        (1 - μ₁ - (ν + 1 - (μ₁ + μ₂) / 2 + (-ν - (μ₁ + μ₂) / 2) + 1) * ((1 - z) / 2)) *
          deriv u ((1 - z) / 2) -
        (ν + 1 - (μ₁ + μ₂) / 2) * (-ν - (μ₁ + μ₂) / 2) * u ((1 - z) / 2) = 0) :
    let w : ℂ → ℂ := fun z => (1 - z) ^ (-μ₁ / 2) * (1 + z) ^ (-μ₂ / 2) * u ((1 - z) / 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ₁ ^ 2 / (2 * (1 - z)) - μ₂ ^ 2 / (2 * (1 + z))) * w z = 0 := by
  refine hu.generalizedLegendreEquation_mul_comp_of_hypergeometricEquation (slitPlane_ne_zero hz₁)
    (slitPlane_ne_zero hz₂) ?_ h
  -- The prefactor `(1 − y)^{−μ₁/2} (1 + y)^{−μ₂/2}` has the required logarithmic derivative.
  have hslit : ∀ᶠ y in 𝓝 z, 1 - y ∈ slitPlane ∧ 1 + y ∈ slitPlane :=
    ((continuous_const.sub continuous_id).continuousAt.eventually_mem
      (isOpen_slitPlane.mem_nhds hz₁)).and
      ((continuous_const.add continuous_id).continuousAt.eventually_mem
        (isOpen_slitPlane.mem_nhds hz₂))
  filter_upwards [hslit] with y ⟨hy₁, hy₂⟩
  refine ((((hasDerivAt_id' y).const_sub 1).cpow_const hy₁).fun_mul
    (((hasDerivAt_id' y).const_add 1).cpow_const hy₂)).congr_deriv ?_
  rw [cpow_sub _ _ (slitPlane_ne_zero hy₁), cpow_sub _ _ (slitPlane_ne_zero hy₂), cpow_one,
    cpow_one]
  field_simp [slitPlane_ne_zero hy₁, slitPlane_ne_zero hy₂]
  ring

end TauCeti

namespace Complex

/-- **A solution of the generalized associated Legendre equation on the doubly cut plane**
(DLMF 14.29.1). On the doubly cut plane `1 − z, 1 + z ∈ slitPlane`, the function
`w(z) = (1 − z)^{−μ₁/2} (1 + z)^{−μ₂/2} 𝐅(ν + 1 − ½(μ₁ + μ₂), −ν − ½(μ₁ + μ₂); 1 − μ₁; (1 − z)/2)`
solves `(1 − z²) w′′ − 2 z w′ + (ν (ν + 1) − μ₁² / (2 (1 − z)) − μ₂² / (2 (1 + z))) w = 0`, for
all complex `ν`, `μ₁`, `μ₂`; here `𝐅 = regularizedGaussHypergeometric` is the principal branch of
the regularized Gauss hypergeometric function and the powers are principal. The statement assumes
only `1 − z ∈ slitPlane`. On the cut `(−∞, −1]`, `w`, `deriv w` and `deriv^[2] w` all vanish.
These values do not assert complex differentiability on the cut.

Replacing `μ₁` by `−μ₁` gives the companion solution
`(1 − z)^{μ₁/2} (1 + z)^{−μ₂/2} 𝐅(ν + 1 − ½(μ₂ − μ₁), −ν − ½(μ₂ − μ₁); 1 + μ₁; (1 − z)/2)`
of the same equation, which depends on `μ₁` only through `μ₁²`. The two solutions are linearly
dependent for `μ₁ ∈ ℤ` and coincide for `μ₁ = 0`. -/
theorem generalizedLegendre_solution (ν μ₁ μ₂ : ℂ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) :
    let w : ℂ → ℂ := fun z => (1 - z) ^ (-μ₁ / 2) * (1 + z) ^ (-μ₂ / 2) *
      regularizedGaussHypergeometric (ν + 1 - (μ₁ + μ₂) / 2) (-ν - (μ₁ + μ₂) / 2) (1 - μ₁)
        ((1 - z) / 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ₁ ^ 2 / (2 * (1 - z)) - μ₂ ^ 2 / (2 * (1 + z))) * w z = 0 := by
  intro w
  by_cases hz₂ : 1 + z ∈ slitPlane
  · -- The argument `(1 − z)/2` lies in the cut plane of `𝐅` because `1 + z ∈ slitPlane`.
    have ht : 1 - (1 - z) / 2 ∈ slitPlane := one_sub_one_sub_div_two_mem_slitPlane_iff.2 hz₂
    exact TauCeti.generalizedLegendreEquation_of_hypergeometricEquation hz₁ hz₂
      (analyticOnNhd_regularizedGaussHypergeometric _ _ _ _ ht)
      (regularizedGaussHypergeometric_hypergeometricEquation _ _ _ ht)
  -- On the real ray `(−∞, −1]`, the zero extension of `𝐅` makes `w` vanish. Its zeros
  -- accumulate at each point of the ray, so `deriv w` vanishes there. Applying the same
  -- argument to `deriv w` gives `deriv^[2] w = 0` on the ray.
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, x ≤ -1 ∧ (x : ℂ) = z := by
    rw [mem_slitPlane_iff_not_le_zero, not_not, le_def] at hz₂
    simp only [add_re, one_re, zero_re, add_im, one_im, zero_im, zero_add] at hz₂
    exact ⟨z.re, by linarith [hz₂.1],
      Complex.ext (ofReal_re _) ((ofReal_im _).trans hz₂.2.symm)⟩
  have hw (t : ℝ) (ht : t ≤ -1) : w t = 0 := by
    have h : 1 - (1 - (t : ℂ)) / 2 ∉ slitPlane := by
      rw [one_sub_one_sub_div_two_mem_slitPlane_iff, ← ofReal_one, ← ofReal_add,
        ofReal_mem_slitPlane]
      linarith
    simp only [w, regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane h, mul_zero]
  have hlim (t : ℝ) : Tendsto ofReal (𝓝[<] t) (𝓝[≠] (t : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ hs =>
      ofReal_injective.ne (ne_of_lt hs)
  have hw' (t : ℝ) (ht : t ≤ -1) : deriv w t = 0 :=
    deriv_zero_of_frequently_const (c := 0) ((hlim t).frequently
      ((eventually_mem_nhdsWithin.mono fun s hs => hw s (le_trans (le_of_lt hs) ht)).frequently))
  have hw'' : deriv (deriv w) x = 0 :=
    deriv_zero_of_frequently_const (c := 0) ((hlim x).frequently
      ((eventually_mem_nhdsWithin.mono fun s hs => hw' s (le_trans (le_of_lt hs) hx)).frequently))
  rw [Function.iterate_succ_apply, Function.iterate_one, hw x hx, hw' x hx, hw'']
  ring

end Complex

namespace TauCeti

/-- **Equal orders** (DLMF 14.29.1, 14.2.2). For `z ≠ ±1`, the generalized associated Legendre
equation with `μ₁ = μ₂ = μ` is the associated Legendre equation
`(1 − z²) w′′ − 2 z w′ + (ν (ν + 1) − μ² / (1 − z²)) w = 0`. -/
theorem generalizedLegendreEquation_self_iff {ν μ z : ℂ} {w : ℂ → ℂ} (hz₁ : 1 - z ≠ 0)
    (hz₂ : 1 + z ≠ 0) :
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
        (ν * (ν + 1) - μ ^ 2 / (2 * (1 - z)) - μ ^ 2 / (2 * (1 + z))) * w z = 0 ↔
      (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
        (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  have hz : 1 - z ^ 2 ≠ 0 := by
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
    exact mul_ne_zero hz₁ hz₂
  rw [sub_sub, show μ ^ 2 / (2 * (1 - z)) + μ ^ 2 / (2 * (1 + z)) = μ ^ 2 / (1 - z ^ 2) by
    field_simp; ring]

end TauCeti
