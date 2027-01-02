/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Derivative.Basic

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
* `TauCeti.legendreEquation_of_hypergeometricEquation_sq`,
  `TauCeti.legendreEquation_of_hypergeometricEquation_sq_odd`: the associated Legendre equation in
  the variable `z²`. The substitution `w = (1 − z²)^{−μ/2} v` turns it into
  `(1 − z²) v′′ − 2 (1 − μ) z v′ + (ν + μ) (ν − μ + 1) v = 0`, which becomes the hypergeometric
  equation at `z²` with `c = 1/2` for `v(z) = u(z²)` and with `c = 3/2` for `v(z) = z u(z²)`
  (DLMF 14.3.13, 14.3.14); these give the Ferrers function of the second kind.
* `TauCeti.legendreEquation_of_hypergeometricEquation_inv_sq`: the substitution `t = z⁻²` for the
  associated Legendre equation on `ℂ \ (-∞, 1]` (DLMF 14.3.7).
* `TauCeti.legendreEquation_of_eq_zero_of_one_sub_sq_notMem_slitPlane`: a function vanishing on
  the rays `(−∞, −1]` and `[1, ∞)` satisfies the associated Legendre equation there.
* `Complex.legendreEquation_even`, `Complex.legendreEquation_odd`: the even and the odd solution.

## References

* NIST *Digital Library of Mathematical Functions*, 14.29.1, 14.2.2, 14.3.13, 14.3.14 and 15.10.1,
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

/-! ### The associated Legendre equation in the variable `z²` -/

section Sq

open scoped ComplexOrder

/-- The substitution `w = (1 - z²)^{-μ/2} v` turns the associated Legendre operator of degree `ν`
and order `μ` into `(1 - z²)^{-μ/2}` times the Gegenbauer-type operator
`(1 - z²) v'' - 2 (1 - μ) z v' + (ν + μ) (ν - μ + 1) v`, at every point of the doubly cut plane
where `v` is analytic. -/
private theorem legendreEquation_one_sub_sq_cpow_mul {ν μ z : ℂ} {v : ℂ → ℂ}
    (hz : 1 - z ^ 2 ∈ slitPlane) (hv : AnalyticAt ℂ v z) :
    let w : ℂ → ℂ := fun y => (1 - y ^ 2) ^ (-μ / 2) * v y
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
        (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z =
      (1 - z ^ 2) ^ (-μ / 2) * ((1 - z ^ 2) * deriv^[2] v z - 2 * (1 - μ) * z * deriv v z +
        (ν + μ) * (ν - μ + 1) * v z) := by
  intro w
  have hz₀ : 1 - z ^ 2 ≠ 0 := slitPlane_ne_zero hz
  set q : ℂ → ℂ := fun y => (1 - y ^ 2) ^ (-μ / 2)
  -- The prefactor `q` has the logarithmic derivative `μ y / (1 - y²)` near `z`.
  have hq : ∀ᶠ y in 𝓝 z, HasDerivAt q (q y * (μ * y / (1 - y ^ 2))) y := by
    filter_upwards [(by fun_prop : Continuous fun y : ℂ => 1 - y ^ 2).continuousAt.eventually_mem
      (isOpen_slitPlane.mem_nhds hz)] with y hy
    refine (((hasDerivAt_pow 2 y).const_sub 1).cpow_const hy).congr_deriv ?_
    rw [cpow_sub _ _ (slitPlane_ne_zero hy), cpow_one]
    simp only [q]
    field_simp [slitPlane_ne_zero hy]
    ring
  have hℓ : HasDerivAt (fun y : ℂ => μ * y / (1 - y ^ 2))
      (μ * (1 + z ^ 2) / (1 - z ^ 2) ^ 2) z := by
    refine (((hasDerivAt_id' z).const_mul μ).fun_div ((hasDerivAt_pow 2 z).const_sub 1)
      hz₀).congr_deriv ?_
    field_simp
    ring
  -- The product rule for `w = q v`, once near `z` and once more at `z`.
  have hev : deriv w =ᶠ[𝓝 z] fun y => q y * (μ * y / (1 - y ^ 2)) * v y + q y * deriv v y := by
    filter_upwards [hq, hv.eventually_analyticAt] with y hqy hvy
    exact (hqy.mul hvy.differentiableAt.hasDerivAt).deriv
  have h2 := (((hq.self_of_nhds.fun_mul hℓ).fun_mul hv.differentiableAt.hasDerivAt).fun_add
    (hq.self_of_nhds.fun_mul hv.deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq hev
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [h2.deriv, hev.self_of_nhds]
  simp only [w, q]
  field_simp
  ring

/-- On the two real rays `(-∞, -1]` and `[1, ∞)`, where `1 - z²` leaves the slit plane, a function
that vanishes on these rays has vanishing first and second derivatives there (each point is a
limit of other points of the rays), so it satisfies the associated Legendre equation there. -/
theorem legendreEquation_of_eq_zero_of_one_sub_sq_notMem_slitPlane {ν μ z : ℂ}
    {w : ℂ → ℂ} (hw : ∀ y : ℂ, 1 - y ^ 2 ∉ slitPlane → w y = 0) (hz : 1 - z ^ 2 ∉ slitPlane) :
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  -- Every point `y` of the rays is the limit of the points `s y`, `s > 1`, of the rays.
  have hR (y : ℂ) (hy : 1 - y ^ 2 ∉ slitPlane) : ∃ᶠ t in 𝓝[≠] y, 1 - t ^ 2 ∉ slitPlane := by
    have hy₀ : y ≠ 0 := by
      rintro rfl
      exact hy (by simp [one_mem_slitPlane])
    have hlim : Tendsto (fun s : ℝ => (s : ℂ) * y) (𝓝[>] 1) (𝓝[≠] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        simpa using ((continuous_ofReal.mul continuous_const).tendsto (1 : ℝ) (f := fun s : ℝ =>
          (s : ℂ) * y))
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
        intro h
        apply hy₀
        have : ((s : ℂ) - 1) * y = 0 := by linear_combination Set.mem_singleton_iff.1 h
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (by exact_mod_cast hs.ne'))
    refine hlim.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [mem_slitPlane_iff_not_le_zero, not_not] at hy ⊢
    have h1 : ((1 - s ^ 2 : ℝ) : ℂ) ≤ 0 := by
      exact_mod_cast (by nlinarith : (1 : ℝ) - s ^ 2 ≤ 0)
    have h2 : ((s ^ 2 : ℝ) : ℂ) * (1 - y ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast sq_nonneg s) hy
    convert add_nonpos h1 h2 using 1
    push_cast
    ring
  have h1 (y : ℂ) (hy : 1 - y ^ 2 ∉ slitPlane) : deriv w y = 0 :=
    deriv_zero_of_frequently_const (c := 0) ((hR y hy).mono fun t ht => hw t ht)
  have h2 : deriv (deriv w) z = 0 :=
    deriv_zero_of_frequently_const (c := 0) ((hR z hz).mono fun t ht => h1 t ht)
  rw [Function.iterate_succ_apply, Function.iterate_one, h2, h1 z hz, hw z hz]
  ring

/-- **The associated Legendre equation from the hypergeometric equation in `z²`**, even case
(DLMF 14.3.13, 15.10.1). Let `1 - z²` lie in the slit plane, and let `u` be analytic at `t = z²`
and solve the hypergeometric equation `t (1 - t) u'' + (c - (a + b + 1) t) u' - a b u = 0` there,
with `a = -ν/2 - μ/2`, `b = ν/2 - μ/2 + 1/2` and `c = 1/2`. Then
`w(z) = (1 - z²)^{-μ/2} u(z²)` solves the associated Legendre equation
`(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0` at `z`. -/
theorem legendreEquation_of_hypergeometricEquation_sq {ν μ z : ℂ} {u : ℂ → ℂ}
    (hz : 1 - z ^ 2 ∈ slitPlane) (hu : AnalyticAt ℂ u (z ^ 2))
    (h : z ^ 2 * (1 - z ^ 2) * deriv^[2] u (z ^ 2) +
        (1 / 2 - (-ν / 2 - μ / 2 + (ν / 2 - μ / 2 + 1 / 2) + 1) * z ^ 2) * deriv u (z ^ 2) -
        (-ν / 2 - μ / 2) * (ν / 2 - μ / 2 + 1 / 2) * u (z ^ 2) = 0) :
    let w : ℂ → ℂ := fun y => (1 - y ^ 2) ^ (-μ / 2) * u (y ^ 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  have hv : AnalyticAt ℂ (fun y => u (y ^ 2)) z := hu.comp_of_eq (by fun_prop) rfl
  refine (legendreEquation_one_sub_sq_cpow_mul (ν := ν) hz hv).trans ?_
  -- The chain rule for `v(y) = u(y²)`: `v' = 2 y u'(y²)` and `v'' = 4 y² u''(y²) + 2 u'(y²)`.
  have hsq : AnalyticAt ℂ (fun y : ℂ => y ^ 2) z := by fun_prop
  have h1 := (analyticAt_const (v := (1 : ℂ))).deriv_mul_comp_eventuallyEq hsq hu
  have h2 := (analyticAt_const (v := (1 : ℂ))).hasDerivAt_deriv_mul_comp hsq hu
  have hd : deriv (fun y : ℂ => y ^ 2) = fun y => 2 * y := funext fun y => by simp
  simp only [one_mul, zero_mul, zero_add, mul_zero, deriv_const', hd, deriv_const_mul_id'] at h1 h2
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at h ⊢
  rw [h2.deriv, h1.self_of_nhds]
  linear_combination 4 * (1 - z ^ 2) ^ (-μ / 2) * h

/-- **The associated Legendre equation from the hypergeometric equation in `z²`**, odd case
(DLMF 14.3.14, 15.10.1). Let `1 - z²` lie in the slit plane, and let `u` be analytic at `t = z²`
and solve the hypergeometric equation `t (1 - t) u'' + (c - (a + b + 1) t) u' - a b u = 0` there,
with `a = 1/2 - ν/2 - μ/2`, `b = ν/2 - μ/2 + 1` and `c = 3/2`. Then
`w(z) = z (1 - z²)^{-μ/2} u(z²)` solves the associated Legendre equation
`(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0` at `z`. -/
theorem legendreEquation_of_hypergeometricEquation_sq_odd {ν μ z : ℂ} {u : ℂ → ℂ}
    (hz : 1 - z ^ 2 ∈ slitPlane) (hu : AnalyticAt ℂ u (z ^ 2))
    (h : z ^ 2 * (1 - z ^ 2) * deriv^[2] u (z ^ 2) +
        (3 / 2 - (1 / 2 - ν / 2 - μ / 2 + (ν / 2 - μ / 2 + 1) + 1) * z ^ 2) * deriv u (z ^ 2) -
        (1 / 2 - ν / 2 - μ / 2) * (ν / 2 - μ / 2 + 1) * u (z ^ 2) = 0) :
    let w : ℂ → ℂ := fun y => y * (1 - y ^ 2) ^ (-μ / 2) * u (y ^ 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  have hv : AnalyticAt ℂ (fun y => y * u (y ^ 2)) z :=
    analyticAt_id.mul (hu.comp_of_eq (by fun_prop) rfl)
  have hw : (fun y : ℂ => y * (1 - y ^ 2) ^ (-μ / 2) * u (y ^ 2)) =
      fun y => (1 - y ^ 2) ^ (-μ / 2) * (y * u (y ^ 2)) := funext fun y => by ring
  rw [hw]
  refine (legendreEquation_one_sub_sq_cpow_mul (ν := ν) hz hv).trans ?_
  -- The chain rule for `v(y) = y u(y²)`: `v' = u(y²) + 2 y² u'(y²)` and
  -- `v'' = 4 y³ u''(y²) + 6 y u'(y²)`.
  have hsq : AnalyticAt ℂ (fun y : ℂ => y ^ 2) z := by fun_prop
  have hid : AnalyticAt ℂ (fun y : ℂ => y) z := analyticAt_id
  have h1 := hid.deriv_mul_comp_eventuallyEq hsq hu
  have h2 := hid.hasDerivAt_deriv_mul_comp hsq hu
  have hd : deriv (fun y : ℂ => y ^ 2) = fun y => 2 * y := funext fun y => by simp
  simp only [one_mul, mul_one, deriv_id'', deriv_const', hd, deriv_const_mul_id'] at h1 h2
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at h ⊢
  rw [h2.deriv, h1.self_of_nhds]
  linear_combination 4 * z * (1 - z ^ 2) ^ (-μ / 2) * h

end Sq

/-! ### The substitution `t = z⁻²` -/

/-- The logarithmic derivative of `(z - 1)^{μ/2} (z + 1)^{μ/2} z^{-(ν+μ+1)}`. -/
private theorem hasDerivAt_sub_one_cpow_mul_add_one_cpow_mul_cpow (ν μ : ℂ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    HasDerivAt (fun y => (y - 1) ^ (μ / 2) * (y + 1) ^ (μ / 2) * y ^ (-(ν + μ + 1)))
      ((z - 1) ^ (μ / 2) * (z + 1) ^ (μ / 2) * z ^ (-(ν + μ + 1)) *
        (μ * z / (z ^ 2 - 1) - (ν + μ + 1) / z)) z := by
  have hz₀ := mem_slitPlane_of_sub_one_mem_slitPlane hz
  refine ((hasDerivAt_sub_one_cpow_mul_add_one_cpow (μ / 2) hz).fun_mul
    ((hasDerivAt_id' z).cpow_const hz₀)).congr_deriv ?_
  rw [cpow_sub _ _ (slitPlane_ne_zero hz₀), cpow_one]
  ring

/-- **The associated Legendre equation in the variable `z⁻²`** (DLMF 14.21.1, 14.3.7, 15.10.1). Let
`z` lie in the cut plane `ℂ \ (-∞, 1]`, and let `u` be analytic at `t = z⁻²` and solve the
hypergeometric equation `t (1 - t) u′′ + (c - (a + b + 1) t) u′ - a b u = 0` there, with
`a = ν/2 + μ/2 + 1`, `b = ν/2 + μ/2 + 1/2`, `c = ν + 3/2`. Then
`w(z) = (z - 1)^{μ/2} (z + 1)^{μ/2} z^{-(ν+μ+1)} u(z⁻²)` solves the associated Legendre equation
`(1 - z²) w′′ - 2 z w′ + (ν (ν + 1) - μ² / (1 - z²)) w = 0` at `z`. -/
theorem legendreEquation_of_hypergeometricEquation_inv_sq {ν μ z : ℂ} {u : ℂ → ℂ}
    (hz : z - 1 ∈ slitPlane) (hu : AnalyticAt ℂ u ((z ^ 2)⁻¹))
    (h : (z ^ 2)⁻¹ * (1 - (z ^ 2)⁻¹) * deriv^[2] u ((z ^ 2)⁻¹) +
        (ν + 3 / 2 - (ν / 2 + μ / 2 + 1 + (ν / 2 + μ / 2 + 1 / 2) + 1) * (z ^ 2)⁻¹) *
          deriv u ((z ^ 2)⁻¹) -
        (ν / 2 + μ / 2 + 1) * (ν / 2 + μ / 2 + 1 / 2) * u ((z ^ 2)⁻¹) = 0) :
    let w : ℂ → ℂ := fun y =>
      (y - 1) ^ (μ / 2) * (y + 1) ^ (μ / 2) * y ^ (-(ν + μ + 1)) * u ((y ^ 2)⁻¹)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  intro w
  have hz₀ := slitPlane_ne_zero (mem_slitPlane_of_sub_one_mem_slitPlane hz)
  have hz₁ := slitPlane_ne_zero (add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz)
  have hz' : z ^ 2 - 1 ≠ 0 := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
    exact mul_ne_zero (slitPlane_ne_zero hz) hz₁
  have : 1 - z ^ 2 ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
  have hp := (isOpen_setOf_sub_one_mem_slitPlane.eventually_mem hz).mono fun _ hy =>
    hasDerivAt_sub_one_cpow_mul_add_one_cpow_mul_cpow ν μ hy
  have hpa := analyticAt_iff_eventually_differentiableAt.2 (hp.mono fun _ hy => hy.differentiableAt)
  have hφa : AnalyticAt ℂ (fun y : ℂ => (y ^ 2)⁻¹) z :=
    AnalyticAt.inv (by fun_prop) (pow_ne_zero 2 hz₀)
  have hℓ : HasDerivAt (fun y : ℂ => μ * y / (y ^ 2 - 1) - (ν + μ + 1) / y)
      (-μ * (z ^ 2 + 1) / (z ^ 2 - 1) ^ 2 + (ν + μ + 1) / z ^ 2) z := by
    refine ((((hasDerivAt_id' z).const_mul μ).fun_div
      ((hasDerivAt_pow 2 z).sub_const 1) hz').fun_sub
      ((hasDerivAt_const z (ν + μ + 1)).fun_div (hasDerivAt_id' z) hz₀)).congr_deriv ?_
    field_simp
    ring
  have hφ {y : ℂ} (hy : y ≠ 0) : HasDerivAt (fun y : ℂ => (y ^ 2)⁻¹) (-2 / y ^ 3) y := by
    refine ((hasDerivAt_pow 2 y).fun_inv (pow_ne_zero 2 hy)).congr_deriv ?_
    field_simp
    ring
  have hφ' : HasDerivAt (deriv fun y : ℂ => (y ^ 2)⁻¹) (6 / z ^ 4) z := by
    have hd : HasDerivAt (fun y : ℂ => -2 / y ^ 3) (6 / z ^ 4) z := by
      refine ((hasDerivAt_const z (-2 : ℂ)).fun_div (hasDerivAt_pow 3 z)
        (pow_ne_zero 3 hz₀)).congr_deriv ?_
      field_simp
      ring
    exact hd.congr_of_eventuallyEq ((eventually_ne_nhds hz₀).mono fun y hy => (hφ hy).deriv)
  rw [Function.iterate_succ_apply, Function.iterate_one] at h ⊢
  simp only [w]
  rw [(hpa.hasDerivAt_deriv_mul_comp hφa hu).deriv,
    (hpa.deriv_mul_comp_eventuallyEq hφa hu).self_of_nhds]
  beta_reduce
  rw [(hasDerivAt_deriv_of_eventually_hasDerivAt_mul hp hℓ).deriv, hp.self_of_nhds.deriv,
    (hφ hz₀).deriv, hφ'.deriv]
  linear_combination (norm := skip)
    -4 / z ^ 2 * ((z - 1) ^ (μ / 2) * (z + 1) ^ (μ / 2) * z ^ (-(ν + μ + 1))) * h
  field_simp
  ring

end TauCeti

namespace Complex

local notation "𝐅" => regularizedGaussHypergeometric

/-! ### The even and the odd solution of the associated Legendre equation -/

/-- The even solution `(1 - z²)^{-μ/2} 𝐅(-ν/2 - μ/2, ν/2 - μ/2 + 1/2; 1/2; z²)` of the associated
Legendre equation, for all `ν` and `μ`. Off the doubly cut plane the function has the junk value
`0`, so the identity holds with totalized derivatives. -/
theorem legendreEquation_even (ν μ z : ℂ) :
    let w : ℂ → ℂ := fun y ↦
      (1 - y ^ 2) ^ (-μ / 2) * 𝐅 (-ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1 / 2) (1 / 2) (y ^ 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  by_cases hz : 1 - z ^ 2 ∈ slitPlane
  · have key := TauCeti.legendreEquation_of_hypergeometricEquation_sq (ν := ν) (μ := μ) hz
      (analyticOnNhd_regularizedGaussHypergeometric _ _ _ _ hz)
      (regularizedGaussHypergeometric_hypergeometricEquation _ _ _ hz)
    exact key
  · exact TauCeti.legendreEquation_of_eq_zero_of_one_sub_sq_notMem_slitPlane
      (fun y hy ↦ by simp [hy]) hz

/-- The odd solution `z (1 - z²)^{-μ/2} 𝐅(1/2 - ν/2 - μ/2, ν/2 - μ/2 + 1; 3/2; z²)` of the
associated Legendre equation, for all `ν` and `μ`. Off the doubly cut plane the function has the
junk value `0`, so the identity holds with totalized derivatives. -/
theorem legendreEquation_odd (ν μ z : ℂ) :
    let w : ℂ → ℂ := fun y ↦
      (1 - y ^ 2) ^ (-μ / 2) *
        (y * 𝐅 (1 / 2 - ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1) (3 / 2) (y ^ 2))
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  by_cases hz : 1 - z ^ 2 ∈ slitPlane
  · have key := TauCeti.legendreEquation_of_hypergeometricEquation_sq_odd (ν := ν) (μ := μ) hz
      (analyticOnNhd_regularizedGaussHypergeometric _ _ _ _ hz)
      (regularizedGaussHypergeometric_hypergeometricEquation _ _ _ hz)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using key
  · exact TauCeti.legendreEquation_of_eq_zero_of_one_sub_sq_notMem_slitPlane
      (fun y hy ↦ by simp [hy]) hz

end Complex
