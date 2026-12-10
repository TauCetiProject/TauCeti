/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# The generalized associated Legendre equation

The generalized associated Legendre equation (DLMF 14.29.1) of degree `ν` and orders `μ₁`, `μ₂` is

`(1 − z²) w′′ − 2 z w′ + (ν (ν + 1) − μ₁² / (2 (1 − z)) − μ₂² / (2 (1 + z))) w = 0`.

It is Riemann's equation with singular points `1`, `−1`, `∞` and exponent pairs `{±½μ₁}`,
`{±½μ₂}`, `{ν + 1, −ν}`. With the variable `t = (1 − z)/2` and the prefactor
`(1 − z)^{−μ₁/2} (1 + z)^{−μ₂/2}` it becomes the hypergeometric equation (DLMF 15.10.1) with
parameters `a = ν + 1 − ½(μ₁ + μ₂)`, `b = −ν − ½(μ₁ + μ₂)`, `c = 1 − μ₁`. Hence, with
`𝐅 = Complex.regularizedGaussHGFun` (the sum of the hypergeometric series, so for
`‖1 − z‖ < 2`),

`w(z) = (1 − z)^{−μ₁/2} (1 + z)^{−μ₂/2} 𝐅(ν + 1 − ½(μ₁ + μ₂), −ν − ½(μ₁ + μ₂); 1 − μ₁; (1 − z)/2)`

solves the equation where `1 − z ∈ slitPlane` and `‖1 − z‖ < 2` (a part of the doubly cut plane
`1 − z, 1 + z ∈ slitPlane`), and so does the function with `μ₁` replaced by `−μ₁`. The
continuation of `𝐅` off the disk, which would give the solution on the whole doubly cut plane, is
not used here. With equal orders `μ₁ = μ₂ = μ` the equation is the associated Legendre equation
(DLMF 14.2.2).

## Main results

* `TauCeti.generalizedLegendreEquation_of_hypergeometricEquation`: if `u` solves the
  hypergeometric equation with the parameters above at `(1 − z)/2`, then
  `(1 − z)^{−μ₁/2} (1 + z)^{−μ₂/2} u((1 − z)/2)` solves 14.29.1 at `z`.
* `Complex.generalizedLegendre_solution_of_norm_lt_two`,
  `Complex.generalizedLegendre_solution_neg_of_norm_lt_two`: the two solutions built from
  `regularizedGaussHGFun` (DLMF 14.29.1).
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

namespace TauCeti

/-- The first derivative of `(1 − y)^α (1 + y)^β u((1 − y)/2)` on the doubly cut plane, where `u`
is differentiable at `(1 − y)/2`. -/
private theorem hasDerivAt_cpow_mul_cpow_mul_comp {α β y : ℂ} {u : ℂ → ℂ}
    (hy₁ : 1 - y ∈ slitPlane) (hy₂ : 1 + y ∈ slitPlane)
    (hu : DifferentiableAt ℂ u ((1 - y) / 2)) :
    HasDerivAt (fun x => (1 - x) ^ α * (1 + x) ^ β * u ((1 - x) / 2))
      ((1 - y) ^ (α - 1) * (1 + y) ^ (β - 1) * ((β * (1 - y) - α * (1 + y)) * u ((1 - y) / 2) -
        (1 - y) * (1 + y) / 2 * deriv u ((1 - y) / 2))) y := by
  have ht : HasDerivAt (fun x : ℂ => (1 - x) / 2) (-1 / 2) y :=
    ((hasDerivAt_id' y).const_sub 1).div_const 2
  have h₁ := ((hasDerivAt_id' y).const_sub 1).cpow_const (c := α) hy₁
  have h₂ := ((hasDerivAt_id' y).const_add 1).cpow_const (c := β) hy₂
  have h₃ : HasDerivAt (fun x => u ((1 - x) / 2)) (deriv u ((1 - y) / 2) * (-1 / 2)) y :=
    hu.hasDerivAt.comp y ht
  refine ((h₁.fun_mul h₂).fun_mul h₃).congr_deriv ?_
  rw [← mul_cpow_sub_one (slitPlane_ne_zero hy₁) α, ← mul_cpow_sub_one (slitPlane_ne_zero hy₂) β]
  ring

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
  intro w
  set α := -μ₁ / 2
  set β := -μ₂ / 2
  have hz₁₀ := slitPlane_ne_zero hz₁
  have hz₂₀ := slitPlane_ne_zero hz₂
  have ht : HasDerivAt (fun x : ℂ => (1 - x) / 2) (-1 / 2) z :=
    ((hasDerivAt_id' z).const_sub 1).div_const 2
  -- near `z`, both factors stay on the cut plane and `u` stays analytic
  have hev : ∀ᶠ y in 𝓝 z, 1 - y ∈ slitPlane ∧ 1 + y ∈ slitPlane ∧
      AnalyticAt ℂ u ((1 - y) / 2) :=
    ((continuous_const.sub continuous_id).continuousAt.eventually_mem
        (isOpen_slitPlane.mem_nhds hz₁)).and
      (((continuous_const.add continuous_id).continuousAt.eventually_mem
        (isOpen_slitPlane.mem_nhds hz₂)).and
        (ht.continuousAt.eventually hu.eventually_analyticAt))
  have hd : deriv w =ᶠ[𝓝 z] fun y => (1 - y) ^ (α - 1) * (1 + y) ^ (β - 1) *
      ((β * (1 - y) - α * (1 + y)) * u ((1 - y) / 2) -
        (1 - y) * (1 + y) / 2 * deriv u ((1 - y) / 2)) := by
    filter_upwards [hev] with y hy
    exact (hasDerivAt_cpow_mul_cpow_mul_comp hy.1 hy.2.1 hy.2.2.differentiableAt).deriv
  have h₁ := ((hasDerivAt_id' z).const_sub 1).cpow_const (c := α - 1) hz₁
  have h₂ := ((hasDerivAt_id' z).const_add 1).cpow_const (c := β - 1) hz₂
  have hu₁ : HasDerivAt (fun x => u ((1 - x) / 2)) (deriv u ((1 - z) / 2) * (-1 / 2)) z :=
    hu.differentiableAt.hasDerivAt.comp z ht
  have hu₂ : HasDerivAt (fun x => deriv u ((1 - x) / 2))
      (deriv (deriv u) ((1 - z) / 2) * (-1 / 2)) z :=
    hu.deriv.differentiableAt.hasDerivAt.comp (h₂ := deriv u) z ht
  have hR := ((((hasDerivAt_id' z).const_sub 1).const_mul β).fun_sub
      (((hasDerivAt_id' z).const_add 1).const_mul α)).fun_mul hu₁ |>.fun_sub
    (((((hasDerivAt_id' z).const_sub 1).fun_mul ((hasDerivAt_id' z).const_add 1)).div_const
      2).fun_mul hu₂)
  have h2 := (h₁.fun_mul h₂).fun_mul hR
  rw [Function.iterate_succ_apply, Function.iterate_one] at h ⊢
  rw [hd.deriv_eq, h2.deriv,
    (hasDerivAt_cpow_mul_cpow_mul_comp hz₁ hz₂ hu.differentiableAt).deriv]
  simp only [w]
  -- express every power through `A = (1 − z)^{α − 2}` and `B = (1 + z)^{β − 2}`
  rw [← mul_cpow_sub_one hz₁₀ α, ← mul_cpow_sub_one hz₂₀ β, ← mul_cpow_sub_one hz₁₀ (α - 1),
    ← mul_cpow_sub_one hz₂₀ (β - 1)]
  generalize (1 - z) ^ (α - 1 - 1) = A
  generalize (1 + z) ^ (β - 1 - 1) = B
  simp only [α, β] at *
  field_simp at h ⊢
  linear_combination (1 - z) ^ 2 * (1 + z) ^ 2 * A * B * h

end TauCeti

namespace Complex

/-- **A solution of the generalized associated Legendre equation** (DLMF 14.29.1). On the part of
the doubly cut plane `1 − z, 1 + z ∈ slitPlane` where `‖1 − z‖ < 2`, so that the hypergeometric
series converges at `(1 − z)/2` (there `1 + z ∈ slitPlane` holds automatically),
`w(z) = (1 − z)^{−μ₁/2} (1 + z)^{−μ₂/2} 𝐅(ν + 1 − ½(μ₁ + μ₂), −ν − ½(μ₁ + μ₂); 1 − μ₁; (1 − z)/2)`
solves `(1 − z²) w′′ − 2 z w′ + (ν (ν + 1) − μ₁² / (2 (1 − z)) − μ₂² / (2 (1 + z))) w = 0`, for all
complex `ν`, `μ₁`, `μ₂`; here `𝐅 = regularizedGaussHGFun`. -/
theorem generalizedLegendre_solution_of_norm_lt_two (ν μ₁ μ₂ : ℂ) {z : ℂ}
    (hz₁ : 1 - z ∈ slitPlane) (hz : ‖1 - z‖ < 2) :
    let w : ℂ → ℂ := fun z => (1 - z) ^ (-μ₁ / 2) * (1 + z) ^ (-μ₂ / 2) *
      regularizedGaussHGFun (ν + 1 - (μ₁ + μ₂) / 2) (-ν - (μ₁ + μ₂) / 2) (1 - μ₁) ((1 - z) / 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ₁ ^ 2 / (2 * (1 - z)) - μ₂ ^ 2 / (2 * (1 + z))) * w z = 0 := by
  have ht : ‖(1 - z) / 2‖ < 1 := by
    rw [norm_div, RCLike.norm_ofNat]
    linarith
  -- `1 + z = 2 - (1 - z)` has positive real part
  have hz₂ : 1 + z ∈ slitPlane := Or.inl (by
    have := re_le_norm (1 - z)
    simp only [sub_re, one_re, add_re] at this ⊢
    linarith)
  exact TauCeti.generalizedLegendreEquation_of_hypergeometricEquation hz₁ hz₂
    (analyticAt_regularizedGaussHGFun _ _ _ ht) (regularizedGaussHGFun_ode _ _ _ ht)

/-- **The second solution of the generalized associated Legendre equation** (DLMF 14.29.1). Since
the equation depends on `μ₁` only through `μ₁²`, the function with `μ₁` replaced by `−μ₁`,
`(1 − z)^{μ₁/2} (1 + z)^{−μ₂/2} 𝐅(ν + 1 − ½(μ₂ − μ₁), −ν − ½(μ₂ − μ₁); 1 + μ₁; (1 − z)/2)`, also
solves it where `1 − z ∈ slitPlane` and `‖1 − z‖ < 2`; here `𝐅 = regularizedGaussHGFun`. -/
theorem generalizedLegendre_solution_neg_of_norm_lt_two (ν μ₁ μ₂ : ℂ) {z : ℂ}
    (hz₁ : 1 - z ∈ slitPlane) (hz : ‖1 - z‖ < 2) :
    let w : ℂ → ℂ := fun z => (1 - z) ^ (μ₁ / 2) * (1 + z) ^ (-μ₂ / 2) *
      regularizedGaussHGFun (ν + 1 - (μ₂ - μ₁) / 2) (-ν - (μ₂ - μ₁) / 2) (1 + μ₁) ((1 - z) / 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ₁ ^ 2 / (2 * (1 - z)) - μ₂ ^ 2 / (2 * (1 + z))) * w z = 0 := by
  simpa only [neg_neg, neg_add_eq_sub, sub_neg_eq_add, neg_sq] using
    generalizedLegendre_solution_of_norm_lt_two ν (-μ₁) μ₂ hz₁ hz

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
