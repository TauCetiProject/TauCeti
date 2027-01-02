/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Equations solved by transformed cylinder functions

Let `𝒞` be a holomorphic solution of Bessel's equation `z² w′′ + z w′ + (z² − ν²) w = 0`
(DLMF 10.2.1) on an open set `U`, for instance a fixed linear combination of `J_ν` and `Y_ν` on
the slit plane. This file proves the differential equations satisfied by the functions built
from `𝒞` by a change of variable, a power factor, differentiation, or multiplication by a second
solution (DLMF 10.13). These are the forms in which Bessel functions enter Sturm comparison
arguments, Liouville normal forms and products of solutions.

Throughout, powers are principal, so each statement involving a power of `z` assumes that `z`
lies in the slit plane; the argument of `𝒞` is only required to lie in `U`. No property of `𝒞`
beyond holomorphy and the equation is used.

## Main results

* `Complex.cpow_mul_comp_mul_cpow_ode_of_bessel_ode`: `w = z^r 𝒞(λ z^q)` solves
  `z² w′′ + (1 − 2r) z w′ + (λ² q² z^{2q} + r² − ν² q²) w = 0` (DLMF 10.13.5).
* `Complex.cpow_one_half_mul_comp_mul_ode_of_bessel_ode` (DLMF 10.13.1),
  `Complex.cpow_one_half_mul_comp_mul_cpow_one_half_ode_of_bessel_ode` (DLMF 10.13.2),
  `Complex.cpow_one_half_mul_comp_mul_cpow_div_two_ode_of_bessel_ode` (DLMF 10.13.3) and
  `Complex.cpow_mul_comp_mul_ode_of_bessel_ode` (DLMF 10.13.4): the special cases of 10.13.5.
* `Complex.comp_mul_exp_ode_of_bessel_ode`: `w = 𝒞(λ e^z)` solves
  `w′′ + (λ² e^{2z} − ν²) w = 0` (DLMF 10.13.6).
* `Complex.deriv_ode_of_bessel_ode`: the equation of `w = 𝒞′` (DLMF 10.13.7).
* `Complex.mul_ode_of_bessel_ode`, `Complex.id_mul_mul_ode_of_bessel_ode`: the equations of
  `w = 𝒞 𝒟` and `w = z 𝒞 𝒟` for two solutions of the same order (DLMF 10.13.9 and 10.13.10).
* `Complex.mul_ode_of_bessel_ode_of_bessel_ode`: the fourth-order equation of `w = 𝒞_ν 𝒟_μ`
  for solutions of orders `ν` and `μ` (DLMF 10.13.11).
* `Complex.deriv_ode_of_modified_bessel_ode`, `Complex.mul_ode_of_modified_bessel_ode`: the
  analogues of 10.13.7 and 10.13.9 for the modified equation `z² w′′ + z w′ − (z² + ν²) w = 0`
  (DLMF 10.36.1 and 10.36.2).

DLMF's scale factor `λ` is written `l` in the statements.

## References

* *NIST Digital Library of Mathematical Functions*, §10.13 and §10.36,
  <https://dlmf.nist.gov/10.13>, <https://dlmf.nist.gov/10.36>.
* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  (7.9.1)–(7.9.2), pp. 244–245.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (5.4.11)–(5.4.12),
  p. 106.
* N. M. Temme, *Special Functions*, Wiley, 1996, (9.58), p. 243.
-/

public section

open Filter Topology TauCeti

namespace Complex

variable {U : Set ℂ} {C D : ℂ → ℂ} {σ ν μ z : ℂ}

/-! ### The equation and its derivatives -/

/-- The first derivative of `z² 𝒞′′ + z 𝒞′ + (σ z² − ν²) 𝒞 = 0`. -/
private theorem bessel_ode_deriv (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ y ∈ U,
      y ^ 2 * deriv (deriv C) y + y * deriv C y + (σ * y ^ 2 - ν ^ 2) * C y = 0)
    (hz : z ∈ U) :
    z ^ 2 * deriv (deriv (deriv C)) z + 3 * z * deriv (deriv C) z +
      (σ * z ^ 2 - ν ^ 2 + 1) * deriv C z + 2 * σ * z * C z = 0 := by
  have hA := hC.analyticOnNhd hU z hz
  -- The left side vanishes on `U`, so its derivative at `z` is zero.
  have h := ((((hasDerivAt_pow 2 z).mul hA.deriv.deriv.differentiableAt.hasDerivAt).add
      ((hasDerivAt_id' z).mul hA.deriv.differentiableAt.hasDerivAt)).add
      ((((hasDerivAt_pow 2 z).const_mul σ).sub_const (ν ^ 2)).mul
        hA.differentiableAt.hasDerivAt)).unique
    ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hz) hode))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  linear_combination h

/-- The second derivative of `z² 𝒞′′ + z 𝒞′ + (σ z² − ν²) 𝒞 = 0`. -/
private theorem bessel_ode_deriv_deriv (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ y ∈ U,
      y ^ 2 * deriv (deriv C) y + y * deriv C y + (σ * y ^ 2 - ν ^ 2) * C y = 0)
    (hz : z ∈ U) :
    z ^ 2 * deriv (deriv (deriv (deriv C))) z + 5 * z * deriv (deriv (deriv C)) z +
      (σ * z ^ 2 - ν ^ 2 + 4) * deriv (deriv C) z + 4 * σ * z * deriv C z +
      2 * σ * C z = 0 := by
  have hA := hC.analyticOnNhd hU z hz
  -- The left side of `bessel_ode_deriv` vanishes on `U`, so its derivative at `z` is zero.
  have h := (((((hasDerivAt_pow 2 z).mul hA.deriv.deriv.deriv.differentiableAt.hasDerivAt).add
      (((hasDerivAt_id' z).const_mul 3).mul hA.deriv.deriv.differentiableAt.hasDerivAt)).add
      (((((hasDerivAt_pow 2 z).const_mul σ).sub_const (ν ^ 2)).add_const 1).mul
        hA.deriv.differentiableAt.hasDerivAt)).add
      (((hasDerivAt_id' z).const_mul (2 * σ)).mul hA.differentiableAt.hasDerivAt)).unique
    ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hz) fun y hy => bessel_ode_deriv hU hC hode hy))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  linear_combination h

/-! ### Change of variable and power factors -/

/-- The first derivative of `y ↦ y^r 𝒞(λ y^q)` at a point of the slit plane, written as
`y^r y⁻¹ (r 𝒞(λ y^q) + q λ y^q 𝒞′(λ y^q))`. -/
private theorem hasDerivAt_cpow_mul_comp_mul_cpow (hU : IsOpen U)
    (hC : DifferentiableOn ℂ C U) (r q l : ℂ) {y : ℂ} (hy : y ∈ slitPlane)
    (hl : l * y ^ q ∈ U) :
    HasDerivAt (fun x => x ^ r * C (l * x ^ q))
      (y ^ r * y⁻¹ * (r * C (l * y ^ q) + q * (l * y ^ q) * deriv C (l * y ^ q))) y := by
  have hy0 := slitPlane_ne_zero hy
  have hg := ((hasDerivAt_id y).cpow_const (c := q) hy).const_mul l
  have hCg := (hC.differentiableAt (hU.mem_nhds hl)).hasDerivAt.comp y hg
  refine (((hasDerivAt_id y).cpow_const (c := r) hy).mul hCg).congr_deriv ?_
  simp only [id, Function.comp_apply]
  rw [cpow_sub _ _ hy0, cpow_sub _ _ hy0, cpow_one]
  field_simp

/-- **DLMF 10.13.5**: if `𝒞` solves Bessel's equation of order `ν` on an open set `U`, then
`w(z) = z^r 𝒞(λ z^q)` solves `z² w′′ + (1 − 2r) z w′ + (λ² q² z^{2q} + r² − ν² q²) w = 0` at each
`z` of the slit plane with `λ z^q ∈ U`. -/
theorem cpow_mul_comp_mul_cpow_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (r q l : ℂ) (hz : z ∈ slitPlane) (hl : l * z ^ q ∈ U) :
    z ^ 2 * deriv (deriv fun y => y ^ r * C (l * y ^ q)) z +
        (1 - 2 * r) * z * deriv (fun y => y ^ r * C (l * y ^ q)) z +
      (l ^ 2 * q ^ 2 * z ^ (2 * q) + r ^ 2 - ν ^ 2 * q ^ 2) * (z ^ r * C (l * z ^ q)) = 0 := by
  have hz0 := slitPlane_ne_zero hz
  have hA := hC.analyticOnNhd hU _ hl
  have hg := ((hasDerivAt_id' z).cpow_const (c := q) hz).const_mul l
  -- Near `z`, the first derivative is given by `hasDerivAt_cpow_mul_comp_mul_cpow`.
  have hev : ∀ᶠ y in 𝓝 z, y ∈ slitPlane ∧ l * y ^ q ∈ U :=
    (isOpen_slitPlane.eventually_mem hz).and (hg.continuousAt.eventually_mem (hU.mem_nhds hl))
  have hd : deriv (fun y => y ^ r * C (l * y ^ q)) =ᶠ[𝓝 z] fun y =>
      y ^ r * y⁻¹ * (r * C (l * y ^ q) + q * (l * y ^ q) * deriv C (l * y ^ q)) :=
    hev.mono fun y hy => (hasDerivAt_cpow_mul_comp_mul_cpow hU hC r q l hy.1 hy.2).deriv
  have hC₀ := hA.differentiableAt.hasDerivAt.comp z hg
  have hC₁ := hA.deriv.differentiableAt.hasDerivAt.comp z hg
  have h2 : HasDerivAt (fun y =>
      y ^ r * y⁻¹ * (r * C (l * y ^ q) + q * (l * y ^ q) * deriv C (l * y ^ q))) _ z :=
    (((hasDerivAt_id' z).cpow_const (c := r) hz).mul (hasDerivAt_inv hz0)).mul
      ((hC₀.const_mul r).add ((hg.const_mul q).mul hC₁))
  rw [hd.deriv_eq, hd.self_of_nhds, h2.deriv, cpow_ofNat_mul, Pi.mul_apply]
  rw [cpow_sub _ _ hz0, cpow_sub _ _ hz0, cpow_one]
  linear_combination (norm := skip) z ^ r * q ^ 2 * hode _ hl
  field_simp
  ring

/-- **DLMF 10.13.1**: if `𝒞` solves Bessel's equation of order `ν` on an open set `U`, then
`w(z) = z^{1/2} 𝒞(λz)` solves `w′′ + (λ² − (ν² − 1/4)/z²) w = 0` at each `z` of the slit plane
with `λz ∈ U`. -/
theorem cpow_one_half_mul_comp_mul_ode_of_bessel_ode (hU : IsOpen U)
    (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (l : ℂ) (hz : z ∈ slitPlane) (hl : l * z ∈ U) :
    deriv (deriv fun y => y ^ (1 / 2 : ℂ) * C (l * y)) z +
      (l ^ 2 - (ν ^ 2 - 1 / 4) / z ^ 2) * (z ^ (1 / 2 : ℂ) * C (l * z)) = 0 := by
  have h := cpow_mul_comp_mul_cpow_ode_of_bessel_ode hU hC hode (1 / 2) 1 l hz
    (by rwa [cpow_one])
  simp only [cpow_one, mul_one, cpow_ofNat] at h
  have hz0 := slitPlane_ne_zero hz
  generalize deriv (deriv fun y => y ^ (1 / 2 : ℂ) * C (l * y)) z = A at h ⊢
  generalize deriv (fun y => y ^ (1 / 2 : ℂ) * C (l * y)) z = B at h
  linear_combination (norm := skip) (z ^ 2)⁻¹ * h
  field_simp
  ring

/-- **DLMF 10.13.2**: if `𝒞` solves Bessel's equation of order `ν` on an open set `U`, then
`w(z) = z^{1/2} 𝒞(λ z^{1/2})` solves `w′′ + (λ²/(4z) − (ν² − 1)/(4z²)) w = 0` at each `z` of the
slit plane with `λ z^{1/2} ∈ U`. -/
theorem cpow_one_half_mul_comp_mul_cpow_one_half_ode_of_bessel_ode (hU : IsOpen U)
    (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (l : ℂ) (hz : z ∈ slitPlane) (hl : l * z ^ (1 / 2 : ℂ) ∈ U) :
    deriv (deriv fun y => y ^ (1 / 2 : ℂ) * C (l * y ^ (1 / 2 : ℂ))) z +
      (l ^ 2 / (4 * z) - (ν ^ 2 - 1) / (4 * z ^ 2)) *
        (z ^ (1 / 2 : ℂ) * C (l * z ^ (1 / 2 : ℂ))) = 0 := by
  have h := cpow_mul_comp_mul_cpow_ode_of_bessel_ode hU hC hode (1 / 2) (1 / 2) l hz hl
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one] at h
  have hz0 := slitPlane_ne_zero hz
  generalize deriv (deriv fun y => y ^ (1 / 2 : ℂ) * C (l * y ^ (1 / 2 : ℂ))) z = A at h ⊢
  generalize deriv (fun y => y ^ (1 / 2 : ℂ) * C (l * y ^ (1 / 2 : ℂ))) z = B at h
  linear_combination (norm := skip) (z ^ 2)⁻¹ * h
  field_simp
  ring

/-- **DLMF 10.13.3**: for `p ≠ 0`, if `𝒞` solves Bessel's equation of order `1/p` on an open set
`U`, then `w(z) = z^{1/2} 𝒞(2λ z^{p/2}/p)` solves `w′′ + λ² z^{p−2} w = 0` at each `z` of the slit
plane with `2λ z^{p/2}/p ∈ U`. -/
theorem cpow_one_half_mul_comp_mul_cpow_div_two_ode_of_bessel_ode (hU : IsOpen U)
    (hC : DifferentiableOn ℂ C U) {p : ℂ} (hp : p ≠ 0)
    (hode : ∀ u ∈ U,
      u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - (1 / p) ^ 2) * C u = 0)
    (l : ℂ) (hz : z ∈ slitPlane) (hl : 2 * l / p * z ^ (p / 2) ∈ U) :
    deriv (deriv fun y => y ^ (1 / 2 : ℂ) * C (2 * l / p * y ^ (p / 2))) z +
      l ^ 2 * z ^ (p - 2) * (z ^ (1 / 2 : ℂ) * C (2 * l / p * z ^ (p / 2))) = 0 := by
  have h := cpow_mul_comp_mul_cpow_ode_of_bessel_ode hU hC hode (1 / 2) (p / 2) (2 * l / p) hz hl
  have hz0 := slitPlane_ne_zero hz
  rw [show (2 : ℂ) * (p / 2) = p by ring] at h
  rw [cpow_sub _ _ hz0, cpow_ofNat]
  generalize deriv (deriv fun y => y ^ (1 / 2 : ℂ) * C (2 * l / p * y ^ (p / 2))) z = A at h ⊢
  generalize deriv (fun y => y ^ (1 / 2 : ℂ) * C (2 * l / p * y ^ (p / 2))) z = B at h
  linear_combination (norm := skip) (z ^ 2)⁻¹ * h
  field_simp
  ring

/-- **DLMF 10.13.4**: if `𝒞` solves Bessel's equation of order `ν` on an open set `U` and
`r² = ν²`, that is `r = ±ν`, then `w(z) = z^r 𝒞(λz)` solves `w′′ + ((1 − 2r)/z) w′ + λ² w = 0` at
each `z` of the slit plane with `λz ∈ U`. -/
theorem cpow_mul_comp_mul_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    {r : ℂ} (hr : r ^ 2 = ν ^ 2) (l : ℂ) (hz : z ∈ slitPlane) (hl : l * z ∈ U) :
    deriv (deriv fun y => y ^ r * C (l * y)) z +
        (1 - 2 * r) / z * deriv (fun y => y ^ r * C (l * y)) z +
      l ^ 2 * (z ^ r * C (l * z)) = 0 := by
  have h := cpow_mul_comp_mul_cpow_ode_of_bessel_ode hU hC hode r 1 l hz (by rwa [cpow_one])
  simp only [cpow_one, mul_one, cpow_ofNat] at h
  have hz0 := slitPlane_ne_zero hz
  generalize deriv (deriv fun y => y ^ r * C (l * y)) z = A at h ⊢
  generalize deriv (fun y => y ^ r * C (l * y)) z = B at h ⊢
  linear_combination (norm := skip) (z ^ 2)⁻¹ * h - (z ^ 2)⁻¹ * (z ^ r * C (l * z)) * hr
  field_simp
  ring

/-- **DLMF 10.13.6**: if `𝒞` solves Bessel's equation of order `ν` on an open set `U`, then
`w(z) = 𝒞(λ e^z)` solves `w′′ + (λ² e^{2z} − ν²) w = 0` at each `z` with `λ e^z ∈ U`. -/
theorem comp_mul_exp_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (l : ℂ) (hl : l * exp z ∈ U) :
    deriv (deriv fun y => C (l * exp y)) z + (l ^ 2 * exp (2 * z) - ν ^ 2) * C (l * exp z) =
      0 := by
  have hA := hC.analyticOnNhd hU _ hl
  have hg (y : ℂ) : HasDerivAt (fun x => l * exp x) (l * exp y) y := (hasDerivAt_exp y).const_mul l
  have hd : deriv (fun y => C (l * exp y)) =ᶠ[𝓝 z] fun y => deriv C (l * exp y) * (l * exp y) := by
    filter_upwards [((continuous_const.mul continuous_exp).tendsto z).eventually
      (hU.mem_nhds hl)] with y hy
    exact ((hC.differentiableAt (hU.mem_nhds hy)).hasDerivAt.comp y (hg y)).deriv
  have hC₁ := hA.deriv.differentiableAt.hasDerivAt.comp z (hg z)
  have h2 : HasDerivAt (fun y => deriv C (l * exp y) * (l * exp y)) _ z := hC₁.mul (hg z)
  rw [hd.deriv_eq, h2.deriv, two_mul, exp_add]
  simp only [Function.comp_apply]
  linear_combination hode _ hl

/-! ### Derivatives and products of solutions -/

/-- The equation of `𝒞′` for a solution `𝒞` of `z² w′′ + z w′ + (σ z² − ν²) w = 0`. -/
private theorem deriv_ode_of_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ y ∈ U,
      y ^ 2 * deriv (deriv C) y + y * deriv C y + (σ * y ^ 2 - ν ^ 2) * C y = 0)
    (hz : z ∈ U) :
    z ^ 2 * (σ * z ^ 2 - ν ^ 2) * deriv (deriv (deriv C)) z +
        z * (σ * z ^ 2 - 3 * ν ^ 2) * deriv (deriv C) z +
      ((σ * z ^ 2 - ν ^ 2) ^ 2 - (σ * z ^ 2 + ν ^ 2)) * deriv C z = 0 := by
  linear_combination (σ * z ^ 2 - ν ^ 2) * bessel_ode_deriv hU hC hode hz -
    2 * σ * z * hode z hz

/-- The equation of `𝒞 𝒟` for two solutions `𝒞`, `𝒟` of
`z² w′′ + z w′ + (σ z² − ν²) w = 0`. -/
private theorem mul_ode_of_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hD : DifferentiableOn ℂ D U)
    (hCode : ∀ y ∈ U,
      y ^ 2 * deriv (deriv C) y + y * deriv C y + (σ * y ^ 2 - ν ^ 2) * C y = 0)
    (hDode : ∀ y ∈ U,
      y ^ 2 * deriv (deriv D) y + y * deriv D y + (σ * y ^ 2 - ν ^ 2) * D y = 0)
    (hz : z ∈ U) :
    z ^ 2 * deriv (deriv (deriv fun y => C y * D y)) z +
        3 * z * deriv (deriv fun y => C y * D y) z +
        (4 * σ * z ^ 2 + 1 - 4 * ν ^ 2) * deriv (fun y => C y * D y) z +
      4 * σ * z * (C z * D z) = 0 := by
  have hCa := hC.analyticOnNhd hU z hz
  have hDa := hD.analyticOnNhd hU z hz
  have e2 := iteratedDeriv_two_fun_mul hCa.contDiffAt hDa.contDiffAt
  have e3 := iteratedDeriv_three_fun_mul hCa.contDiffAt hDa.contDiffAt
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at e2 e3
  rw [e3, e2, deriv_fun_mul hCa.differentiableAt hDa.differentiableAt]
  linear_combination D z * bessel_ode_deriv hU hC hCode hz +
    C z * bessel_ode_deriv hU hD hDode hz + 3 * deriv D z * hCode z hz +
    3 * deriv C z * hDode z hz

/-- **DLMF 10.13.7**: if `𝒞` solves Bessel's equation of order `ν` on an open set `U`, then
`w = 𝒞′` solves `z²(z² − ν²) w′′ + z(z² − 3ν²) w′ + ((z² − ν²)² − (z² + ν²)) w = 0` on `U`. -/
theorem deriv_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (hz : z ∈ U) :
    z ^ 2 * (z ^ 2 - ν ^ 2) * deriv (deriv (deriv C)) z +
        z * (z ^ 2 - 3 * ν ^ 2) * deriv (deriv C) z +
      ((z ^ 2 - ν ^ 2) ^ 2 - (z ^ 2 + ν ^ 2)) * deriv C z = 0 := by
  simpa only [one_mul] using deriv_ode_of_ode (σ := 1) hU hC (by simpa only [one_mul]) hz

/-- **DLMF 10.36.1**: if `𝒵` solves the modified Bessel equation
`z² w′′ + z w′ − (z² + ν²) w = 0` on an open set `U`, then `w = 𝒵′` solves
`z²(z² + ν²) w′′ + z(z² + 3ν²) w′ − ((z² + ν²)² + z² − ν²) w = 0` on `U`. -/
theorem deriv_ode_of_modified_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u - (u ^ 2 + ν ^ 2) * C u = 0)
    (hz : z ∈ U) :
    z ^ 2 * (z ^ 2 + ν ^ 2) * deriv (deriv (deriv C)) z +
        z * (z ^ 2 + 3 * ν ^ 2) * deriv (deriv C) z -
      ((z ^ 2 + ν ^ 2) ^ 2 + z ^ 2 - ν ^ 2) * deriv C z = 0 := by
  linear_combination -deriv_ode_of_ode (σ := -1) hU hC
    (fun y hy => by linear_combination hode y hy) hz

/-- **DLMF 10.13.9**: if `𝒞` and `𝒟` solve Bessel's equation of the same order `ν` on an open
set `U`, then `w = 𝒞 𝒟` solves `z² w′′′ + 3z w′′ + (4z² + 1 − 4ν²) w′ + 4z w = 0` on `U`. -/
theorem mul_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hD : DifferentiableOn ℂ D U)
    (hCode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (hDode : ∀ u ∈ U, u ^ 2 * deriv (deriv D) u + u * deriv D u + (u ^ 2 - ν ^ 2) * D u = 0)
    (hz : z ∈ U) :
    z ^ 2 * deriv (deriv (deriv fun y => C y * D y)) z +
        3 * z * deriv (deriv fun y => C y * D y) z +
        (4 * z ^ 2 + 1 - 4 * ν ^ 2) * deriv (fun y => C y * D y) z + 4 * z * (C z * D z) =
      0 := by
  simpa only [one_mul, mul_one] using mul_ode_of_ode (σ := 1) hU hC hD
    (by simpa only [one_mul]) (by simpa only [one_mul]) hz

/-- **DLMF 10.36.2**: if `𝒵` and `𝒲` solve the modified Bessel equation
`z² w′′ + z w′ − (z² + ν²) w = 0` of the same order `ν` on an open set `U`, then `w = 𝒵 𝒲` solves
`z² w′′′ + 3z w′′ − (4z² − 1 + 4ν²) w′ − 4z w = 0` on `U`. -/
theorem mul_ode_of_modified_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hD : DifferentiableOn ℂ D U)
    (hCode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u - (u ^ 2 + ν ^ 2) * C u = 0)
    (hDode : ∀ u ∈ U, u ^ 2 * deriv (deriv D) u + u * deriv D u - (u ^ 2 + ν ^ 2) * D u = 0)
    (hz : z ∈ U) :
    z ^ 2 * deriv (deriv (deriv fun y => C y * D y)) z +
        3 * z * deriv (deriv fun y => C y * D y) z -
        (4 * z ^ 2 - 1 + 4 * ν ^ 2) * deriv (fun y => C y * D y) z - 4 * z * (C z * D z) =
      0 := by
  linear_combination mul_ode_of_ode (σ := -1) hU hC hD
    (fun y hy => by linear_combination hCode y hy) (fun y hy => by linear_combination hDode y hy)
    hz

/-- **DLMF 10.13.10**: if `𝒞` and `𝒟` solve Bessel's equation of the same order `ν` on an open
set `U`, then `w = z 𝒞 𝒟` solves `z³ w′′′ + z(4z² + 1 − 4ν²) w′ + (4ν² − 1) w = 0` on `U`. -/
theorem id_mul_mul_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hD : DifferentiableOn ℂ D U)
    (hCode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (hDode : ∀ u ∈ U, u ^ 2 * deriv (deriv D) u + u * deriv D u + (u ^ 2 - ν ^ 2) * D u = 0)
    (hz : z ∈ U) :
    z ^ 3 * deriv (deriv (deriv fun y => y * (C y * D y))) z +
        z * (4 * z ^ 2 + 1 - 4 * ν ^ 2) * deriv (fun y => y * (C y * D y)) z +
      (4 * ν ^ 2 - 1) * (z * (C z * D z)) = 0 := by
  have hCa := hC.analyticOnNhd hU z hz
  have hDa := hD.analyticOnNhd hU z hz
  have f1 := iteratedDeriv_succ_id_smul 0 (h := fun y => C y * D y) (hCa.mul hDa).contDiffAt
  have f3 := iteratedDeriv_succ_id_smul 2 (h := fun y => C y * D y) (hCa.mul hDa).contDiffAt
  have e2 := iteratedDeriv_two_fun_mul hCa.contDiffAt hDa.contDiffAt
  have e3 := iteratedDeriv_three_fun_mul hCa.contDiffAt hDa.contDiffAt
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul, nsmul_eq_mul, Nat.reduceAdd,
    Nat.cast_ofNat, Nat.cast_one, one_mul] at f1 f3 e2 e3
  rw [f3, f1, e3, e2, deriv_fun_mul hCa.differentiableAt hDa.differentiableAt]
  have hC₁ := hCode z hz
  have hD₁ := hDode z hz
  have hC₂ := bessel_ode_deriv (σ := 1) hU hC (by simpa only [one_mul]) hz
  have hD₂ := bessel_ode_deriv (σ := 1) hU hD (by simpa only [one_mul]) hz
  linear_combination z ^ 2 * (D z * hC₂ + C z * hD₂ + 3 * deriv D z * hC₁ + 3 * deriv C z * hD₁)

/-- **DLMF 10.13.11**: if `𝒞` solves Bessel's equation of order `ν` and `𝒟` solves Bessel's
equation of order `μ` on an open set `U`, then `w = 𝒞 𝒟` solves
`(ϑ⁴ − 2(ν² + μ²) ϑ² + (ν² − μ²)²) w + 4z² (ϑ + 1)(ϑ + 2) w = 0` on `U`, where `ϑ = z d/dz`. The
statement writes the powers of `ϑ` out as `ϑ w = z w′`, `ϑ² w = z² w′′ + z w′` and
`ϑ⁴ w = z⁴ w′′′′ + 6z³ w′′′ + 7z² w′′ + z w′`, so that `(ϑ + 1)(ϑ + 2) w = z² w′′ + 4z w′ + 2w`. -/
theorem mul_ode_of_bessel_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hD : DifferentiableOn ℂ D U)
    (hCode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (hDode : ∀ u ∈ U, u ^ 2 * deriv (deriv D) u + u * deriv D u + (u ^ 2 - μ ^ 2) * D u = 0)
    (hz : z ∈ U) :
    (z ^ 4 * deriv (deriv (deriv (deriv fun y => C y * D y))) z +
          6 * z ^ 3 * deriv (deriv (deriv fun y => C y * D y)) z +
          7 * z ^ 2 * deriv (deriv fun y => C y * D y) z + z * deriv (fun y => C y * D y) z) -
        2 * (ν ^ 2 + μ ^ 2) *
          (z ^ 2 * deriv (deriv fun y => C y * D y) z + z * deriv (fun y => C y * D y) z) +
        (ν ^ 2 - μ ^ 2) ^ 2 * (C z * D z) +
      4 * z ^ 2 * (z ^ 2 * deriv (deriv fun y => C y * D y) z +
        4 * z * deriv (fun y => C y * D y) z + 2 * (C z * D z)) = 0 := by
  have hC' : ∀ u ∈ U,
      u ^ 2 * deriv (deriv C) u + u * deriv C u + (1 * u ^ 2 - ν ^ 2) * C u = 0 := by
    simpa only [one_mul] using hCode
  have hD' : ∀ u ∈ U,
      u ^ 2 * deriv (deriv D) u + u * deriv D u + (1 * u ^ 2 - μ ^ 2) * D u = 0 := by
    simpa only [one_mul] using hDode
  have hC₂ := bessel_ode_deriv hU hC hC' hz
  have hD₂ := bessel_ode_deriv hU hD hD' hz
  have hC₃ := bessel_ode_deriv_deriv hU hC hC' hz
  have hD₃ := bessel_ode_deriv_deriv hU hD hD' hz
  have hC₁ := hCode z hz
  have hD₁ := hDode z hz
  have hCa := hC.analyticOnNhd hU z hz
  have hDa := hD.analyticOnNhd hU z hz
  have e2 := iteratedDeriv_two_fun_mul hCa.contDiffAt hDa.contDiffAt
  have e3 := iteratedDeriv_three_fun_mul hCa.contDiffAt hDa.contDiffAt
  have e4 := iteratedDeriv_four_fun_mul hCa.contDiffAt hDa.contDiffAt
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at e2 e3 e4
  rw [e4, e3, e2, deriv_fun_mul hCa.differentiableAt hDa.differentiableAt]
  linear_combination z ^ 2 * D z * hC₃ + z ^ 2 * C z * hD₃ +
    (z * D z + 4 * z ^ 2 * deriv D z) * hC₂ + (z * C z + 4 * z ^ 2 * deriv C z) * hD₂ +
    (-2 * μ ^ 2 * D z - ν ^ 2 * D z + 3 * z ^ 2 * D z + 6 * z * deriv D z +
      6 * z ^ 2 * deriv (deriv D) z) * hC₁ +
    (-μ ^ 2 * C z + 4 * ν ^ 2 * C z - 3 * z ^ 2 * C z) * hD₁

end Complex

open Real Filter in
/-- **The normal form of Bessel's equation** (DLMF 10.13.1 with `λ = 1`): if `y` solves Bessel's
equation of order `ν` at `x > 0`, then `u = √x y`, with the derivative of
`HasDerivAt.sqrt_mul`, solves `u'' = -(1 - (ν² - 1/4)/x²) u`. For `x < 0` both sides are `0`
by the convention for `√`. -/
theorem HasDerivAt.inv_mul_add_sqrt_mul_of_bessel_ode {ν x : ℝ} {y y' : ℝ → ℝ}
    (hy : HasDerivAt y (y' x) x)
    (hy' : HasDerivAt y' ((ν ^ 2 / x ^ 2 - 1) * y x - y' x / x) x) (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ (2 * √t)⁻¹ * y t + √t * y' t)
      (-((1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (√x * y x))) x := by
  rcases hx.lt_or_gt with hx | hx
  · have h₀ : (fun t ↦ (2 * √t)⁻¹ * y t + √t * y' t) =ᶠ[nhds x] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds hx] with t ht
      simp [sqrt_eq_zero_of_nonpos (le_of_lt ht)]
    exact ((hasDerivAt_const x 0).congr_of_eventuallyEq h₀).congr_deriv
      (by simp [sqrt_eq_zero_of_nonpos hx.le])
  have hs := hasDerivAt_sqrt hx.ne'
  have hs₀ : √x ≠ 0 := (sqrt_pos.2 hx).ne'
  refine ((((hs.const_mul 2).inv (mul_ne_zero two_ne_zero hs₀)).mul hy).add
    (hs.mul hy')).congr_deriv ?_
  simp only [Pi.inv_apply]
  have hsq : x = √x ^ 2 := (sq_sqrt hx.le).symm
  generalize √x = r at hs₀ hsq
  subst hsq
  field_simp
  ring
