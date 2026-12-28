/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.Helmholtz.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.Hankel
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Bessel.HalfOrder

/-!
# The fundamental solution of the Helmholtz equation

Let `V` be a finite-dimensional real inner product space of dimension `d` and `k > 0` a wave
number. With the Bessel order `ν = (d − 2)/2` (`TauCeti.besselIndex`), the outgoing fundamental
solution of the Helmholtz operator `Δ + k²` is

`Φ_k(x) = (i/4) (k/(2π|x|))^ν H⁽¹⁾_ν(k|x|)` for `x ≠ 0`, and `Φ_k(0) = 0`

(`TauCeti.helmholtzKernel`), where `H⁽¹⁾_ν` is the Hankel function of the first kind
`Complex.hankelH1`. With the time factor `e^{−ikt}` it is an outgoing wave: in the plane it is
`(i/4) H⁽¹⁾_0(k|x|)` and in space `e^{ik|x|}/(4π|x|)`. It is the kernel of the layer potentials
and of the Green representation formulas of time-harmonic acoustic scattering.

This file proves that `Φ_k` is smooth away from the origin and solves `ΔΦ_k + k²Φ_k = 0` there.
The point source at the origin, `(Δ + k²)Φ_k = −δ_0` in the sense of distributions, is not
treated here.
Up to a constant, `Φ_k(x) = w(|x|)` with `w(r) = r^{−ν} H⁽¹⁾_ν(kr)`. The Laplacian of a radial
function is `w′′ + ((d − 1)/r) w′` (`ContDiffAt.laplacian_comp_norm'`), and since `d − 1 = 2ν + 1`
the equation becomes the transformed Bessel equation `w′′ + ((2ν + 1)/r) w′ + k² w = 0`
(`Complex.cpow_neg_mul_hankelH1_const_mul_ode`, DLMF 10.13.4). The closed forms in dimensions two
and three come from `ν = 0` and from the elementary Bessel functions of order `1/2`
(DLMF 10.16.1).

## Main definitions

* `TauCeti.besselIndex V`: the order `ν = (d − 2)/2`.
* `TauCeti.helmholtzKernel V k`: the fundamental solution `Φ_k`.

## Main results

* `TauCeti.contDiffAt_helmholtzKernel`, `TauCeti.contDiffOn_helmholtzKernel`: `Φ_k` is smooth
  away from the origin.
* `TauCeti.hasFDerivAt_helmholtzKernel`, `TauCeti.fderiv_helmholtzKernel_apply`: the derivative
  of `Φ_k` away from the origin, in terms of `H⁽¹⁾_{ν+1}(k|x|)`.
* `TauCeti.fderiv_helmholtzKernel_sub_apply`: the derivative in `y` of `Φ_k(y − x)` is
  `−DΦ_k(x − y)`.
* `TauCeti.laplacian_helmholtzKernel`: `ΔΦ_k = −k²Φ_k` away from the origin, and
  `TauCeti.isHelmholtzOn_helmholtzKernel_sub`: every translate `Φ_k(· − y)` is a classical
  solution away from its pole `y`.
* `TauCeti.helmholtzKernel_of_finrank_eq_two`: `Φ_k(x) = (i/4) H⁽¹⁾_0(k|x|)` in the plane.
* `TauCeti.helmholtzKernel_of_finrank_eq_three`: `Φ_k(x) = e^{ik|x|}/(4π|x|)` in space.

## References

* D. Colton, R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*, 4th ed.,
  Springer, 2019, Chapter 2.
* W. McLean, *Strongly Elliptic Systems and Boundary Integral Equations*, Cambridge University
  Press, 2000, Chapter 9.
* *NIST Digital Library of Mathematical Functions*, 10.13.4 and 10.16.1,
  <https://dlmf.nist.gov/10.13>, <https://dlmf.nist.gov/10.16>.
-/

public section

open Filter Topology Module Complex
open scoped Real Laplacian RealInnerProductSpace

namespace TauCeti

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Bessel order `ν = (d − 2)/2` attached to the dimension `d` of `V`: radial solutions of the
Helmholtz equation on `V` are `|x|^{−ν}` times cylinder functions of order `ν` in `k|x|`.

The argument is the whole space `V`, of dimension `d`, not a hyperplane of dimension `d − 1`: on
`V = WithLp 2 (ℝ × E)` the order is `(finrank ℝ E − 1)/2`. -/
noncomputable def besselIndex : ℝ := ((finrank ℝ V : ℝ) - 2) / 2

/-- The defining formula `ν = (d − 2)/2`. -/
theorem besselIndex_def : besselIndex V = ((finrank ℝ V : ℝ) - 2) / 2 := (rfl)

/-- `2ν + 1 = d − 1`: the coefficient of the first-order term of the radial Laplacian. -/
theorem two_mul_besselIndex_add_one : 2 * besselIndex V + 1 = finrank ℝ V - 1 := by
  rw [besselIndex_def]
  ring

open Classical in
/-- **The fundamental solution of the Helmholtz equation**,
`Φ_k(x) = (i/4) (k/(2π|x|))^ν H⁽¹⁾_ν(k|x|)` with `ν = (d − 2)/2`, and `Φ_k(0) = 0`. For `k > 0`
it is smooth away from the origin and solves `ΔΦ_k + k²Φ_k = 0` there
(`TauCeti.laplacian_helmholtzKernel`); in dimension three it is `e^{ik|x|}/(4π|x|)`. -/
noncomputable def helmholtzKernel (k : ℝ) (x : V) : ℂ :=
  if x = 0 then 0 else
    I / 4 * (((k / (2 * π * ‖x‖)) ^ besselIndex V : ℝ) : ℂ) * hankelH1 (besselIndex V) (k * ‖x‖)

variable {V}

/-- The fundamental solution is set to `0` at the origin, where it is singular for `d ≥ 2`. -/
@[simp]
theorem helmholtzKernel_zero (k : ℝ) : helmholtzKernel V k 0 = 0 := by
  simp [helmholtzKernel]

/-- The defining formula of `Φ_k` away from the origin. -/
theorem helmholtzKernel_of_ne_zero (k : ℝ) {x : V} (hx : x ≠ 0) :
    helmholtzKernel V k x = I / 4 * (((k / (2 * π * ‖x‖)) ^ besselIndex V : ℝ) : ℂ) *
      hankelH1 (besselIndex V) (k * ‖x‖) := by
  simp [helmholtzKernel, hx]

/-- The fundamental solution is radial: `Φ_k(x)` depends only on `|x|`. -/
theorem helmholtzKernel_eq_of_norm_eq (k : ℝ) {x y : V} (h : ‖x‖ = ‖y‖) :
    helmholtzKernel V k x = helmholtzKernel V k y := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, eq_comm, norm_eq_zero] at h
    rw [h]
  · have hy : y ≠ 0 := norm_ne_zero_iff.1 (h ▸ norm_ne_zero_iff.2 hx)
    rw [helmholtzKernel_of_ne_zero k hx, helmholtzKernel_of_ne_zero k hy, h]

/-- The fundamental solution is even, since it depends only on `|x|`. -/
@[simp]
theorem helmholtzKernel_neg (k : ℝ) (x : V) : helmholtzKernel V k (-x) = helmholtzKernel V k x :=
  helmholtzKernel_eq_of_norm_eq k (norm_neg x)

/-- Away from the origin, `Φ_k(x)` is the constant `(i/4) (k/(2π))^ν` times `w(|x|)`, where
`w(z) = z^{−ν} H⁽¹⁾_ν(kz)` is the radial profile. -/
theorem helmholtzKernel_eq_mul_cpow {k : ℝ} (hk : 0 ≤ k) {x : V} (hx : x ≠ 0) :
    helmholtzKernel V k x = I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) *
      ((‖x‖ : ℂ) ^ (-(besselIndex V : ℂ)) * hankelH1 (besselIndex V) (k * ‖x‖)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [helmholtzKernel_of_ne_zero k hx, div_mul_eq_div_div, Real.div_rpow (by positivity) hr.le,
    div_eq_mul_inv _ (‖x‖ ^ _), ← Real.rpow_neg hr.le, ofReal_mul, ofReal_cpow hr.le, ofReal_neg]
  ring

/-- The radial profile `z ↦ z^{−ν} H⁽¹⁾_ν(kz)` is holomorphic at every positive real. -/
private theorem analyticAt_radialProfile (ν : ℂ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    AnalyticAt ℂ (fun w : ℂ ↦ w ^ (-ν) * hankelH1 ν (k * w)) r :=
  analyticAt_cpow_neg_mul_hankelH1_const_mul ν (ofReal_mem_slitPlane.2 hr)
    (ofReal_mul_mem_slitPlane hk (ofReal_mem_slitPlane.2 hr))

/-- On the positive reals, the radial profile `s ↦ s^{−ν} H⁽¹⁾_ν(ks)` is `Cⁿ` for every `n`. -/
private theorem contDiffAt_radialProfile (ν : ℂ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (fun s : ℝ ↦ (s : ℂ) ^ (-ν) * hankelH1 ν (k * s)) r :=
  ((analyticAt_radialProfile ν hk hr).contDiffAt.restrict_scalars ℝ).comp _
    ofRealCLM.contDiff.contDiffAt

/-- **Smoothness of the fundamental solution**: for `k > 0`, `Φ_k` is `Cⁿ` at every `x ≠ 0`, for
every `n`, including `n = ω`: `Φ_k` is real analytic away from the origin. -/
theorem contDiffAt_helmholtzKernel {k : ℝ} (hk : 0 < k) {x : V} (hx : x ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (helmholtzKernel V k) x := by
  refine ((contDiffAt_const (c := I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ))).mul
    ((contDiffAt_radialProfile (besselIndex V) hk (norm_pos_iff.2 hx)).comp x
      (contDiffAt_norm ℝ hx))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact helmholtzKernel_eq_mul_cpow hk.le hy

/-- **Smoothness of the fundamental solution** on the complement of the origin, for `k > 0`. -/
theorem contDiffOn_helmholtzKernel {k : ℝ} (hk : 0 < k) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (helmholtzKernel V k) {0}ᶜ :=
  fun _ hx ↦ (contDiffAt_helmholtzKernel hk hx).contDiffWithinAt

/-- **The derivative of the fundamental solution**: for `k > 0` and `x ≠ 0`, `Φ_k` has derivative
`v ↦ (x·v/|x|) c w′(|x|)` at `x`, where `c = (i/4) (k/(2π))^ν` and
`w′(r) = −k r^{−ν} H⁽¹⁾_{ν+1}(kr)` is the derivative of the radial profile
`w(r) = r^{−ν} H⁽¹⁾_ν(kr)`. -/
theorem hasFDerivAt_helmholtzKernel {k : ℝ} (hk : 0 < k) {x : V} (hx : x ≠ 0) :
    HasFDerivAt (helmholtzKernel V k)
      ((‖x‖⁻¹ • innerSL ℝ x).smulRight
        (I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) *
          -(k * ((‖x‖ : ℂ) ^ (-(besselIndex V : ℂ)) *
            hankelH1 (besselIndex V + 1) (k * ‖x‖))))) x := by
  have hr : (‖x‖ : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (norm_pos_iff.2 hx)
  have hw := ((hasDerivAt_cpow_neg_mul_hankelH1_const_mul (besselIndex V : ℂ) hr
    (ofReal_mul_mem_slitPlane hk hr)).comp_ofReal.const_mul
      (I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ))).hasFDerivAt.comp x
        (hasFDerivAt_norm_of_ne hx)
  refine (hw.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext v
    simp [mul_assoc]
  · filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact helmholtzKernel_eq_mul_cpow hk.le hy

/-- The derivative of the fundamental solution at `x ≠ 0` in the direction `v`, for `k > 0`:
`∂_v Φ_k(x) = −(x·v/|x|) (i/4) (k/(2π))^ν k |x|^{−ν} H⁽¹⁾_{ν+1}(k|x|)`. -/
theorem fderiv_helmholtzKernel_apply {k : ℝ} (hk : 0 < k) {x : V} (hx : x ≠ 0) (v : V) :
    fderiv ℝ (helmholtzKernel V k) x v =
      ((‖x‖⁻¹ * ⟪x, v⟫ : ℝ) : ℂ) * (I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) *
        -(k * ((‖x‖ : ℂ) ^ (-(besselIndex V : ℂ)) *
          hankelH1 (besselIndex V + 1) (k * ‖x‖)))) := by
  rw [(hasFDerivAt_helmholtzKernel hk hx).fderiv, ContinuousLinearMap.smulRight_apply,
    smul_apply, coe_innerSL_apply, smul_eq_mul, real_smul]

/-- The outward radial derivative of the fundamental solution depends only on `|x|`:
`∂_r Φ_k(x) = ∂_r Φ_k(y)` whenever `|x| = |y|`, for every real `k`. -/
theorem fderiv_helmholtzKernel_inv_norm_smul_eq_of_norm_eq (k : ℝ) {x y : V} (h : ‖x‖ = ‖y‖) :
    fderiv ℝ (helmholtzKernel V k) x (‖x‖⁻¹ • x) =
      fderiv ℝ (helmholtzKernel V k) y (‖y‖⁻¹ • y) :=
  fderiv_inv_norm_smul_eq_of_norm_eq (fun _ _ ↦ helmholtzKernel_eq_of_norm_eq k) h

/-- The derivative in `y` of the kernel `Φ_k(y − x)` with pole `x` is `−DΦ_k(x − y)`, since `Φ_k`
is even. This holds for every real `k`, also at the pole. -/
theorem fderiv_helmholtzKernel_sub_apply (k : ℝ) (x y v : V) :
    fderiv ℝ (fun z ↦ helmholtzKernel V k (z - x)) y v =
      -fderiv ℝ (helmholtzKernel V k) (x - y) v := by
  have h : (fun z ↦ helmholtzKernel V k (z - x)) = fun z ↦ helmholtzKernel V k (x - z) :=
    funext fun z ↦ by rw [← neg_sub x z, helmholtzKernel_neg]
  simp [h, fderiv_comp_const_sub]

variable [FiniteDimensional ℝ V]

/-- **The Helmholtz equation for the fundamental solution**: for `k > 0`, `ΔΦ_k + k²Φ_k = 0` at
every `x ≠ 0`. -/
theorem laplacian_helmholtzKernel {k : ℝ} (hk : 0 < k) {x : V} (hx : x ≠ 0) :
    Δ (helmholtzKernel V k) x = -(k ^ 2 * helmholtzKernel V k x) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  set ν : ℂ := (besselIndex V : ℂ)
  set c : ℂ := I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ)
  set w : ℂ → ℂ := fun z ↦ z ^ (-ν) * hankelH1 ν (k * z)
  have hw {s : ℝ} (hs : 0 < s) : AnalyticAt ℂ w s := analyticAt_radialProfile ν hk hs
  -- Near `|x|`, the real derivatives of `s ↦ c w(s)` are `c` times the complex ones of `w`.
  have hd : deriv (fun s : ℝ ↦ c * w s) =ᶠ[𝓝 ‖x‖] fun s ↦ c * deriv w s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (((hw hs).differentiableAt.hasDerivAt.comp_ofReal).const_mul c).deriv
  have hdd : deriv (deriv (fun s : ℝ ↦ c * w s)) ‖x‖ = c * deriv^[2] w ‖x‖ := by
    rw [hd.deriv_eq, Function.iterate_succ_apply, Function.iterate_one]
    exact (((hw hr).deriv.differentiableAt.hasDerivAt.comp_ofReal).const_mul c).deriv
  have hG : ContDiffAt ℝ 2 (fun s : ℝ ↦ c * w s) ‖x‖ :=
    contDiffAt_const.mul (contDiffAt_radialProfile ν hk hr)
  have hode := cpow_neg_mul_hankelH1_const_mul_ode ν (ofReal_mem_slitPlane.2 hr)
    (ofReal_mul_mem_slitPlane hk (ofReal_mem_slitPlane.2 hr))
  have hcoef : (((finrank ℝ V : ℝ) - 1) / ‖x‖ : ℝ) = ((2 * ν + 1) / ‖x‖ : ℂ) := by
    rw [← two_mul_besselIndex_add_one]
    push_cast [ν]
    ring
  have heq : helmholtzKernel V k =ᶠ[𝓝 x] fun y ↦ c * w ‖y‖ := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact helmholtzKernel_eq_mul_cpow hk.le hy
  -- The radial Laplacian turns the equation into DLMF 10.13.4 for `w`.
  rw [(InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds, hG.laplacian_comp_norm' hx, hdd,
    hd.self_of_nhds, real_smul, hcoef, heq.self_of_nhds]
  linear_combination c * hode

/-- **Translates of the fundamental solution are solutions**: for `k > 0` and every pole `y`,
`x ↦ Φ_k(x − y)` solves the Helmholtz equation `Δu + k²u = 0` on `V ∖ {y}`. -/
theorem isHelmholtzOn_helmholtzKernel_sub {k : ℝ} (hk : 0 < k) (y : V) :
    IsHelmholtzOn k (fun x ↦ helmholtzKernel V k (x - y)) {y}ᶜ := by
  refine ⟨(contDiffOn_helmholtzKernel hk).comp (contDiffOn_id.sub contDiffOn_const)
    fun x hx ↦ sub_ne_zero.2 hx, fun x hx ↦ ?_⟩
  have h := congrFun (laplacian_comp_add_right (helmholtzKernel V k) (-y)) x
  simp only [← sub_eq_add_neg] at h
  rw [h, laplacian_helmholtzKernel hk (sub_ne_zero.2 hx)]

omit [FiniteDimensional ℝ V]

/-- **The fundamental solution in the plane**: if `V` has dimension two, then
`Φ_k(x) = (i/4) H⁽¹⁾_0(k|x|)` for `x ≠ 0`. -/
theorem helmholtzKernel_of_finrank_eq_two (hV : finrank ℝ V = 2) (k : ℝ) {x : V} (hx : x ≠ 0) :
    helmholtzKernel V k x = I / 4 * hankelH1 0 (k * ‖x‖) := by
  have hν : besselIndex V = 0 := by
    rw [besselIndex_def, hV]
    norm_num
  rw [helmholtzKernel_of_ne_zero k hx, hν, Real.rpow_zero, ofReal_one, mul_one, ofReal_zero]

/-- **The fundamental solution in space**: if `V` has dimension three and `k > 0`, then
`Φ_k(x) = e^{ik|x|}/(4π|x|)` for `x ≠ 0`. -/
theorem helmholtzKernel_of_finrank_eq_three (hV : finrank ℝ V = 3) {k : ℝ} (hk : 0 < k) {x : V}
    (hx : x ≠ 0) : helmholtzKernel V k x = cexp (I * k * ‖x‖) / (4 * π * ‖x‖) := by
  have hν : besselIndex V = 1 / 2 := by
    rw [besselIndex_def, hV]
    norm_num
  have harg : ((k : ℂ) * ‖x‖).arg ≠ π := by
    rw [← ofReal_mul, arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  -- DLMF 10.16.1: `H⁽¹⁾_{1/2}(z) = −i (2/(πz))^{1/2} e^{iz}` off the negative real axis.
  have hH : hankelH1 (1 / 2) ((k : ℂ) * ‖x‖) =
      -I * (2 / (π * ((k : ℂ) * ‖x‖))) ^ (1 / 2 : ℂ) * cexp (I * (k * ‖x‖)) := by
    rw [hankelH1_def, besselJ_one_half harg, besselY_one_half harg,
      mul_comm I ((k : ℂ) * ‖x‖), exp_mul_I]
    linear_combination (2 / (π * ((k : ℂ) * ‖x‖))) ^ (1 / 2 : ℂ) * sin (k * ‖x‖) * I_sq
  -- For `z = k|x| > 0` the factor `(2/(πz))^{1/2}` is real, and multiplies `(k/(2π|x|))^{1/2}`
  -- to `(π|x|)⁻¹`.
  have hB : (2 / (π * ((k : ℂ) * ‖x‖))) ^ (1 / 2 : ℂ) =
      (((2 / (π * (k * ‖x‖))) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  have hAB : (k / (2 * π * ‖x‖)) ^ (1 / 2 : ℝ) * (2 / (π * (k * ‖x‖))) ^ (1 / 2 : ℝ) =
      (π * ‖x‖)⁻¹ := by
    have hsq : k / (2 * π * ‖x‖) * (2 / (π * (k * ‖x‖))) = (π * ‖x‖)⁻¹ ^ 2 := by field_simp
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow, hsq,
      Real.sqrt_sq (by positivity)]
  have hAB' := congrArg (fun t : ℝ ↦ (t : ℂ)) hAB
  push_cast at hAB'
  rw [helmholtzKernel_of_ne_zero k hx, hν, ofReal_div, ofReal_one, ofReal_ofNat, hH, hB,
    mul_assoc I]
  linear_combination (-(cexp (I * (k * ‖x‖)) * ((k / (2 * π * ‖x‖)) ^ (1 / 2 : ℝ) : ℝ) *
    ((2 / (π * (k * ‖x‖))) ^ (1 / 2 : ℝ) : ℝ) / 4)) * I_sq + cexp (I * (k * ‖x‖)) / 4 * hAB'

end TauCeti
