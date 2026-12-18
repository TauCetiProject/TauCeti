/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic

/-!
# The Hankel functions

The Hankel functions are `H⁽¹⁾_ν = J_ν + i Y_ν` and `H⁽²⁾_ν = J_ν − i Y_ν` (DLMF 10.4.3). For
every complex order `ν`, on the slit plane, they satisfy the recurrences DLMF 10.6.1 and 10.6.2,
solve Bessel's equation `z² w′′ + z w′ + (z² − ν²) w = 0` (DLMF 10.2.1), and have the Wronskians
`𝒲{J_ν, H⁽¹⁾_ν} = 2i/(πz)`, `𝒲{J_ν, H⁽²⁾_ν} = −2i/(πz)` and `𝒲{H⁽¹⁾_ν, H⁽²⁾_ν} = −4i/(πz)`
(DLMF 10.5.3–10.5.5). All of this follows from the corresponding facts for `J_ν` and `Y_ν`.

## Main definitions

* `Complex.hankelH1`, `Complex.hankelH2`: the Hankel functions.

## Main results

* `Complex.hankelH1_add_hankelH2`, `Complex.hankelH1_sub_hankelH2`: recover `J_ν` and `Y_ν`
  from the Hankel functions (DLMF 10.4.4).
* `Complex.hasDerivAt_hankelH1`, `Complex.hasDerivAt_hankelH2`, `Complex.hasDerivAt_hankelH1'`,
  `Complex.hasDerivAt_hankelH2'`: the derivatives (DLMF 10.6.2).
* `Complex.analyticOnNhd_hankelH1`, `Complex.analyticOnNhd_hankelH2`: holomorphy on the slit plane.
* `Complex.differentiable_hankelH1_left`, `Complex.differentiable_hankelH2_left`: entire dependence
  on the order at nonzero argument.
* `Complex.hankelH1_ode`, `Complex.hankelH2_ode`: Bessel's equation.
* `Complex.analyticAt_cpow_neg_mul_hankelH1_const_mul`,
  `Complex.hasDerivAt_cpow_neg_mul_hankelH1_const_mul`,
  `Complex.cpow_neg_mul_hankelH1_const_mul_ode`: where `z` and `kz` lie in the slit plane,
  `w(z) = z^{−ν} H⁽¹⁾_ν(kz)` is holomorphic, has derivative `−k z^{−ν} H⁽¹⁾_{ν+1}(kz)`
  (DLMF 10.6.6) and solves `w′′ + ((2ν + 1)/z) w′ + k² w = 0` (DLMF 10.13.4), the radial equation
  of the Helmholtz operator in dimension `2ν + 2`.
* `Complex.hankelH1_sub_one_add_hankelH1_add_one`, `Complex.hankelH1_sub_one_sub_hankelH1_add_one`
  and their `H⁽²⁾` analogues: DLMF 10.6.1.
* `Complex.besselJ_mul_deriv_hankelH1_sub`, `Complex.besselJ_mul_deriv_hankelH2_sub`,
  `Complex.hankelH1_mul_deriv_hankelH2_sub`: DLMF 10.5.3–10.5.5.
* `Complex.hasDerivAt_hankelH1_div_besselJ`: the derivative of `H⁽¹⁾_ν / J_ν` away from zeros of
  `J_ν` on the slit plane.

## References

* *NIST Digital Library of Mathematical Functions*, §§10.2, 10.4–10.6 and 10.13,
  <https://dlmf.nist.gov/10.4>, <https://dlmf.nist.gov/10.5>, <https://dlmf.nist.gov/10.6>,
  <https://dlmf.nist.gov/10.13>.
* N. M. Temme, *Special Functions*, Wiley, 1996, (9.5)–(9.9), pp. 222–226, and (9.16)–(9.18),
  p. 229.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (5.9.1)–(5.9.4),
  p. 113.

The statements are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/Bessel/Basic/WeberAndHankel.lean` (`hasDerivAt_hankelH1`, `hasDerivAt_hankelH2`,
`wronskian_hankelH1_hankelH2`).
-/

public section

open Filter
open scoped Real Topology

namespace Complex

/-- The Hankel function of the first kind, `H⁽¹⁾_ν(z) = J_ν(z) + i Y_ν(z)` (DLMF 10.4.3). -/
@[pp_nodot]
noncomputable def hankelH1 (ν z : ℂ) : ℂ := besselJ ν z + I * besselY ν z

/-- The Hankel function of the second kind, `H⁽²⁾_ν(z) = J_ν(z) − i Y_ν(z)` (DLMF 10.4.3). -/
@[pp_nodot]
noncomputable def hankelH2 (ν z : ℂ) : ℂ := besselJ ν z - I * besselY ν z

/-- The defining formula `H⁽¹⁾_ν(z) = J_ν(z) + i Y_ν(z)` (DLMF 10.4.3). -/
theorem hankelH1_def (ν z : ℂ) : hankelH1 ν z = besselJ ν z + I * besselY ν z := (rfl)

/-- The defining formula `H⁽²⁾_ν(z) = J_ν(z) − i Y_ν(z)` (DLMF 10.4.3). -/
theorem hankelH2_def (ν z : ℂ) : hankelH2 ν z = besselJ ν z - I * besselY ν z := (rfl)

/-- The sum of the Hankel functions is `2 J_ν(z)` (DLMF 10.4.4). -/
@[simp]
theorem hankelH1_add_hankelH2 (ν z : ℂ) :
    hankelH1 ν z + hankelH2 ν z = 2 * besselJ ν z := by
  rw [hankelH1_def, hankelH2_def]
  ring

/-- The difference of the Hankel functions is `2 i Y_ν(z)` (DLMF 10.4.4). -/
@[simp]
theorem hankelH1_sub_hankelH2 (ν z : ℂ) :
    hankelH1 ν z - hankelH2 ν z = 2 * I * besselY ν z := by
  rw [hankelH1_def, hankelH2_def]
  ring

/-- `H⁽¹⁾_ν` is holomorphic on the slit plane, for every order `ν`. -/
theorem analyticOnNhd_hankelH1 (ν : ℂ) : AnalyticOnNhd ℂ (hankelH1 ν) slitPlane := by
  rw [funext (hankelH1_def ν)]
  intro z hz
  exact (analyticAt_besselJ ν hz).add (analyticAt_const.mul (analyticOnNhd_besselY ν z hz))

/-- `H⁽²⁾_ν` is holomorphic on the slit plane, for every order `ν`. -/
theorem analyticOnNhd_hankelH2 (ν : ℂ) : AnalyticOnNhd ℂ (hankelH2 ν) slitPlane := by
  rw [funext (hankelH2_def ν)]
  intro z hz
  exact (analyticAt_besselJ ν hz).sub (analyticAt_const.mul (analyticOnNhd_besselY ν z hz))

/-- For `z ≠ 0`, `H⁽¹⁾_ν(z)` is an entire function of the order `ν`. -/
theorem differentiable_hankelH1_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => hankelH1 ν z := by
  have h := (differentiable_besselJ_left hz).add
    ((differentiable_besselY_left hz).const_mul I)
  have heq : (fun ν => hankelH1 ν z) = _ := funext fun ν => hankelH1_def ν z
  rw [heq]
  exact h

/-- For `z ≠ 0`, `H⁽²⁾_ν(z)` is an entire function of the order `ν`. -/
theorem differentiable_hankelH2_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => hankelH2 ν z := by
  have h := (differentiable_besselJ_left hz).sub
    ((differentiable_besselY_left hz).const_mul I)
  have heq : (fun ν => hankelH2 ν z) = _ := funext fun ν => hankelH2_def ν z
  rw [heq]
  exact h

/-- The derivative of `H⁽¹⁾_ν` on the slit plane: `H⁽¹⁾_ν′(z) = (ν/z) H⁽¹⁾_ν(z) − H⁽¹⁾_{ν+1}(z)`. -/
theorem hasDerivAt_hankelH1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH1 ν) (ν / z * hankelH1 ν z - hankelH1 (ν + 1) z) z := by
  refine ((hasDerivAt_besselJ ν hz).add ((hasDerivAt_besselY ν hz).const_mul I)).congr_deriv ?_
  simp only [hankelH1_def]
  ring

/-- The derivative of `H⁽²⁾_ν` on the slit plane: `H⁽²⁾_ν′(z) = (ν/z) H⁽²⁾_ν(z) − H⁽²⁾_{ν+1}(z)`. -/
theorem hasDerivAt_hankelH2 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH2 ν) (ν / z * hankelH2 ν z - hankelH2 (ν + 1) z) z := by
  refine ((hasDerivAt_besselJ ν hz).sub ((hasDerivAt_besselY ν hz).const_mul I)).congr_deriv ?_
  simp only [hankelH2_def]
  ring

/-- The derivative of `H⁽¹⁾_ν`, as a value of `deriv`. -/
theorem deriv_hankelH1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH1 ν) z = ν / z * hankelH1 ν z - hankelH1 (ν + 1) z :=
  (hasDerivAt_hankelH1 ν hz).deriv

/-- The derivative of `H⁽²⁾_ν`, as a value of `deriv`. -/
theorem deriv_hankelH2 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH2 ν) z = ν / z * hankelH2 ν z - hankelH2 (ν + 1) z :=
  (hasDerivAt_hankelH2 ν hz).deriv

/-- The derivative of `H⁽¹⁾_ν` on the slit plane, in the form
`H⁽¹⁾_ν′(z) = H⁽¹⁾_{ν−1}(z) − (ν/z) H⁽¹⁾_ν(z)`. -/
theorem hasDerivAt_hankelH1' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH1 ν) (hankelH1 (ν - 1) z - ν / z * hankelH1 ν z) z := by
  refine ((hasDerivAt_besselJ' ν hz).add ((hasDerivAt_besselY' ν hz).const_mul I)).congr_deriv ?_
  simp only [hankelH1_def]
  ring

/-- The derivative of `H⁽²⁾_ν` on the slit plane, in the form
`H⁽²⁾_ν′(z) = H⁽²⁾_{ν−1}(z) − (ν/z) H⁽²⁾_ν(z)`. -/
theorem hasDerivAt_hankelH2' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH2 ν) (hankelH2 (ν - 1) z - ν / z * hankelH2 ν z) z := by
  refine ((hasDerivAt_besselJ' ν hz).sub ((hasDerivAt_besselY' ν hz).const_mul I)).congr_deriv ?_
  simp only [hankelH2_def]
  ring

/-- Bessel's equation (DLMF 10.2.1) for `H⁽¹⁾_ν` on the slit plane, for every order `ν`. -/
theorem hankelH1_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (hankelH1 ν) z + z * deriv (hankelH1 ν) z +
      (z ^ 2 - ν ^ 2) * hankelH1 ν z = 0 := by
  have hH₁ := hasDerivAt_hankelH1' (ν + 1) hz
  rw [add_sub_cancel_right] at hH₁
  simpa only [one_mul] using bessel_ode_of_hasDerivAt (σ := 1)
    (eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw =>
      by simpa only [one_mul] using hasDerivAt_hankelH1 ν hw) hH₁

/-- Bessel's equation (DLMF 10.2.1) for `H⁽²⁾_ν` on the slit plane, for every order `ν`. -/
theorem hankelH2_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (hankelH2 ν) z + z * deriv (hankelH2 ν) z +
      (z ^ 2 - ν ^ 2) * hankelH2 ν z = 0 := by
  have hH₁ := hasDerivAt_hankelH2' (ν + 1) hz
  rw [add_sub_cancel_right] at hH₁
  simpa only [one_mul] using bessel_ode_of_hasDerivAt (σ := 1)
    (eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw =>
      by simpa only [one_mul] using hasDerivAt_hankelH2 ν hw) hH₁

/-- `w(z) = z^{−ν} H⁽¹⁾_ν(kz)` is holomorphic wherever `z` and `kz` lie in the slit plane. -/
theorem analyticAt_cpow_neg_mul_hankelH1_const_mul (ν : ℂ) {k z : ℂ} (hz : z ∈ slitPlane)
    (hkz : k * z ∈ slitPlane) :
    AnalyticAt ℂ (fun w ↦ w ^ (-ν) * hankelH1 ν (k * w)) z :=
  (analyticAt_id.cpow analyticAt_const hz).mul
    ((analyticOnNhd_hankelH1 ν _ hkz).comp (analyticAt_const.mul analyticAt_id))

/-- The derivative of `w(z) = z^{−ν} H⁽¹⁾_ν(kz)`, wherever `z` and `kz` lie in the slit plane:
`w′(z) = −k z^{−ν} H⁽¹⁾_{ν+1}(kz)` (DLMF 10.6.6 with a scaled argument). -/
theorem hasDerivAt_cpow_neg_mul_hankelH1_const_mul (ν : ℂ) {k z : ℂ} (hz : z ∈ slitPlane)
    (hkz : k * z ∈ slitPlane) :
    HasDerivAt (fun w ↦ w ^ (-ν) * hankelH1 ν (k * w))
      (-(k * (z ^ (-ν) * hankelH1 (ν + 1) (k * z)))) z := by
  have hz0 := slitPlane_ne_zero hz
  have hk0 : k ≠ 0 := left_ne_zero_of_mul (slitPlane_ne_zero hkz)
  have hH := (hasDerivAt_hankelH1 ν hkz).comp z ((hasDerivAt_id z).const_mul k)
  refine (((hasDerivAt_id z).cpow_const (c := -ν) hz).mul hH).congr_deriv ?_
  simp only [id, Function.comp_apply]
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- The derivative of `z ↦ z^{−ν} H⁽¹⁾_{ν+1}(kz)`, the step from the first to the second
derivative of `z^{−ν} H⁽¹⁾_ν(kz)`. -/
private theorem hasDerivAt_cpow_neg_mul_hankelH1_add_one_const_mul (ν : ℂ) {k z : ℂ}
    (hz : z ∈ slitPlane) (hkz : k * z ∈ slitPlane) :
    HasDerivAt (fun w ↦ w ^ (-ν) * hankelH1 (ν + 1) (k * w))
      (z ^ (-ν) * (k * hankelH1 ν (k * z) - (2 * ν + 1) / z * hankelH1 (ν + 1) (k * z))) z := by
  have hz0 := slitPlane_ne_zero hz
  have hk0 : k ≠ 0 := left_ne_zero_of_mul (slitPlane_ne_zero hkz)
  have hH := (hasDerivAt_hankelH1' (ν + 1) hkz).comp z ((hasDerivAt_id z).const_mul k)
  rw [add_sub_cancel_right] at hH
  refine (((hasDerivAt_id z).cpow_const (c := -ν) hz).mul hH).congr_deriv ?_
  simp only [id, Function.comp_apply]
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- **DLMF 10.13.4** for `H⁽¹⁾_ν`: wherever `z` and `kz` lie in the slit plane,
`w(z) = z^{−ν} H⁽¹⁾_ν(kz)` solves `w′′ + ((2ν + 1)/z) w′ + k² w = 0`. For `ν = (d − 2)/2` this is
the radial form of the Helmholtz equation `Δu + k²u = 0` in dimension `d`. -/
theorem cpow_neg_mul_hankelH1_const_mul_ode (ν : ℂ) {k z : ℂ} (hz : z ∈ slitPlane)
    (hkz : k * z ∈ slitPlane) :
    deriv^[2] (fun w ↦ w ^ (-ν) * hankelH1 ν (k * w)) z +
        (2 * ν + 1) / z * deriv (fun w ↦ w ^ (-ν) * hankelH1 ν (k * w)) z +
      k ^ 2 * (z ^ (-ν) * hankelH1 ν (k * z)) = 0 := by
  have hU : IsOpen {w : ℂ | w ∈ slitPlane ∧ k * w ∈ slitPlane} :=
    isOpen_slitPlane.inter (isOpen_slitPlane.preimage (continuous_const.mul continuous_id))
  have hd : deriv (fun w ↦ w ^ (-ν) * hankelH1 ν (k * w)) =ᶠ[𝓝 z]
      fun w ↦ -k * (w ^ (-ν) * hankelH1 (ν + 1) (k * w)) := by
    filter_upwards [hU.mem_nhds ⟨hz, hkz⟩] with w hw
    rw [(hasDerivAt_cpow_neg_mul_hankelH1_const_mul ν hw.1 hw.2).deriv, neg_mul]
  rw [Function.iterate_succ_apply, Function.iterate_one, hd.deriv_eq, hd.self_of_nhds,
    ((hasDerivAt_cpow_neg_mul_hankelH1_add_one_const_mul ν hz hkz).const_mul (-k)).deriv]
  field_simp [slitPlane_ne_zero hz]
  ring

/-- The first identity of DLMF 10.6.1 for `H⁽¹⁾_ν`. -/
theorem hankelH1_sub_one_add_hankelH1_add_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH1 (ν - 1) z + hankelH1 (ν + 1) z = 2 * ν / z * hankelH1 ν z := by
  simp only [hankelH1_def]
  linear_combination besselJ_sub_one_add_besselJ_add_one ν hz +
    I * besselY_sub_one_add_besselY_add_one ν z

/-- The first identity of DLMF 10.6.1 for `H⁽²⁾_ν`. -/
theorem hankelH2_sub_one_add_hankelH2_add_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH2 (ν - 1) z + hankelH2 (ν + 1) z = 2 * ν / z * hankelH2 ν z := by
  simp only [hankelH2_def]
  linear_combination besselJ_sub_one_add_besselJ_add_one ν hz -
    I * besselY_sub_one_add_besselY_add_one ν z

/-- The second identity of DLMF 10.6.1 for `H⁽¹⁾_ν`: `H⁽¹⁾_{ν−1} − H⁽¹⁾_{ν+1} = 2 H⁽¹⁾_ν′`. -/
theorem hankelH1_sub_one_sub_hankelH1_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    hankelH1 (ν - 1) z - hankelH1 (ν + 1) z = 2 * deriv (hankelH1 ν) z := by
  rw [deriv_hankelH1 ν hz]
  linear_combination hankelH1_sub_one_add_hankelH1_add_one ν (slitPlane_ne_zero hz)

/-- The second identity of DLMF 10.6.1 for `H⁽²⁾_ν`: `H⁽²⁾_{ν−1} − H⁽²⁾_{ν+1} = 2 H⁽²⁾_ν′`. -/
theorem hankelH2_sub_one_sub_hankelH2_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    hankelH2 (ν - 1) z - hankelH2 (ν + 1) z = 2 * deriv (hankelH2 ν) z := by
  rw [deriv_hankelH2 ν hz]
  linear_combination hankelH2_sub_one_add_hankelH2_add_one ν (slitPlane_ne_zero hz)

/-- **DLMF 10.5.3**, `𝒲{J_ν, H⁽¹⁾_ν} = 2i/(πz)` on the slit plane. -/
theorem besselJ_mul_deriv_hankelH1_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (hankelH1 ν) z - deriv (besselJ ν) z * hankelH1 ν z = 2 * I / (π * z) := by
  rw [deriv_hankelH1 ν hz, deriv_besselJ ν hz]
  simp only [hankelH1_def]
  linear_combination I * besselJ_add_one_mul_besselY_sub ν z

/-- The Wronskian (DLMF 10.5.3) gives `(H⁽¹⁾_ν / J_ν)′(z) = 2i / (π z J_ν(z)²)`
on the slit plane wherever `J_ν(z) ≠ 0`. -/
theorem hasDerivAt_hankelH1_div_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hJ : besselJ ν z ≠ 0) :
    HasDerivAt (fun w ↦ hankelH1 ν w / besselJ ν w) (2 * I / (π * z * besselJ ν z ^ 2)) z := by
  have hH := (analyticOnNhd_hankelH1 ν z hz).differentiableAt.hasDerivAt
  have hB := (analyticOnNhd_besselJ ν z hz).differentiableAt.hasDerivAt
  refine (hH.div hB hJ).congr_deriv ?_
  rw [mul_comm (deriv (hankelH1 ν) z), mul_comm (hankelH1 ν z),
    besselJ_mul_deriv_hankelH1_sub ν hz, div_div]

/-- **DLMF 10.5.4**, `𝒲{J_ν, H⁽²⁾_ν} = −2i/(πz)` on the slit plane. -/
theorem besselJ_mul_deriv_hankelH2_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (hankelH2 ν) z - deriv (besselJ ν) z * hankelH2 ν z =
      -2 * I / (π * z) := by
  rw [deriv_hankelH2 ν hz, deriv_besselJ ν hz]
  simp only [hankelH2_def]
  linear_combination -I * besselJ_add_one_mul_besselY_sub ν z

/-- **DLMF 10.5.5**, `𝒲{H⁽¹⁾_ν, H⁽²⁾_ν} = −4i/(πz)` on the slit plane. -/
theorem hankelH1_mul_deriv_hankelH2_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    hankelH1 ν z * deriv (hankelH2 ν) z - deriv (hankelH1 ν) z * hankelH2 ν z =
      -4 * I / (π * z) := by
  rw [deriv_hankelH1 ν hz, deriv_hankelH2 ν hz]
  simp only [hankelH1_def, hankelH2_def]
  linear_combination (-2 * I) * besselJ_add_one_mul_besselY_sub ν z

end Complex
