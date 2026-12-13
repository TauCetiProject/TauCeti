/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic

/-!
# The derivative, the recurrences, the equation and the Wronskian of `K_ν`

For every complex order `ν`, the modified Bessel function `K_ν` of the second kind satisfies the
recurrences

`K_{ν−1}(z) − K_{ν+1}(z) = −(2ν/z) K_ν(z)`,  `K_{ν−1}(z) + K_{ν+1}(z) = −2 K′_ν(z)`,

and `K′_ν(z) = (ν/z) K_ν(z) − K_{ν+1}(z) = −K_{ν−1}(z) − (ν/z) K_ν(z)` on the slit plane. These are
DLMF 10.29.1–10.29.2 for `𝒵_ν = e^{νπi} K_ν`, divided by `e^{νπi}` (the factor `e^{(ν±1)πi}` is
`−e^{νπi}`). Consequently `K_ν` is holomorphic on the slit plane and solves the modified Bessel
equation `z² w'' + z w' − (z² + ν²) w = 0` (DLMF 10.25.1) there. With the product identity
DLMF 10.28.2 they give the Wronskian `𝒲{K_ν, I_ν} = 1/z`, and the derivatives of `z^{±ν} K_ν(z)`
(DLMF 10.29.4 with `k = 1`).

Off the integers these follow from the definition `K_ν = ½π (I_{−ν} − I_ν) / sin νπ` and the
corresponding facts for `I_{±ν}`. The first recurrence extends to the integers because
`ν ↦ K_ν(z)` is entire. At an integer order `n`, `K_n(z)` is a combination of the order
derivatives `∂_ν I_ν(z)` at `ν = ±n` (DLMF 10.27.5), and its derivative in `z` is computed by
exchanging the two partial derivatives of `I_ν(z)`.

## Main results

* `Complex.two_mul_self_mul_besselK`: `2ν K_ν(z) = z K_{ν+1}(z) − z K_{ν−1}(z)`, the first
  identity of DLMF 10.29.1, for every order and argument.
* `Complex.hasDerivAt_besselK`, `Complex.hasDerivAt_besselK'`, `Complex.deriv_besselK`: the
  derivative DLMF 10.29.2 on the slit plane, for every order.
* `Complex.besselK_sub_one_add_besselK_add_one`: `K_{ν−1} + K_{ν+1} = −2 K′_ν`, the second
  identity of DLMF 10.29.1.
* `Complex.analyticOnNhd_besselK`: `K_ν` is holomorphic on the slit plane.
* `Complex.besselK_ode`: the modified Bessel equation DLMF 10.25.1 for `K_ν`.
* `Complex.besselK_mul_deriv_besselI_sub`: the Wronskian `𝒲{K_ν, I_ν} = 1/z` (DLMF 10.28.2).
* `Complex.hasDerivAt_cpow_mul_besselK`, `Complex.hasDerivAt_cpow_neg_mul_besselK`: the
  derivatives `(z^{±ν} K_ν)′ = −z^{±ν} K_{ν∓1}` (DLMF 10.29.4 with `k = 1`).

## References

* *NIST Digital Library of Mathematical Functions*, §§10.25, 10.27, 10.28 and 10.29,
  <https://dlmf.nist.gov/10.29>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.25)–(9.31), pp. 232–233, and (9.34)–(9.36), p. 234.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (5.7.1)–(5.7.4),
  pp. 108–109, and (5.7.9), p. 110.

The recurrences and the derivative are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Bessel/Basic/SecondKind.lean`
(`besselK_add_sub`, `hasDerivAt_besselK_of_not_int`, `hasDerivAt_besselK`, `besselK_ode_all`);
the integer-order derivative is proved here by exchanging partial derivatives, as for Tau Ceti's
`Complex.hasDerivAt_besselY`, instead of a uniform limit.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

/-- The first identity of DLMF 10.29.1 for `K_ν`: `2ν K_ν(z) = z K_{ν+1}(z) − z K_{ν−1}(z)`, that
is, `K_{ν−1}(z) − K_{ν+1}(z) = −(2ν/z) K_ν(z)`, for every order `ν` and every `z`; at `z = 0` both
sides vanish. -/
theorem two_mul_self_mul_besselK (ν z : ℂ) :
    2 * ν * besselK ν z = z * besselK (ν + 1) z - z * besselK (ν - 1) z := by
  have hK := (differentiable_besselK_left z).continuous
  refine congrFun (Continuous.ext_on
    (f := fun ν => 2 * ν * besselK ν z)
    (g := fun ν => z * besselK (ν + 1) z - z * besselK (ν - 1) z)
    dense_integerComplement ((continuous_const.mul continuous_id).mul hK)
    ((continuous_const.mul (hK.comp (continuous_id.add continuous_const))).sub
      (continuous_const.mul (hK.comp (continuous_sub_right 1)))) fun ν hν' => ?_) ν
  have hν : ∀ n : ℤ, ν ≠ n := fun n hn => (mem_integerComplement_iff.mp hν') ⟨n, hn.symm⟩
  have hνadd : ν + 1 ∈ integerComplement := by
    simpa only [Int.cast_one] using (add_intCast_mem_integerComplement 1).mpr hν'
  have hνsub : ν - 1 ∈ integerComplement := by
    simpa only [Int.cast_neg, Int.cast_one, sub_eq_add_neg] using
      (add_intCast_mem_integerComplement (-1)).mpr hν'
  have hs : sin (ν * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hν'
  have hI₁ := two_mul_self_mul_besselI ν z
  have hI₂ := two_mul_self_mul_besselI (-ν) z
  dsimp only
  rw [besselK_eq_div_sin hν, besselK_eq_div_sin (fun n hn => hνadd ⟨n, hn.symm⟩),
    besselK_eq_div_sin (fun n hn => hνsub ⟨n, hn.symm⟩)]
  simp only [add_mul, one_mul, sub_mul, sin_add_pi, sin_sub_pi, neg_add', neg_sub',
    sub_neg_eq_add]
  field_simp
  linear_combination -hI₁ - hI₂

/-- The derivative of `K_n` at an integer order `n`, from the derivative in `z` of the order
derivatives `∂_ν I_ν(z)` at `ν = ±n`. -/
private theorem hasDerivAt_besselK_intCast (n : ℤ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselK n) (n / z * besselK n z - besselK (n + 1) z) z := by
  refine (((hasDerivAt_deriv_besselI_left n hz).add
    (hasDerivAt_deriv_besselI_left (-n) hz)).const_mul (-(-1 : ℂ) ^ n / 2)).congr_deriv ?_
    |>.congr_of_eventuallyEq (Eventually.of_forall (besselK_intCast n))
  have hrec := deriv_besselI_left_sub_one_sub_add_one z (-n)
  have hI := besselI_neg_int n z
  rw [show (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) by push_cast; ring, besselK_intCast, besselK_intCast,
    zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  push_cast
  rw [show -((n : ℂ) + 1) = -n - 1 by ring, show -(n : ℂ) + 1 = -n + 1 by ring]
  have hz0 := slitPlane_ne_zero hz
  have hrec' : z * (deriv (fun ν => besselI ν z) (-n - 1) -
      deriv (fun ν => besselI ν z) (-n + 1)) =
        2 * besselI (-n) z - 2 * n * deriv (fun ν => besselI ν z) (-n) := by
    rw [hrec]
    field_simp
    ring
  field_simp
  linear_combination hrec' + hI

/-- The derivative of `K_ν` on the slit plane, for every order (DLMF 10.29.2):
`K_ν′(z) = (ν / z) K_ν(z) − K_{ν+1}(z)`. -/
theorem hasDerivAt_besselK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselK ν) (ν / z * besselK ν z - besselK (ν + 1) z) z := by
  by_cases hν : ∃ n : ℤ, (n : ℂ) = ν
  · obtain ⟨n, rfl⟩ := hν
    exact hasDerivAt_besselK_intCast n hz
  push Not at hν
  have hν' : ∀ n : ℤ, ν ≠ n := fun n hn => hν n hn.symm
  have hνadd : ν + 1 ∈ integerComplement := by
    simpa only [Int.cast_one] using
      (add_intCast_mem_integerComplement 1).mpr (mem_integerComplement_iff.mpr (not_exists.mpr hν))
  refine (((hasDerivAt_besselI' (-ν) hz).sub (hasDerivAt_besselI ν hz)).const_mul (π / 2 : ℂ)
    |>.div_const (sin (ν * π))).congr_deriv ?_
    |>.congr_of_eventuallyEq (Eventually.of_forall fun w => besselK_eq_div_sin hν' w)
  rw [besselK_eq_div_sin hν', besselK_eq_div_sin (fun n hn => hνadd ⟨n, hn.symm⟩)]
  simp only [add_mul, one_mul, sin_add_pi, neg_add', div_neg]
  have hz0 := slitPlane_ne_zero hz
  field_simp
  ring

/-- The derivative of `K_ν` on the slit plane, in the form
`K_ν′(z) = −K_{ν−1}(z) − (ν / z) K_ν(z)` (DLMF 10.29.2). -/
theorem hasDerivAt_besselK' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselK ν) (-besselK (ν - 1) z - ν / z * besselK ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_besselK ν hz).congr_deriv ?_
  have h := two_mul_self_mul_besselK ν z
  field_simp
  linear_combination h

/-- The derivative of `K_ν` on the slit plane, as a value of `deriv`:
`K_ν′(z) = (ν / z) K_ν(z) − K_{ν+1}(z)`. -/
theorem deriv_besselK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselK ν) z = ν / z * besselK ν z - besselK (ν + 1) z :=
  (hasDerivAt_besselK ν hz).deriv

/-- The second identity of DLMF 10.29.1 for `K_ν`: `K_{ν−1}(z) + K_{ν+1}(z) = −2 K_ν′(z)` on the
slit plane. -/
theorem besselK_sub_one_add_besselK_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselK (ν - 1) z + besselK (ν + 1) z = -2 * deriv (besselK ν) z := by
  rw [deriv_besselK ν hz]
  have hz0 := slitPlane_ne_zero hz
  have h := two_mul_self_mul_besselK ν z
  field_simp
  linear_combination h

/-- `K_ν` is holomorphic on the slit plane, for every order `ν`. -/
theorem analyticOnNhd_besselK (ν : ℂ) : AnalyticOnNhd ℂ (besselK ν) slitPlane :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (hasDerivAt_besselK ν hz).differentiableAt.differentiableWithinAt)
    isOpen_slitPlane

/-- **The modified Bessel equation** (DLMF 10.25.1) for `K_ν`: on the slit plane,
`z² K_ν′′(z) + z K_ν′(z) − (z² + ν²) K_ν(z) = 0`, for every complex order `ν`. -/
theorem besselK_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (besselK ν) z + z * deriv (besselK ν) z - (z ^ 2 + ν ^ 2) * besselK ν z =
      0 := by
  have hK₁ := (hasDerivAt_besselK' (ν + 1) hz).neg
  rw [add_sub_cancel_right] at hK₁
  have h := bessel_ode_of_hasDerivAt (σ := -1) (g := fun w => -besselK (ν + 1) w)
    (eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw =>
      (hasDerivAt_besselK ν hw).congr_deriv (by ring)) (hK₁.congr_deriv (by ring))
  linear_combination h

/-- **DLMF 10.28.2**, the Wronskian `𝒲{K_ν, I_ν} = K_ν I′_ν − K′_ν I_ν = 1/z` on the slit plane. -/
theorem besselK_mul_deriv_besselI_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselK ν z * deriv (besselI ν) z - deriv (besselK ν) z * besselI ν z = 1 / z := by
  rw [deriv_besselI ν hz, deriv_besselK ν hz, ← besselI_mul_besselK_add ν z]
  ring

/-- The derivative of `z^ν K_ν(z)` on the slit plane is `−z^ν K_{ν−1}(z)` (DLMF 10.29.4 with
`k = 1`, after dividing out `e^{νπi}`). -/
theorem hasDerivAt_cpow_mul_besselK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ ν * besselK ν w) (-(z ^ ν * besselK (ν - 1) z)) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := ν) hz).mul (hasDerivAt_besselK' ν hz)).congr_deriv
    ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- The derivative of `z^{−ν} K_ν(z)` on the slit plane is `−z^{−ν} K_{ν+1}(z)` (DLMF 10.29.4
with `k = 1`, after dividing out `e^{νπi}`). -/
theorem hasDerivAt_cpow_neg_mul_besselK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ (-ν) * besselK ν w) (-(z ^ (-ν) * besselK (ν + 1) z)) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := -ν) hz).mul (hasDerivAt_besselK ν hz)).congr_deriv
    ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

end Complex
