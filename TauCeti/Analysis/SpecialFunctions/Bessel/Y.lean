/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# The Bessel function of the second kind

For a complex order `ν` that is not an integer, the Bessel function of the second kind is

`Y_ν(z) = (J_ν(z) cos νπ − J_{−ν}(z)) / sin νπ`          (DLMF 10.2.3),

and at an integer order `n` it is

`Y_n(z) = π⁻¹ (∂_ν J_ν(z)|_{ν=n} + (−1)ⁿ ∂_ν J_ν(z)|_{ν=−n})`          (DLMF 10.2.4),

with the principal power in Mathlib's `Complex.besselJ`. At an integer order the quotient
10.2.3 is `0/0`, because `J_{−n} = (−1)ⁿ J_n`. This file shows that the two cases glue together:
for every `z ≠ 0`, `ν ↦ Y_ν(z)` is entire, and each integer value 10.2.4 is the limit of the
quotient 10.2.3. The proof is the removable-singularity argument: near `n`, both the numerator
and `sin νπ` vanish to first order at `n`, so the quotient is the ratio of their slopes at `n`,
which is holomorphic there and takes the value 10.2.4 by l'Hôpital's rule. Since
`∂_ν J_ν(z)` is holomorphic in `z`, `Y_ν` is holomorphic on the slit plane for every order.

Off the integers, the recurrences, the derivative, Bessel's equation and the Wronskian of `Y_ν`
follow from those of `J_ν` and `J_{−ν}`. At an integer order, the recurrence and the cross
product `J_{ν+1} Y_ν − J_ν Y_{ν+1}` follow by continuity in `ν`, and the derivative of `Y_n` is
computed by exchanging the derivatives in `z` and in `ν` of the jointly analytic
`(ν, z) ↦ J_ν(z)`.

## Main definitions

* `Complex.besselY`: the Bessel function of the second kind `Y_ν(z)`.

## Main results

* `Complex.besselY_eq_div_sin`, `Complex.besselY_intCast`: the values 10.2.3 off the integers and
  10.2.4 at the integers.
* `Complex.besselY_zero_left`: `Y_0(z) = (2/π) ∂_ν J_ν(z)|_{ν=0}` (DLMF 10.15.5).
* `Complex.differentiable_besselY_left`: for `z ≠ 0`, `ν ↦ Y_ν(z)` is entire.
* `Complex.tendsto_besselY_intCast`: for `z ≠ 0`, the quotient 10.2.3 tends to `Y_n(z)` as
  `ν → n`.
* `Complex.analyticOnNhd_besselY`: `Y_ν` is holomorphic on the slit plane.
* `Complex.besselY_zero_right`: `Y_ν(0) = 0`, a value of the junk conventions.
* `Complex.besselY_sub_one_add_besselY_add_one`, `Complex.besselY_sub_one_sub_besselY_add_one`:
  the recurrences DLMF 10.6.1 for `Y_ν`, for every order.
* `Complex.hasDerivAt_besselY`, `Complex.hasDerivAt_besselY'`, `Complex.deriv_besselY`:
  `Y′_ν = (ν/z) Y_ν − Y_{ν+1} = Y_{ν−1} − (ν/z) Y_ν` on the slit plane (DLMF 10.6.2).
* `Complex.besselY_ode`: Bessel's equation for `Y_ν` (DLMF 10.2.1), for every order.
* `Complex.besselJ_add_one_mul_besselY_sub`, `Complex.besselJ_mul_deriv_besselY_sub`:
  `J_{ν+1} Y_ν − J_ν Y_{ν+1} = 2/(πz)` and the Wronskian `𝒲{J_ν, Y_ν} = 2/(πz)` (DLMF 10.5.2).

## References

* *NIST Digital Library of Mathematical Functions*, 10.2.3, 10.2.4, 10.5.2, 10.6.1, 10.6.2 and
  10.15.5, <https://dlmf.nist.gov/10.2>, <https://dlmf.nist.gov/10.5>,
  <https://dlmf.nist.gov/10.6>, <https://dlmf.nist.gov/10.15>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 7, (5.03)–(5.05).
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.5.5)–(4.5.6).

The recurrences, the derivative and the Wronskian of `Y_ν` are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Bessel/Basic/WeberAndHankel.lean`
(`besselY_add_sub`, `hasDerivAt_besselY`, `besselY_ode_all`, `besselJ_succ_mul_besselY_sub`,
`wronskian_besselJ_besselY`); the integer-order derivative is proved here by exchanging partial
derivatives instead of a uniform limit.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

open scoped Classical in
/-- The Bessel function of the second kind `Y_ν(z)`: DLMF 10.2.3 off the integers, and DLMF 10.2.4,
`Y_n(z) = π⁻¹ (∂_ν J_ν(z)|_{ν=n} + (−1)ⁿ ∂_ν J_ν(z)|_{ν=−n})`, at an integer order `n`, with `(−1)ⁿ`
written `cos nπ`. -/
@[pp_nodot]
def besselY (ν z : ℂ) : ℂ :=
  if ∃ n : ℤ, (n : ℂ) = ν then
    (deriv (fun μ => besselJ μ z) ν + cos (ν * π) * deriv (fun μ => besselJ μ z) (-ν)) / π
  else (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π)

/-- Off the integers, `Y_ν(z) = (J_ν(z) cos νπ − J_{−ν}(z)) / sin νπ` (DLMF 10.2.3). -/
theorem besselY_eq_div_sin {ν : ℂ} (hν : ν ∈ integerComplement) (z : ℂ) :
    besselY ν z = (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π) := by
  rw [besselY, ite_eq_right]
  exact mem_integerComplement_iff.mp hν

/-- At an integer order, `Y_n(z) = π⁻¹ (∂_ν J_ν(z)|_{ν=n} + (−1)ⁿ ∂_ν J_ν(z)|_{ν=−n})`
(DLMF 10.2.4). -/
theorem besselY_intCast (n : ℤ) (z : ℂ) :
    besselY n z = (deriv (fun μ => besselJ μ z) n +
      (-1) ^ n * deriv (fun μ => besselJ μ z) (-n)) / π := by
  rw [besselY, ite_eq_left ⟨n, rfl⟩, cos_int_mul_pi]

/-- `Y_0(z) = (2/π) ∂_ν J_ν(z)|_{ν=0}` (DLMF 10.15.5). -/
theorem besselY_zero_left (z : ℂ) :
    besselY 0 z = 2 / π * deriv (fun μ => besselJ μ z) 0 := by
  rw [← Int.cast_zero, besselY_intCast]
  simp only [Int.cast_zero, neg_zero, zpow_zero, one_mul]
  ring

/-- `Y_ν(0) = 0` for every order `ν`, a value of the junk conventions at `z = 0`. -/
@[simp]
theorem besselY_zero_right (ν : ℂ) : besselY ν 0 = 0 := by
  by_cases hν : ∃ n : ℤ, (n : ℂ) = ν
  · obtain ⟨n, rfl⟩ := hν
    simp [besselY_intCast, deriv_besselJ_left_zero]
  · push Not at hν
    have h₀ : ν ≠ 0 := fun h => hν 0 (by simp [h])
    simp [besselY_eq_div_sin (mem_integerComplement_iff.mpr (not_exists.mpr hν)), besselJ_zero, h₀]

/-- Near an integer `n`, `Y_ν(z)` is the ratio of the slopes at `n` of the numerator
`J_ν(z) cos νπ − J_{−ν}(z)` and the denominator `sin νπ` of DLMF 10.2.3; both vanish at `n`. -/
private theorem besselY_eventuallyEq_dslope_div_dslope {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    (besselY · z) =ᶠ[𝓝 (n : ℂ)] fun ν =>
      dslope (fun μ => besselJ μ z * cos (μ * π) - besselJ (-μ) z) n ν /
        dslope (fun μ => sin (μ * π)) n ν := by
  set J : ℂ → ℂ := fun μ => besselJ μ z with hJ_def
  set f : ℂ → ℂ := fun μ => J μ * cos (μ * π) - J (-μ) with hf_def
  set s : ℂ → ℂ := fun μ => sin (μ * π)
  have hJ := differentiable_besselJ_left hz
  have hfn : f n = 0 := by
    simp only [hf_def, hJ_def, cos_int_mul_pi, besselJ_neg_int]
    ring
  have hsn : s n = 0 := sin_int_mul_pi n
  have hcos : cos ((n : ℂ) * π) ^ 2 = 1 := by
    rw [cos_int_mul_pi, ← zpow_natCast, ← zpow_mul]
    exact (even_two.mul_left n).neg_one_zpow
  filter_upwards [Metric.ball_mem_nhds (n : ℂ) one_pos] with ν hν
  rcases eq_or_ne ν n with rfl | hne
  · -- At `n` itself, the ratio of the derivatives is l'Hôpital's value DLMF 10.2.4.
    have hf' : HasDerivAt f (deriv J n * cos (n * π) + J n * (-sin (n * π) * π) -
        deriv J (-n) * (-1)) n := by
      refine ((hJ n).hasDerivAt.mul ?_).sub ?_
      · simpa using ((hasDerivAt_id (n : ℂ)).mul_const (π : ℂ)).ccos
      · exact (hJ _).hasDerivAt.comp (n : ℂ) (hasDerivAt_neg (n : ℂ))
    have hs' : deriv s n = cos (n * π) * π := by
      simpa only [s, ← cos_int_mul_pi n, mul_comm] using deriv_sin_pi_mul_intCast n
    rw [dslope_same, dslope_same, hf'.deriv, hs', besselY,
      ite_eq_left ⟨n, rfl⟩, sin_int_mul_pi]
    have hc₀ : cos (n * π) ≠ 0 := by
      intro h
      simp [h] at hcos
    field_simp
    linear_combination (deriv J (-n)) * hcos
  · -- Away from `n`, the ball contains no integer, and the slopes cancel the factor `ν - n`.
    rw [besselY_eq_div_sin (mem_integerComplement_iff.mpr (not_exists.mpr fun n h =>
      TauCeti.ne_intCast_of_mem_ball hν hne n h.symm)), dslope_of_ne _ hne,
      dslope_of_ne _ hne]
    simp only [slope_def_field, hfn, hsn, sub_zero]
    exact (div_div_div_cancel_right₀ (sub_ne_zero.mpr hne) _ _).symm

/-- For `z ≠ 0`, `Y_ν(z)` is an entire function of the order `ν`: the quotient DLMF 10.2.3 has
removable singularities at the integers, where its values are DLMF 10.2.4. -/
theorem differentiable_besselY_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => besselY ν z := by
  have hJ := differentiable_besselJ_left hz
  have hf : Differentiable ℂ fun μ => besselJ μ z * cos (μ * π) - besselJ (-μ) z :=
    (hJ.mul (by fun_prop)).sub (hJ.comp differentiable_neg)
  have hs : Differentiable ℂ fun μ : ℂ => sin (μ * π) := by fun_prop
  intro ν₀
  by_cases hs₀ : sin (ν₀ * π) = 0
  · obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp hs₀
    obtain rfl : ν₀ = n := mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hn
    refine DifferentiableAt.congr_of_eventuallyEq ?_ (besselY_eventuallyEq_dslope_div_dslope hz n)
    have hd (g : ℂ → ℂ) (hg : Differentiable ℂ g) : DifferentiableAt ℂ (dslope g n) n :=
      ((differentiableOn_dslope univ_mem).mpr hg.differentiableOn).differentiableAt univ_mem
    refine (hd _ hf).div (hd _ hs) ?_
    have hs' : deriv (fun μ : ℂ => sin (μ * π)) n = π * (-1) ^ n := by
      simpa only [mul_comm] using deriv_sin_pi_mul_intCast n
    rw [dslope_same, hs']
    exact mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (zpow_ne_zero _ (by norm_num))
  · refine DifferentiableAt.congr_of_eventuallyEq ((hf ν₀).div (hs ν₀) hs₀) ?_
    filter_upwards [(hs ν₀).continuousAt.eventually_ne hs₀] with ν hν
    refine besselY_eq_div_sin (mem_integerComplement_iff.mpr (not_exists.mpr fun m hm => hν ?_)) z
    rw [← hm, sin_int_mul_pi]

/-- For `z ≠ 0`, the quotient DLMF 10.2.3 tends to `Y_n(z)` as the order tends to an integer
`n`. -/
theorem tendsto_besselY_intCast {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    Tendsto (fun ν => (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π))
      (𝓝[≠] (n : ℂ)) (𝓝 (besselY n z)) := by
  refine ((differentiable_besselY_left hz n).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (n : ℂ) one_pos),
    self_mem_nhdsWithin] with ν hν hne
  exact besselY_eq_div_sin (mem_integerComplement_iff.mpr (not_exists.mpr fun n h =>
    TauCeti.ne_intCast_of_mem_ball hν hne n h.symm)) z

/-- `Y_ν` is holomorphic on the slit plane, for every order `ν`. -/
theorem analyticOnNhd_besselY (ν : ℂ) : AnalyticOnNhd ℂ (besselY ν) slitPlane := by
  by_cases hν : ∃ n : ℤ, (n : ℂ) = ν
  · obtain ⟨n, rfl⟩ := hν
    rw [funext (besselY_intCast n)]
    intro z hz
    exact ((analyticOnNhd_deriv_besselJ_left _ z hz).add
      (analyticAt_const.mul (analyticOnNhd_deriv_besselJ_left _ z hz))).div_const
  · push Not at hν
    rw [funext (besselY_eq_div_sin (mem_integerComplement_iff.mpr (not_exists.mpr hν)))]
    intro z hz
    exact (((analyticAt_besselJ ν hz).mul analyticAt_const).sub
      (analyticAt_besselJ (-ν) hz)).div_const

/-! ### Recurrences and the derivative of `Y_ν` -/

/-- The first identity of DLMF 10.6.1 for `Y_ν`: `Y_{ν−1}(z) + Y_{ν+1}(z) = (2ν/z) Y_ν(z)` for
every `z` and every order `ν`. -/
theorem besselY_sub_one_add_besselY_add_one (ν z : ℂ) :
    besselY (ν - 1) z + besselY (ν + 1) z = 2 * ν / z * besselY ν z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [besselY_zero_right]
  have hY := (differentiable_besselY_left hz).continuous
  refine congrFun (Continuous.ext_on
    (f := fun ν => besselY (ν - 1) z + besselY (ν + 1) z) (g := fun ν => 2 * ν / z * besselY ν z)
    dense_integerComplement
    ((hY.comp (continuous_sub_right 1)).add (hY.comp (continuous_id.add continuous_const)))
    (((continuous_const.mul continuous_id).div_const z).mul hY) fun ν hν' => ?_) ν
  have hνadd : ν + 1 ∈ integerComplement := by
    simpa only [Int.cast_one] using
      (add_intCast_mem_integerComplement (x := ν) 1).mpr hν'
  have hνsub : ν - 1 ∈ integerComplement := by
    simpa only [Int.cast_neg, Int.cast_one, sub_eq_add_neg] using
      (add_intCast_mem_integerComplement (x := ν) (-1)).mpr hν'
  have hJ₁ := besselJ_sub_one_add_besselJ_add_one ν hz
  have hJ₂ := besselJ_sub_one_add_besselJ_add_one (-ν) hz
  simp only [besselY_eq_div_sin hν', besselY_eq_div_sin hνsub,
    besselY_eq_div_sin hνadd, sub_mul, add_mul, one_mul, cos_sub_pi,
    cos_add_pi, sin_sub_pi, sin_add_pi, neg_sub', sub_neg_eq_add, neg_add']
  linear_combination (cos (ν * π) / sin (ν * π)) * hJ₁ + (1 / sin (ν * π)) * hJ₂

/-- The derivative of `Y_n` at an integer order `n`. -/
private theorem hasDerivAt_besselY_intCast (n : ℤ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselY n) (n / z * besselY n z - besselY (n + 1) z) z := by
  refine (((hasDerivAt_deriv_besselJ_left n hz).add
    ((hasDerivAt_deriv_besselJ_left (-n) hz).const_mul ((-1 : ℂ) ^ n))).div_const
      (π : ℂ)).congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall (besselY_intCast n))
  have hrec := deriv_besselJ_left_sub_one_add_add_one z (-n)
  have hJ := besselJ_neg_int n z
  have hs : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    exact (even_two.mul_left n).neg_one_zpow
  rw [show (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) by push_cast; ring, besselY_intCast, besselY_intCast,
    zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  push_cast
  rw [show -((n : ℂ) + 1) = -n - 1 by ring]
  linear_combination (-(-1 : ℂ) ^ n / π) * hrec - ((-1 : ℂ) ^ n / (π * z)) * hJ -
    (besselJ n z / (π * z)) * hs

/-- The derivative of the Bessel function of the second kind on the slit plane, for every order:
`Y_ν′(z) = (ν / z) Y_ν(z) − Y_{ν+1}(z)`. -/
theorem hasDerivAt_besselY (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselY ν) (ν / z * besselY ν z - besselY (ν + 1) z) z := by
  by_cases hν : ∃ n : ℤ, (n : ℂ) = ν
  · obtain ⟨n, rfl⟩ := hν
    exact hasDerivAt_besselY_intCast n hz
  · push Not at hν
    have hν' : ν ∈ integerComplement := mem_integerComplement_iff.mpr (not_exists.mpr hν)
    have hνadd : ν + 1 ∈ integerComplement := by
      simpa only [Int.cast_one] using (add_intCast_mem_integerComplement 1).mpr hν'
    refine ((((hasDerivAt_besselJ ν hz).mul_const (cos (ν * π))).sub
      (hasDerivAt_besselJ' (-ν) hz)).div_const (sin (ν * π))).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall (besselY_eq_div_sin hν'))
    simp only [besselY_eq_div_sin hν', besselY_eq_div_sin hνadd, add_mul,
      one_mul, cos_add_pi, sin_add_pi, neg_add']
    ring

/-- The derivative of the Bessel function of the second kind on the slit plane, in the form
`Y_ν′(z) = Y_{ν−1}(z) − (ν / z) Y_ν(z)`. -/
theorem hasDerivAt_besselY' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselY ν) (besselY (ν - 1) z - ν / z * besselY ν z) z := by
  refine (hasDerivAt_besselY ν hz).congr_deriv ?_
  linear_combination -besselY_sub_one_add_besselY_add_one ν z

/-- The derivative of the Bessel function of the second kind on the slit plane, as a value of
`deriv`: `Y_ν′(z) = (ν / z) Y_ν(z) − Y_{ν+1}(z)`. -/
theorem deriv_besselY (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselY ν) z = ν / z * besselY ν z - besselY (ν + 1) z :=
  (hasDerivAt_besselY ν hz).deriv

/-- The second identity of DLMF 10.6.1 for `Y_ν`: `Y_{ν−1}(z) − Y_{ν+1}(z) = 2 Y_ν′(z)` on the
slit plane. -/
theorem besselY_sub_one_sub_besselY_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselY (ν - 1) z - besselY (ν + 1) z = 2 * deriv (besselY ν) z := by
  rw [deriv_besselY ν hz]
  linear_combination besselY_sub_one_add_besselY_add_one ν z

/-- Bessel's equation (DLMF 10.2.1) for `Y_ν`: on the slit plane,
`z² Y_ν''(z) + z Y_ν′(z) + (z² − ν²) Y_ν(z) = 0`, for every complex order `ν`. -/
theorem besselY_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (besselY ν) z + z * deriv (besselY ν) z + (z ^ 2 - ν ^ 2) * besselY ν z =
      0 := by
  have hY₁ := hasDerivAt_besselY' (ν + 1) hz
  rw [add_sub_cancel_right] at hY₁
  exact bessel_ode_of_hasDerivAt
    (eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw => hasDerivAt_besselY ν hw) hY₁

/-! ### The Wronskian of `J_ν` and `Y_ν` -/

/-- The cross product `J_{ν+1}(z) Y_ν(z) − J_ν(z) Y_{ν+1}(z) = 2/(πz)`, for every order `ν`; at
`z = 0` both sides vanish. -/
theorem besselJ_add_one_mul_besselY_sub (ν z : ℂ) :
    besselJ (ν + 1) z * besselY ν z - besselJ ν z * besselY (ν + 1) z = 2 / (π * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [besselY_zero_right]
  have hJ := differentiable_besselJ_left hz
  have hY := differentiable_besselY_left hz
  refine congrFun (Continuous.ext_on
    (f := fun ν => besselJ (ν + 1) z * besselY ν z - besselJ ν z * besselY (ν + 1) z)
    (g := fun _ => 2 / (π * z)) dense_integerComplement
    (((hJ.continuous.comp (continuous_id.add continuous_const)).mul hY.continuous).sub
      (hJ.continuous.mul (hY.continuous.comp (continuous_id.add continuous_const))))
    continuous_const fun ν hν' => ?_) ν
  have hνadd : ν + 1 ∈ integerComplement := by
    simpa only [Int.cast_one] using
      (add_intCast_mem_integerComplement (x := ν) 1).mpr hν'
  have hs : sin (ν * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hν'
  have h := besselJ_mul_besselJ_neg_sub_one_add ν z
  simp only [besselY_eq_div_sin hν', besselY_eq_div_sin hνadd, add_mul,
    one_mul, cos_add_pi, sin_add_pi, neg_add']
  calc _ = -(besselJ ν z * besselJ (-ν - 1) z + besselJ (ν + 1) z * besselJ (-ν) z) /
        sin (ν * π) := by ring
    _ = 2 / (π * z) := by
      rw [h]
      field_simp

/-- **DLMF 10.5.2**, the Wronskian `𝒲{J_ν, Y_ν} = J_ν Y′_ν − J′_ν Y_ν = 2/(πz)` on the slit plane,
for every order `ν`. -/
theorem besselJ_mul_deriv_besselY_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (besselY ν) z - deriv (besselJ ν) z * besselY ν z = 2 / (π * z) := by
  rw [deriv_besselY ν hz, deriv_besselJ ν hz,
    ← besselJ_add_one_mul_besselY_sub ν z]
  ring

end Complex
