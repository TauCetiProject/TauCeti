/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.DivSinPi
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
quotient 10.2.3. The proof is the removable-singularity argument: the numerator vanishes at `n`
and `sin νπ` has a simple zero there, so the extension takes the ratio of their slopes at `n`,
which is holomorphic there and takes the value 10.2.4 by l'Hôpital's rule
(`Complex.differentiable_of_eq_div_sin`). Since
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
* `Complex.besselY_add_one_eq_div_sin`: 10.2.3 at the order `ν + 1`, in terms of `sin νπ` and
  `cos νπ`.
* `Complex.besselY_zero_left`: `Y_0(z) = (2/π) ∂_ν J_ν(z)|_{ν=0}` (DLMF 10.15.5).
* `Complex.differentiable_besselY_left`: for `z ≠ 0`, `ν ↦ Y_ν(z)` is entire.
* `Complex.tendsto_besselY_intCast`: for `z ≠ 0`, the quotient 10.2.3 tends to `Y_n(z)` as
  `ν → n`.
* `Complex.analyticOnNhd_besselY`: `Y_ν` is holomorphic on the slit plane.
* `Complex.besselY_zero_right`: `Y_ν(0) = 0`, a value of the junk conventions.
* `Complex.besselY_sub_one_add_besselY_add_one`, `Complex.besselY_sub_one_sub_besselY_add_one`:
  the recurrences DLMF 10.6.1 for `Y_ν`, for every order, the first for every `z` and the second,
  in which `Y′_ν` occurs, on the slit plane.
* `Complex.hasDerivAt_besselY`, `Complex.hasDerivAt_besselY'`, `Complex.deriv_besselY`:
  `Y′_ν = (ν/z) Y_ν − Y_{ν+1} = Y_{ν−1} − (ν/z) Y_ν` on the slit plane (DLMF 10.6.2).
* `Complex.besselY_ode`: Bessel's equation for `Y_ν` (DLMF 10.2.1) on the slit plane, for every
  order.
* `Complex.besselJ_neg_left`, `Complex.besselY_neg_left`: the connection formulas
  `J_{−ν} = cos(νπ) J_ν − sin(νπ) Y_ν` and `Y_{−ν} = sin(νπ) J_ν + cos(νπ) Y_ν`, for every order.
  Off the integers they are rearrangements of DLMF 10.2.3 and 10.4.5, and at the integers they are
  DLMF 10.4.1.
* `Complex.besselJ_add_one_mul_besselY_sub`, `Complex.besselJ_mul_deriv_besselY_sub`:
  `J_{ν+1} Y_ν − J_ν Y_{ν+1} = 2/(πz)` for every `z` and the Wronskian `𝒲{J_ν, Y_ν} = 2/(πz)` on the
  slit plane (DLMF 10.5.2).

## References

* *NIST Digital Library of Mathematical Functions*, 10.2.3, 10.2.4, 10.4.1, 10.4.5, 10.5.2,
  10.6.1, 10.6.2 and 10.15.5, <https://dlmf.nist.gov/10.2>, <https://dlmf.nist.gov/10.4>,
  <https://dlmf.nist.gov/10.5>, <https://dlmf.nist.gov/10.6>, <https://dlmf.nist.gov/10.15>.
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

/-- Off the integers, DLMF 10.2.3 at the order `ν + 1`, written with `sin νπ` and `cos νπ`:
`Y_{ν+1}(z) = (J_{−ν−1}(z) + J_{ν+1}(z) cos νπ) / sin νπ`. -/
theorem besselY_add_one_eq_div_sin {ν : ℂ} (hν : ν ∈ integerComplement) (z : ℂ) :
    besselY (ν + 1) z = (besselJ (-ν - 1) z + besselJ (ν + 1) z * cos (ν * π)) / sin (ν * π) := by
  have hν₁ : ν + 1 ∈ integerComplement := by
    simpa only [Int.cast_one] using (add_intCast_mem_integerComplement 1).mpr hν
  rw [besselY_eq_div_sin hν₁, add_mul, one_mul, sin_add_pi, cos_add_pi, neg_add']
  ring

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

/-- For `z ≠ 0`, `Y_ν(z)` is an entire function of the order `ν`: the quotient DLMF 10.2.3 has
removable singularities at the integers, where its values are DLMF 10.2.4. -/
theorem differentiable_besselY_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => besselY ν z := by
  have hJ := differentiable_besselJ_left hz
  refine differentiable_of_eq_div_sin
    (f := fun μ => besselJ μ z * cos (μ * π) - besselJ (-μ) z)
    ((hJ.mul (by fun_prop)).sub (hJ.comp differentiable_neg)) (fun n => ?_)
    (fun ν hν => besselY_eq_div_sin (mem_integerComplement_iff.mpr
      (not_exists.mpr fun n h => hν n h.symm)) z) (fun n => ?_)
  · rw [cos_int_mul_pi, besselJ_neg_int]
    ring
  -- At an integer `n`, the ratio of the slopes is l'Hôpital's value DLMF 10.2.4.
  have hf' : HasDerivAt (fun μ => besselJ μ z * cos (μ * π) - besselJ (-μ) z)
      (deriv (fun μ => besselJ μ z) n * cos (n * π) + besselJ n z * (-sin (n * π) * π) -
        deriv (fun μ => besselJ μ z) (-n) * (-1)) n := by
    refine ((hJ n).hasDerivAt.mul ?_).sub ?_
    · simpa using ((hasDerivAt_id (n : ℂ)).mul_const (π : ℂ)).ccos
    · exact (hJ _).hasDerivAt.comp (n : ℂ) (hasDerivAt_neg (n : ℂ))
  simp only [hf'.deriv, besselY_intCast, sin_int_mul_pi, cos_int_mul_pi,
    neg_one_zpow_eq_ite]
  split_ifs <;> ring

/-- For `z ≠ 0`, the quotient DLMF 10.2.3 tends to `Y_n(z)` as the order tends to an integer
`n`. -/
theorem tendsto_besselY_intCast {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    Tendsto (fun ν => (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π))
      (𝓝[≠] (n : ℂ)) (𝓝 (besselY n z)) :=
  tendsto_of_forall_ne_intCast
    (fun _ hν => besselY_eq_div_sin (mem_integerComplement_of_forall_ne_intCast hν) z)
    (differentiable_besselY_left hz n).continuousAt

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
  simpa only [one_mul] using bessel_ode_of_hasDerivAt (σ := 1)
    (eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw =>
      by simpa only [one_mul] using hasDerivAt_besselY ν hw) hY₁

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

/-- The Wronskian of `J_ν` and `Y_ν` is nonzero on the slit plane, for every complex order. -/
theorem besselJ_mul_deriv_besselY_sub_ne_zero (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (besselY ν) z - deriv (besselJ ν) z * besselY ν z ≠ 0 := by
  rw [besselJ_mul_deriv_besselY_sub ν hz]
  exact div_ne_zero (by norm_num)
    (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (slitPlane_ne_zero hz))

/-! ### Negative orders -/

/-- The connection formula `J_{−ν}(z) = cos(νπ) J_ν(z) − sin(νπ) Y_ν(z)`, for every order `ν` and
every `z`. Off the integers it is DLMF 10.2.3 solved for `J_{−ν}`, and at an integer order `n` it is
`J_{−n} = (−1)ⁿ J_n` (DLMF 10.4.1). -/
theorem besselJ_neg_left (ν z : ℂ) :
    besselJ (-ν) z = cos (ν * π) * besselJ ν z - sin (ν * π) * besselY ν z := by
  by_cases hν : ∃ n : ℤ, (n : ℂ) = ν
  · obtain ⟨n, rfl⟩ := hν
    rw [besselJ_neg_int, cos_int_mul_pi, sin_int_mul_pi]
    ring
  · have hν' : ν ∈ integerComplement := mem_integerComplement_iff.mpr hν
    have hs : sin (ν * π) ≠ 0 := by
      rw [mul_comm]
      exact sin_pi_mul_ne_zero hν'
    rw [besselY_eq_div_sin hν']
    field_simp
    ring

/-- The connection formula `Y_{−ν}(z) = sin(νπ) J_ν(z) + cos(νπ) Y_ν(z)`, for every order `ν` and
every `z`. Off the integers it is DLMF 10.4.5 solved for `Y_{−ν}`, and at an integer order `n` it is
`Y_{−n} = (−1)ⁿ Y_n` (DLMF 10.4.1). -/
theorem besselY_neg_left (ν z : ℂ) :
    besselY (-ν) z = sin (ν * π) * besselJ ν z + cos (ν * π) * besselY ν z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne ν 0 with rfl | hν
    · simp
    · simp [besselJ_zero, hν]
  have hJ := (differentiable_besselJ_left hz).continuous
  have hY := (differentiable_besselY_left hz).continuous
  refine congrFun (Continuous.ext_on (f := fun ν => besselY (-ν) z)
    (g := fun ν => sin (ν * π) * besselJ ν z + cos (ν * π) * besselY ν z)
    dense_integerComplement (hY.comp continuous_neg) (by fun_prop) fun ν hν => ?_) ν
  have hν' : -ν ∈ integerComplement := mem_integerComplement_iff.mpr fun ⟨n, hn⟩ =>
    mem_integerComplement_iff.mp hν ⟨-n, by push_cast; rw [hn, neg_neg]⟩
  have hs : sin (ν * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hν
  simp only [besselY_eq_div_sin hν', besselY_eq_div_sin hν, neg_neg, neg_mul, sin_neg, cos_neg]
  field_simp
  linear_combination -besselJ ν z * sin_sq_add_cos_sq (ν * π)

end Complex
