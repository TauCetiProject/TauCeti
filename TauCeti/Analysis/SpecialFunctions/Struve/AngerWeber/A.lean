/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
public import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Series
import TauCeti.Analysis.SpecialFunctions.Trigonometric.DivSinPi
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# The Anger–Weber function `𝐀_ν`

The Anger–Weber function measures how far the Anger function `𝐉_ν` is from the Bessel function
`J_ν`. Off the integers it is

`𝐀_ν(z) = (𝐉_ν(z) − J_ν(z)) / sin νπ`,

and at an integer order `n`, where the quotient is `0/0` because `𝐉_n = J_n`, it is the ratio of
the slopes in the order, `𝐀_n(z) = (π cos nπ)⁻¹ ∂_ν(𝐉_ν(z) − J_ν(z))|_{ν=n}`. For every `z ≠ 0`
the two cases glue to an entire function of `ν`, whose value at `n` is the limit of the quotient;
at `z = 0` the integer-order formula is only a totalized value (the quotient has a pole at
`ν = 0`). In every case

`𝐉_ν(z) = J_ν(z) + sin(νπ) 𝐀_ν(z)`                                   (DLMF 11.10.15)

holds for every order. With the Weber function `𝐄_ν` and the Bessel function of the second kind
`Y_ν` it gives

`𝐄_ν(z) = −Y_ν(z) − cos(νπ) 𝐀_ν(z) − 𝐀_{−ν}(z)`                       (DLMF 11.10.16)

and their instances at the opposite order `−ν`. For `Re z > 0` the function has the
Laplace integral `𝐀_ν(z) = π⁻¹ ∫₀^∞ e^{−νt − z sinh t} dt` (DLMF 11.10.4), which is how it enters
the large-argument and large-order expansions of `𝐉_ν` and `𝐄_ν`; that integral is not proved
here.

As a function of `z`, `𝐀_ν` is holomorphic on the slit plane, satisfies the three-term recurrence
`𝐀_{ν−1}(z) + 𝐀_{ν+1}(z) = 2/(πz) − (2ν/z) 𝐀_ν(z)` and the derivative formula
`2 𝐀_ν′(z) = 𝐀_{ν+1}(z) − 𝐀_{ν−1}(z)`, and solves the inhomogeneous Bessel equation

`z² 𝐀_ν′′(z) + z 𝐀_ν′(z) + (z² − ν²) 𝐀_ν(z) = (z − ν)/π`.

The signs differ from those of `J_ν` because `sin((ν ± 1)π) = −sin νπ`.

## Main definitions

* `Complex.angerWeberA`: the Anger–Weber function `𝐀_ν(z)`.

## Main results

* `Complex.angerWeberA_eq_div_sin`, `Complex.angerWeberA_intCast`: the values off the integers
  and at the integers.
* `Complex.differentiable_angerWeberA`: for `z ≠ 0`, `ν ↦ 𝐀_ν(z)` is entire;
  `Complex.tendsto_angerWeberA_intCast`: its value at an integer is the limit of the quotient.
* `Complex.angerJ_eq_besselJ_add`, `Complex.angerJ_neg_eq_besselJ_neg_sub`: DLMF 11.10.15 and
  its instance at `−ν`, for every order and argument.
* `Complex.weberE_eq_neg_besselY_sub`, `Complex.weberE_neg_eq_neg_besselY_neg_sub`: DLMF 11.10.16
  and its instance at `−ν`, for every order and `z ≠ 0`.
* `Complex.hasDerivAt_angerWeberA`, `Complex.analyticOnNhd_angerWeberA`: the derivative formula
  and holomorphy on the slit plane, for every order.
* `Complex.angerWeberA_sub_one_add_angerWeberA_add_one`: the three-term recurrence.
* `Complex.angerWeberA_ode`: the inhomogeneous Bessel equation of `𝐀_ν`.

## Implementation notes

The gluing in the order is the removable-singularity argument for `f(ν) / sin νπ` with `f`
entire and vanishing at the integers (`Complex.differentiable_of_eq_div_sin`), as for `Y_ν`.
Off the integers the recurrence, the derivative and the equation follow from those of `𝐉_ν` and
`J_ν`. At an integer order the recurrence follows by continuity in `ν`, and the derivative by
exchanging the derivatives in `z` and in `ν` of the jointly analytic `(ν, z) ↦ 𝐉_ν(z) − J_ν(z)`;
the equation is then algebra on the recurrence and the derivative, at every order.

## References

* *NIST Digital Library of Mathematical Functions*, 11.10.4–11.10.7 and 11.10.15–11.10.16,
  <https://dlmf.nist.gov/11.10>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 3, Ex. 13.3.
* R. B. Dingle, *Asymptotic Expansions: Their Derivation and Interpretation*, Academic Press,
  1973, Ch. XIX §3.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

open scoped Classical in
/-- The Anger–Weber function `𝐀_ν(z)`: `(𝐉_ν(z) − J_ν(z)) / sin νπ` off the integers
(DLMF 11.10.15), and `(π cos nπ)⁻¹ ∂_ν(𝐉_ν(z) − J_ν(z))|_{ν=n}` at an integer order `n`. For
`z ≠ 0` this is the limit of the quotient there (`Complex.tendsto_angerWeberA_intCast`); at
`z = 0` it is a totalized value, since the quotient has a pole at `ν = 0`. -/
@[pp_nodot]
def angerWeberA (ν z : ℂ) : ℂ :=
  if ∃ n : ℤ, (n : ℂ) = ν then
    deriv (fun μ => angerJ μ z - besselJ μ z) ν / ((π : ℂ) * cos (ν * π))
  else (angerJ ν z - besselJ ν z) / sin (ν * π)

/-- An order different from every integer lies in `integerComplement`. -/
private theorem mem_integerComplement_of_ne_intCast {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) :
    ν ∈ integerComplement :=
  mem_integerComplement_iff.mpr (not_exists.mpr fun n h => hν n h.symm)

/-- Off the integers, `sin νπ ≠ 0`. -/
private theorem sin_mul_pi_ne_zero {ν : ℂ} (hν : ν ∈ integerComplement) : sin (ν * π) ≠ 0 := by
  rw [mul_comm]
  exact sin_pi_mul_ne_zero hν

/-- Off the integers, `𝐀_ν(z) = (𝐉_ν(z) − J_ν(z)) / sin νπ`. -/
theorem angerWeberA_eq_div_sin {ν : ℂ} (hν : ν ∈ integerComplement) (z : ℂ) :
    angerWeberA ν z = (angerJ ν z - besselJ ν z) / sin (ν * π) := by
  rw [angerWeberA, ite_eq_right]
  exact mem_integerComplement_iff.mp hν

/-- At an integer order, `𝐀_n(z) = (−1)ⁿ π⁻¹ ∂_ν(𝐉_ν(z) − J_ν(z))|_{ν=n}`. -/
theorem angerWeberA_intCast (n : ℤ) (z : ℂ) :
    angerWeberA n z = (-1) ^ n * deriv (fun μ => angerJ μ z - besselJ μ z) n / π := by
  have h : ((-1 : ℂ) ^ n)⁻¹ = (-1) ^ n := by rw [← inv_zpow, inv_neg_one]
  rw [angerWeberA, ite_eq_left ⟨n, rfl⟩, cos_int_mul_pi, div_eq_mul_inv, mul_inv, h]
  ring

/-- For `z ≠ 0`, `𝐉_ν(z) − J_ν(z)` is an entire function of the order. -/
private theorem differentiable_angerJ_sub_besselJ {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => angerJ ν z - besselJ ν z := fun ν =>
  (hasDerivAt_angerJ_order z ν).differentiableAt.sub (differentiable_besselJ_left hz ν)

/-- For `z ≠ 0`, `𝐀_ν(z)` is an entire function of the order `ν`: the quotient
`(𝐉_ν(z) − J_ν(z)) / sin νπ` has removable singularities at the integers, where its values are
those of `Complex.angerWeberA`. -/
theorem differentiable_angerWeberA {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => angerWeberA ν z :=
  differentiable_of_eq_div_sin (differentiable_angerJ_sub_besselJ hz)
    (fun n => by simp)
    (fun _ hν => angerWeberA_eq_div_sin (mem_integerComplement_of_ne_intCast hν) z)
    (fun n => angerWeberA_intCast n z)

/-- For `z ≠ 0`, the quotient `(𝐉_ν(z) − J_ν(z)) / sin νπ` tends to `𝐀_n(z)` as the order tends
to an integer `n`. -/
theorem tendsto_angerWeberA_intCast {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    Tendsto (fun ν => (angerJ ν z - besselJ ν z) / sin (ν * π)) (𝓝[≠] (n : ℂ))
      (𝓝 (angerWeberA n z)) := by
  refine ((differentiable_angerWeberA hz n).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (n : ℂ) one_pos),
    self_mem_nhdsWithin] with ν hν hne
  exact angerWeberA_eq_div_sin (mem_integerComplement_of_ne_intCast
    (TauCeti.ne_intCast_of_mem_ball hν hne)) z

/-! ### Relations with the Anger, Weber and Bessel functions -/

/-- **DLMF 11.10.15**: `𝐉_ν(z) = J_ν(z) + sin(νπ) 𝐀_ν(z)`, for every order `ν` and argument
`z`. -/
theorem angerJ_eq_besselJ_add (ν z : ℂ) :
    angerJ ν z = besselJ ν z + sin (ν * π) * angerWeberA ν z := by
  by_cases hν : ν ∈ integerComplement
  · have hs : sin (ν * π) ≠ 0 := sin_mul_pi_ne_zero hν
    rw [angerWeberA_eq_div_sin hν, mul_div_cancel₀ _ hs, add_sub_cancel]
  · obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ℂ) = ν := not_not.mp (mt mem_integerComplement_iff.mpr hν)
    rw [angerJ_intCast, sin_int_mul_pi, zero_mul, add_zero]

/-- DLMF 11.10.15 at the order `−ν`: `𝐉_{−ν}(z) = J_{−ν}(z) − sin(νπ) 𝐀_{−ν}(z)`, for every order
`ν` and argument `z`. -/
theorem angerJ_neg_eq_besselJ_neg_sub (ν z : ℂ) :
    angerJ (-ν) z = besselJ (-ν) z - sin (ν * π) * angerWeberA (-ν) z := by
  rw [angerJ_eq_besselJ_add, neg_mul, sin_neg, neg_mul, ← sub_eq_add_neg]

/-- **DLMF 11.10.16**: `𝐄_ν(z) = −Y_ν(z) − cos(νπ) 𝐀_ν(z) − 𝐀_{−ν}(z)`, for every order `ν` and
`z ≠ 0`. -/
theorem weberE_eq_neg_besselY_sub (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    weberE ν z = -besselY ν z - cos (ν * π) * angerWeberA ν z - angerWeberA (-ν) z := by
  have hA := differentiable_angerWeberA hz
  -- Both sides are continuous in the order, so it suffices to prove the identity off the
  -- integers.
  refine congrFun (eq_of_forall_ne_intCast (f := fun ν => weberE ν z)
    (g := fun ν => -besselY ν z - cos (ν * π) * angerWeberA ν z - angerWeberA (-ν) z)
    (differentiable_weberE.comp (differentiable_id.prodMk (differentiable_const z))).continuous
    (((differentiable_besselY_left hz).neg.sub ((by fun_prop : Differentiable ℂ
      fun ν : ℂ => cos (ν * π)).mul hA)).sub (hA.comp differentiable_neg)).continuous
    fun ν hν => ?_) ν
  have hν' := mem_integerComplement_of_ne_intCast hν
  have hs : sin (ν * π) ≠ 0 := sin_mul_pi_ne_zero hν'
  have hE := sin_pi_mul_mul_weberE ν z
  rw [mul_comm (π : ℂ) ν] at hE
  have hY : besselY ν z * sin (ν * π) = besselJ ν z * cos (ν * π) - besselJ (-ν) z := by
    rw [besselY_eq_div_sin hν', div_mul_cancel₀ _ hs]
  refine mul_left_cancel₀ hs ?_
  linear_combination hE + angerJ_neg_eq_besselJ_neg_sub ν z -
    cos (ν * π) * angerJ_eq_besselJ_add ν z + hY

/-- DLMF 11.10.16 at the order `−ν`: `𝐄_{−ν}(z) = −Y_{−ν}(z) − cos(νπ) 𝐀_{−ν}(z) − 𝐀_ν(z)`, for
every order `ν` and `z ≠ 0`. -/
theorem weberE_neg_eq_neg_besselY_neg_sub (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    weberE (-ν) z = -besselY (-ν) z - cos (ν * π) * angerWeberA (-ν) z - angerWeberA ν z := by
  rw [weberE_eq_neg_besselY_sub (-ν) hz, neg_mul, cos_neg, neg_neg]

/-! ### The recurrence, the derivative and the equation -/

/-- The three-term recurrence of the Anger–Weber function:
`𝐀_{ν−1}(z) + 𝐀_{ν+1}(z) = 2/(πz) − (2ν/z) 𝐀_ν(z)`, for every order `ν` and `z ≠ 0`. -/
theorem angerWeberA_sub_one_add_angerWeberA_add_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    angerWeberA (ν - 1) z + angerWeberA (ν + 1) z = 2 / (π * z) - 2 * ν / z * angerWeberA ν z := by
  have hA := differentiable_angerWeberA hz
  -- Both sides are continuous in the order, so it suffices to prove the identity off the
  -- integers, where it follows from the recurrences of `𝐉_ν` and `J_ν`.
  refine congrFun (eq_of_forall_ne_intCast
    (f := fun ν => angerWeberA (ν - 1) z + angerWeberA (ν + 1) z)
    (g := fun ν => 2 / (π * z) - 2 * ν / z * angerWeberA ν z)
    ((hA.comp (differentiable_id.sub_const 1)).add
      (hA.comp (differentiable_id.add_const 1))).continuous
    ((differentiable_const _).sub (((differentiable_id.const_mul 2).div_const z).mul hA)).continuous
    fun ν hν => ?_) ν
  have hν' := mem_integerComplement_of_ne_intCast hν
  have hs : sin (ν * π) ≠ 0 := sin_mul_pi_ne_zero hν'
  have hsub : (ν - 1) * π = ν * π - π := by ring
  have hadd : (ν + 1) * π = ν * π + π := by ring
  have h₁ := angerJ_eq_besselJ_add (ν - 1) z
  have h₂ := angerJ_eq_besselJ_add (ν + 1) z
  rw [hsub, sin_sub_pi] at h₁
  rw [hadd, sin_add_pi] at h₂
  have hJ := two_mul_self_mul_angerJ ν z
  rw [mul_comm (π : ℂ) ν] at hJ
  have hB : z * (besselJ (ν - 1) z + besselJ (ν + 1) z) = 2 * ν * besselJ ν z := by
    rw [besselJ_sub_one_add_besselJ_add_one ν hz]
    field_simp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have e : sin (ν * π) * z * (2 / (π * z) - 2 * ν / z * angerWeberA ν z) =
      2 / π * sin (ν * π) - 2 * ν * (sin (ν * π) * angerWeberA ν z) := by
    field_simp
  refine mul_left_cancel₀ (mul_ne_zero hs hz) ?_
  rw [e]
  linear_combination z * h₁ + z * h₂ - 2 * ν * angerJ_eq_besselJ_add ν z + hJ + hB

/-- The derivative in `z` of `𝐉_ν(z) − J_ν(z)` on the slit plane, through the orders `ν ± 1`. -/
private theorem hasDerivAt_angerJ_sub_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => angerJ ν w - besselJ ν w)
      (((angerJ (ν - 1) z - besselJ (ν - 1) z) - (angerJ (ν + 1) z - besselJ (ν + 1) z)) / 2)
      z := by
  refine ((hasDerivAt_angerJ ν z).sub (hasDerivAt_besselJ' ν hz)).congr_deriv ?_
  linear_combination (-1 / 2 : ℂ) * besselJ_sub_one_add_besselJ_add_one ν (slitPlane_ne_zero hz)

/-- The derivative in `z` of `∂_ν(𝐉_ν(z) − J_ν(z))` on the slit plane, by exchanging the
derivatives in `z` and in `ν`. -/
private theorem hasDerivAt_deriv_angerJ_sub_besselJ_left (μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => deriv (fun ν => angerJ ν w - besselJ ν w) μ)
      ((deriv (fun ν => angerJ ν z - besselJ ν z) (μ - 1) -
        deriv (fun ν => angerJ ν z - besselJ ν z) (μ + 1)) / 2) z := by
  set F : ℂ × ℂ → ℂ := fun q => angerJ q.1 q.2 - besselJ q.1 q.2
  have hF : AnalyticAt ℂ F (μ, z) :=
    (analyticOnNhd_angerJ (μ, z) trivial).sub (analyticAt_uncurry_besselJ (p := (μ, z)) hz)
  have hc := deriv_deriv_comm (g := F) (t := μ) (x := z) hF.contDiffAt
  refine ((TauCeti.contDiffAt_deriv_slice_left (n := 1) hF.contDiffAt).differentiableAt
    one_ne_zero).hasDerivAt.congr_deriv ?_
  dsimp only [F] at hc ⊢
  rw [← hc, funext fun ν => (hasDerivAt_angerJ_sub_besselJ ν hz).deriv]
  have hG := differentiable_angerJ_sub_besselJ (slitPlane_ne_zero hz)
  exact ((((hG (μ - 1)).hasDerivAt.comp_sub_const μ 1).sub
    ((hG (μ + 1)).hasDerivAt.comp_add_const μ 1)).div_const 2).deriv

/-- The derivative of the Anger–Weber function on the slit plane, for every order:
`𝐀_ν′(z) = (𝐀_{ν+1}(z) − 𝐀_{ν−1}(z)) / 2`. -/
theorem hasDerivAt_angerWeberA (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (angerWeberA ν) ((angerWeberA (ν + 1) z - angerWeberA (ν - 1) z) / 2) z := by
  by_cases hν : ν ∈ integerComplement
  · have hs : sin (ν * π) ≠ 0 := sin_mul_pi_ne_zero hν
    have hsub : ν - 1 ∈ integerComplement := by
      simpa only [Int.cast_neg, Int.cast_one, sub_eq_add_neg] using
        (add_intCast_mem_integerComplement (x := ν) (-1)).mpr hν
    have hadd : ν + 1 ∈ integerComplement := by
      simpa only [Int.cast_one] using (add_intCast_mem_integerComplement (x := ν) 1).mpr hν
    refine ((hasDerivAt_angerJ_sub_besselJ ν hz).div_const (sin (ν * π))).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall (angerWeberA_eq_div_sin hν))
    rw [angerWeberA_eq_div_sin hsub, angerWeberA_eq_div_sin hadd, sub_mul, add_mul, one_mul,
      sin_sub_pi, sin_add_pi]
    field_simp
    ring
  · obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ℂ) = ν := not_not.mp (mt mem_integerComplement_iff.mpr hν)
    refine ((hasDerivAt_deriv_angerJ_sub_besselJ_left n hz).const_mul ((-1 : ℂ) ^ n)
      |>.div_const (π : ℂ)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall (angerWeberA_intCast n))
    have hadd : (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) := by push_cast; ring
    have hsub : (n : ℂ) - 1 = ((n - 1 : ℤ) : ℂ) := by push_cast; ring
    rw [hadd, hsub, angerWeberA_intCast, angerWeberA_intCast, zpow_add_one₀ (by norm_num),
      zpow_sub_one₀ (by norm_num), ← hadd, ← hsub]
    ring

/-- `2 𝐀_ν′(z) = 𝐀_{ν+1}(z) − 𝐀_{ν−1}(z)` on the slit plane, as a value of `deriv`. -/
theorem two_mul_deriv_angerWeberA (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    2 * deriv (angerWeberA ν) z = angerWeberA (ν + 1) z - angerWeberA (ν - 1) z := by
  rw [(hasDerivAt_angerWeberA ν hz).deriv]
  ring

/-- The Anger–Weber function is holomorphic on the slit plane, for every order. -/
theorem analyticOnNhd_angerWeberA (ν : ℂ) : AnalyticOnNhd ℂ (angerWeberA ν) slitPlane :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (hasDerivAt_angerWeberA ν hz).differentiableAt.differentiableWithinAt)
    isOpen_slitPlane

/-- The inhomogeneous Bessel equation of the Anger–Weber function, multiplied by `z²`: on the slit
plane, `z² 𝐀_ν′′(z) + z 𝐀_ν′(z) + (z² − ν²) 𝐀_ν(z) = (z − ν)/π`, for every order `ν`. -/
theorem angerWeberA_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (angerWeberA ν) z + z * deriv (angerWeberA ν) z +
      (z ^ 2 - ν ^ 2) * angerWeberA ν z = (z - ν) / π := by
  have hz0 := slitPlane_ne_zero hz
  have hd : deriv (angerWeberA ν) =ᶠ[𝓝 z]
      fun w => (angerWeberA (ν + 1) w - angerWeberA (ν - 1) w) / 2 := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (hasDerivAt_angerWeberA ν hw).deriv
  have h2 : deriv^[2] (angerWeberA ν) z = ((angerWeberA (ν + 1 + 1) z -
      angerWeberA (ν + 1 - 1) z) / 2 - (angerWeberA (ν - 1 + 1) z -
        angerWeberA (ν - 1 - 1) z) / 2) / 2 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hd.deriv_eq]
    exact (((hasDerivAt_angerWeberA (ν + 1) hz).sub
      (hasDerivAt_angerWeberA (ν - 1) hz)).div_const 2).deriv
  -- The recurrence multiplied by `z`, at the orders `ν − 1`, `ν` and `ν + 1`.
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have r (μ : ℂ) : z * angerWeberA (μ - 1) z + z * angerWeberA (μ + 1) z =
      2 / π - 2 * μ * angerWeberA μ z := by
    rw [← mul_add, angerWeberA_sub_one_add_angerWeberA_add_one μ hz0]
    field_simp
  have r₀ := r ν
  have r₁ := r (ν - 1)
  have r₂ := r (ν + 1)
  rw [h2, (hasDerivAt_angerWeberA ν hz).deriv]
  simp only [sub_add_cancel, add_sub_cancel_right] at r₁ r₂ ⊢
  linear_combination (z / 4) * r₁ + (z / 4) * r₂ - (ν / 2) * r₀

end Complex
