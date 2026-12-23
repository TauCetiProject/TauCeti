/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
public import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Calculus.DSlope.Analytic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Series
import TauCeti.Analysis.SpecialFunctions.Trigonometric.DivSinPi
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# The Anger–Weber function `𝐀_ν`

Off the integers, the Anger–Weber function is

`𝐀_ν(z) = (𝐉_ν(z) − J_ν(z)) / sin νπ`          (DLMF 11.10.15),

the difference between the Anger function `𝐉_ν` (`Complex.angerJ`) and the Bessel function `J_ν`
divided by `sin νπ`. At an integer order `n` the quotient is `0/0`, because `𝐉_n = J_n`
(`Complex.angerJ_intCast`), and `𝐀_n(z)` is the limit
`(π cos nπ)⁻¹ ∂_ν(𝐉_ν(z) − J_ν(z))|_{ν=n}`. With it, `𝐉_ν = J_ν + sin(νπ) 𝐀_ν` holds at every
order, and `𝐄_ν = −Y_ν − cos(νπ) 𝐀_ν − 𝐀_{−ν}` (DLMF 11.10.16) expresses the Weber function
through the Bessel function of the second kind. These are the forms in which the Anger and Weber
functions enter the Laplace integral `𝐀_ν(z) = π⁻¹ ∫₀^∞ e^{−νt − z sinh t} dt` (DLMF 11.10.4) and
their expansions for large argument and large order.

The two cases glue to a function that is entire in the order for every `z ≠ 0`, by the
removable-singularity argument for quotients by `sin νπ` (`Complex.differentiable_of_eq_div_sin`),
and jointly analytic in the order and the argument on `ℂ × slitPlane`: near an integer `n`, it is
the quotient of the divided differences at `n` in the order of `𝐉_ν(z) − J_ν(z)` and of `sin νπ`,
which are jointly analytic (`AnalyticAt.dslope_fst`). Off the integers, `𝐀_ν` solves the
inhomogeneous Bessel equation `w′′ + w′/z + (1 − ν²/z²) w = (z − ν)/(πz²)`, as the equation of
`𝐉_ν` (`Complex.angerJ_ode`) divided by `sin νπ`, since `J_ν` solves Bessel's equation; the joint
analyticity carries the equation to the integer orders by continuity in `ν`.

## Main definitions

* `Complex.angerWeberA`: the Anger–Weber function `𝐀_ν(z)`.

## Main results

* `Complex.angerWeberA_eq_div_sin`, `Complex.angerWeberA_intCast`: the values off the integers
  (DLMF 11.10.15) and at the integers.
* `Complex.differentiable_angerWeberA`, `Complex.tendsto_angerWeberA_intCast`: for `z ≠ 0`,
  `ν ↦ 𝐀_ν(z)` is entire, and its value at an integer is the limit of the quotient.
* `Complex.analyticAt_uncurry_angerWeberA`, `Complex.analyticOnNhd_angerWeberA`: `𝐀_ν(z)` is
  jointly analytic in `(ν, z)` on `ℂ × slitPlane`, and holomorphic on the slit plane.
* `Complex.angerJ_eq_besselJ_add`: `𝐉_ν(z) = J_ν(z) + sin(νπ) 𝐀_ν(z)` for every order and
  argument (DLMF 11.10.15).
* `Complex.angerWeberA_zero_right`: `𝐀_ν(0) = 1/(πν)` for every order.
* `Complex.weberE_eq_neg_besselY_sub`: `𝐄_ν(z) = −Y_ν(z) − cos(νπ) 𝐀_ν(z) − 𝐀_{−ν}(z)` for every
  order and argument (DLMF 11.10.16).
* `Complex.angerWeberA_ode`: the equation `𝐀_ν′′ + 𝐀_ν′/z + (1 − ν²/z²) 𝐀_ν = (z − ν)/(πz²)` on the
  slit plane, for every order.

## References

* *NIST Digital Library of Mathematical Functions*, §11.10, <https://dlmf.nist.gov/11.10>.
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
/-- The Anger–Weber function `𝐀_ν(z) = (𝐉_ν(z) − J_ν(z)) / sin νπ` off the integers
(DLMF 11.10.15), and its limit `(π cos nπ)⁻¹ ∂_ν(𝐉_ν(z) − J_ν(z))|_{ν=n}` at an integer
order `n`. -/
def angerWeberA (ν z : ℂ) : ℂ :=
  if ∃ n : ℤ, (n : ℂ) = ν then
    deriv (fun μ => angerJ μ z - besselJ μ z) ν / (π * cos (ν * π))
  else (angerJ ν z - besselJ ν z) / sin (ν * π)

/-- Off the integers, `𝐀_ν(z) = (𝐉_ν(z) − J_ν(z)) / sin νπ` (DLMF 11.10.15). -/
theorem angerWeberA_eq_div_sin {ν : ℂ} (hν : ν ∈ integerComplement) (z : ℂ) :
    angerWeberA ν z = (angerJ ν z - besselJ ν z) / sin (ν * π) := by
  rw [angerWeberA, ite_eq_right]
  exact mem_integerComplement_iff.mp hν

/-- At an integer order, `𝐀_n(z) = (π cos nπ)⁻¹ ∂_ν(𝐉_ν(z) − J_ν(z))|_{ν=n}`, with `cos nπ`
written `(−1)ⁿ`. -/
theorem angerWeberA_intCast (n : ℤ) (z : ℂ) :
    angerWeberA n z = deriv (fun μ => angerJ μ z - besselJ μ z) n / (π * (-1) ^ n) := by
  rw [angerWeberA, ite_eq_left ⟨n, rfl⟩, cos_int_mul_pi]

/-- For `z ≠ 0`, the Anger–Weber function `𝐀_ν(z)` is an entire function of the order `ν`: the
quotient DLMF 11.10.15 has removable singularities at the integers. -/
theorem differentiable_angerWeberA {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => angerWeberA ν z := by
  have hf : Differentiable ℂ fun μ => angerJ μ z - besselJ μ z :=
    (differentiable_angerJ.comp (differentiable_id.prodMk (differentiable_const z))).sub
      (differentiable_besselJ_left hz)
  refine differentiable_of_eq_div_sin hf (fun n => by simp)
    (fun ν hν => angerWeberA_eq_div_sin (mem_integerComplement_of_forall_ne_intCast hν) z)
    (fun n => ?_)
  rw [angerWeberA_intCast]
  simp only [div_eq_mul_inv, mul_inv, ← inv_zpow, inv_neg_one]
  ring

/-- For `z ≠ 0`, the quotient DLMF 11.10.15 tends to `𝐀_n(z)` as the order tends to an integer
`n`. -/
theorem tendsto_angerWeberA_intCast {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    Tendsto (fun ν => (angerJ ν z - besselJ ν z) / sin (ν * π)) (𝓝[≠] (n : ℂ))
      (𝓝 (angerWeberA n z)) := by
  refine ((differentiable_angerWeberA hz n).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (n : ℂ) one_pos),
    self_mem_nhdsWithin] with ν hν hne
  exact angerWeberA_eq_div_sin (mem_integerComplement_of_forall_ne_intCast
    (TauCeti.ne_intCast_of_mem_ball hν hne)) z

/-- The Anger–Weber function `𝐀_ν(z)` is jointly analytic in the order `ν` and the argument `z`,
for `z` in the slit plane. -/
theorem analyticAt_uncurry_angerWeberA {p : ℂ × ℂ} (hp : p.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => angerWeberA q.1 q.2) p := by
  have hF : ∀ q : ℂ × ℂ, q.2 ∈ slitPlane →
      AnalyticAt ℂ (fun q : ℂ × ℂ => angerJ q.1 q.2 - besselJ q.1 q.2) q := fun q hq =>
    (analyticOnNhd_angerJ q trivial).sub (analyticAt_uncurry_besselJ hq)
  have hS : ∀ q : ℂ × ℂ, AnalyticAt ℂ (fun q : ℂ × ℂ => sin (q.1 * π)) q := fun q =>
    (analyticOnNhd_sin (s := univ) _ trivial).comp (analyticAt_fst.mul analyticAt_const)
  by_cases hν : p.1 ∈ integerComplement
  · -- Off the integers, `𝐀_ν(z)` is the quotient DLMF 11.10.15 near `p`.
    have hs₀ : sin (p.1 * π) ≠ 0 := by
      rw [mul_comm]
      exact sin_pi_mul_ne_zero hν
    refine ((hF p hp).div (hS p) hs₀).congr ?_
    filter_upwards [(hS p).continuousAt.eventually_ne hs₀] with q hq
    exact (angerWeberA_eq_div_sin (mem_integerComplement_of_forall_ne_intCast
      fun m hm => hq (by rw [hm, sin_int_mul_pi])) q.2).symm
  -- Near an integer `n`, `𝐀_ν(z)` is the quotient of the divided differences at `n` in the
  -- order of `𝐉_ν(z) − J_ν(z)` and of `sin νπ`; the second is `π cos nπ ≠ 0` at `ν = n`.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℂ) = p.1 := not_not.mp (mt mem_integerComplement_iff.mpr hν)
  have hD : AnalyticAt ℂ (fun q : ℂ × ℂ =>
      dslope (fun w => angerJ w q.2 - besselJ w q.2) n q.1) p :=
    (hF p hp).dslope_fst (by rw [hn]; exact hF p hp)
  have hS' : AnalyticAt ℂ (fun q : ℂ × ℂ => dslope (fun w => sin (w * π)) n q.1) p :=
    (hS p).dslope_fst (hS _)
  have hsin : HasDerivAt (fun w : ℂ => sin (w * π)) (π * (-1) ^ n) n :=
    ((hasDerivAt_mul_const (π : ℂ)).csin).congr_deriv (by rw [cos_int_mul_pi, mul_comm])
  have hπ : (π : ℂ) * (-1) ^ n ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (zpow_ne_zero _ (by norm_num))
  have hS₀ : dslope (fun w => sin (w * π)) n p.1 ≠ 0 := by
    rwa [← hn, dslope_same, hsin.deriv]
  refine (hD.div hS' hS₀).congr ?_
  have hball : Metric.ball (n : ℂ) 1 ∈ 𝓝 p.1 := hn ▸ Metric.ball_mem_nhds _ one_pos
  filter_upwards [(continuous_fst.tendsto p).eventually hball] with q hq
  rw [Pi.div_apply]
  rcases eq_or_ne q.1 n with hqn | hqn
  · rw [hqn, dslope_same, dslope_same, hsin.deriv, angerWeberA_intCast]
  · have hq' : q.1 ∈ integerComplement :=
      mem_integerComplement_of_forall_ne_intCast (TauCeti.ne_intCast_of_mem_ball hq hqn)
    have hsub : q.1 - n ≠ 0 := sub_ne_zero.mpr hqn
    rw [dslope_of_ne _ hqn, dslope_of_ne _ hqn, slope_def_field, slope_def_field,
      angerWeberA_eq_div_sin hq', angerJ_intCast, sub_self, sin_int_mul_pi, sub_zero, sub_zero,
      div_div_div_cancel_right₀ hsub]

/-- The Anger–Weber function `𝐀_ν` is holomorphic on the slit plane, for every order `ν`. -/
theorem analyticOnNhd_angerWeberA (ν : ℂ) : AnalyticOnNhd ℂ (angerWeberA ν) slitPlane :=
  fun z hz => (analyticAt_uncurry_angerWeberA (p := (ν, z)) hz).curry_right

/-- The value at `z = 0`: `𝐀_ν(0) = 1/(πν)` for every order `ν`, by `𝐉_ν(0) = sin(πν)/(πν)`
(DLMF 11.10.25) and `J_ν(0) = 0` for `ν ≠ 0`. At `ν = 0`, where `ν ↦ 𝐀_ν(0)` has a pole, both
sides are `0`: `ν ↦ 𝐉_ν(0) − J_ν(0)` is not continuous at `0`, so its `deriv` there is `0`. -/
@[simp]
theorem angerWeberA_zero_right (ν : ℂ) : angerWeberA ν 0 = (π * ν)⁻¹ := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf (μ : ℂ) (hμ : μ ≠ 0) : angerJ μ 0 - besselJ μ 0 = sin (π * μ) / (π * μ) := by
    simp [angerJ_zero hμ, besselJ_zero, hμ]
  by_cases hν : ν ∈ integerComplement
  · have hs : sin (π * ν) ≠ 0 := sin_pi_mul_ne_zero hν
    rw [angerWeberA_eq_div_sin hν, hf ν (integerComplement.ne_zero hν), mul_comm ν]
    field_simp
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ℂ) = ν := not_not.mp (mt mem_integerComplement_iff.mpr hν)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [angerWeberA_intCast, Int.cast_zero, mul_zero, inv_zero,
      deriv_zero_of_not_differentiableAt, zero_div]
    -- The difference tends to `𝐉_0(0) = 1` off `0`, but vanishes at `0`.
    intro h
    have h₁ : Tendsto (fun μ => angerJ μ 0 - besselJ μ 0) (𝓝[≠] 0) (𝓝 1) := by
      have hc : Tendsto (fun μ => angerJ μ 0) (𝓝[≠] 0) (𝓝 (angerJ 0 0)) :=
        ((differentiable_angerJ.comp (differentiable_id.prodMk (differentiable_const 0))
          ).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
      rw [angerJ_zero_zero] at hc
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      simp [besselJ_zero, show μ ≠ 0 from hμ]
    have h₂ := h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h₃ := tendsto_nhds_unique h₁ h₂
    simp [besselJ_zero] at h₃
  · -- Near `n ≠ 0`, the difference is `sin(πμ)/(πμ)`, with derivative `(−1)ⁿ/n` at `n`.
    have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hd : HasDerivAt (fun μ => angerJ μ 0 - besselJ μ 0) ((-1) ^ n / n) n := by
      have h := ((hasDerivAt_id' (n : ℂ)).const_mul (π : ℂ)).csin.div
        ((hasDerivAt_id' (n : ℂ)).const_mul (π : ℂ)) (mul_ne_zero hπ hn')
      refine (h.congr_deriv ?_).congr_of_eventuallyEq
        ((eventually_ne_nhds hn').mono fun μ hμ => hf μ hμ)
      rw [mul_comm (π : ℂ) n, sin_int_mul_pi, cos_int_mul_pi]
      field_simp
      ring
    rw [angerWeberA_intCast, hd.deriv]
    have h1 : ((-1 : ℂ) ^ n) ≠ 0 := zpow_ne_zero _ (by norm_num)
    field_simp

/-- The Anger function through the Anger–Weber function (DLMF 11.10.15):
`𝐉_ν(z) = J_ν(z) + sin(νπ) 𝐀_ν(z)`, for every order `ν` and argument `z`. -/
theorem angerJ_eq_besselJ_add (ν z : ℂ) :
    angerJ ν z = besselJ ν z + sin (ν * π) * angerWeberA ν z := by
  by_cases hν : ν ∈ integerComplement
  · have hs : sin (ν * π) ≠ 0 := by
      rw [mul_comm]
      exact sin_pi_mul_ne_zero hν
    rw [angerWeberA_eq_div_sin hν, mul_div_cancel₀ _ hs, add_sub_cancel]
  · obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ℂ) = ν := not_not.mp (mt mem_integerComplement_iff.mpr hν)
    rw [sin_int_mul_pi, zero_mul, add_zero, angerJ_intCast]

/-- The Weber function through the Bessel function of the second kind and the Anger–Weber
function (DLMF 11.10.16): `𝐄_ν(z) = −Y_ν(z) − cos(νπ) 𝐀_ν(z) − 𝐀_{−ν}(z)`, for every order `ν`
and argument `z`. -/
theorem weberE_eq_neg_besselY_sub (ν z : ℂ) :
    weberE ν z = -besselY ν z - cos (ν * π) * angerWeberA ν z - angerWeberA (-ν) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · -- At `z = 0`, both sides are `(1 − cos νπ)/(πν)` (DLMF 11.10.25).
    rcases eq_or_ne ν 0 with rfl | hν
    · simp [weberE_zero_zero, angerWeberA_zero_right]
    rw [weberE_zero hν, besselY_zero_right, angerWeberA_zero_right, angerWeberA_zero_right,
      mul_comm ν]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  have hA := (differentiable_angerWeberA hz).continuous
  refine congrFun (eq_of_forall_ne_intCast (f := fun ν => weberE ν z)
    (g := fun ν => -besselY ν z - cos (ν * π) * angerWeberA ν z - angerWeberA (-ν) z)
    (differentiable_weberE.comp (differentiable_id.prodMk (differentiable_const z))).continuous
    (((differentiable_besselY_left hz).continuous.neg.sub ((by fun_prop : Continuous
      fun ν : ℂ => cos (ν * π)).mul hA)).sub (hA.comp continuous_neg)) fun μ hμ => ?_) ν
  have hμ' := mem_integerComplement_of_forall_ne_intCast hμ
  have hμneg : -μ ∈ integerComplement :=
    mem_integerComplement_of_forall_ne_intCast fun n hn => hμ (-n) (by rw [Int.cast_neg, ← hn,
      neg_neg])
  have hs : sin (μ * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hμ'
  have hE := sin_pi_mul_mul_weberE μ z
  rw [mul_comm (π : ℂ) μ] at hE
  rw [besselY_eq_div_sin hμ', angerWeberA_eq_div_sin hμ', angerWeberA_eq_div_sin hμneg, neg_mul,
    sin_neg]
  field_simp
  linear_combination hE

/-- The equation of the Anger–Weber function off the integers: there `𝐉_ν = J_ν + sin(νπ) 𝐀_ν`
with `sin νπ ≠ 0`, and `J_ν` solves Bessel's equation. -/
private theorem angerWeberA_ode_of_mem_integerComplement {ν : ℂ} (hν : ν ∈ integerComplement)
    {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (angerWeberA ν) z + deriv (angerWeberA ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * angerWeberA ν z = (z - ν) / (π * z ^ 2) := by
  have hs : sin (ν * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hν
  have hfun : angerJ ν = fun w => besselJ ν w + sin (ν * π) * angerWeberA ν w :=
    funext (angerJ_eq_besselJ_add ν)
  have h := bessel_ode_lhs_add_const_mul (σ := 1) (ν := ν) (c := sin (ν * π))
    (analyticAt_besselJ ν hz) (analyticOnNhd_angerWeberA ν z hz)
  rw [← hfun, ← angerJ_eq_besselJ_add] at h
  have hz₀ := slitPlane_ne_zero hz
  have hJ := bessel_ode_div_sq hz₀ (besselJ_ode ν hz)
  have hA : deriv^[2] (angerJ ν) z + deriv (angerJ ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * angerJ ν z = (z - ν) * sin (ν * π) / (π * z ^ 2) := by
    have h₀ := angerJ_ode ν z
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [mul_comm (π : ℂ) ν, eq_div_iff hπ] at h₀
    field_simp
    linear_combination h₀
  apply mul_left_cancel₀ hs
  linear_combination -h - hJ + hA

/-- The equation of the Anger–Weber function: on the slit plane, for every order `ν`,
`𝐀_ν′′(z) + 𝐀_ν′(z)/z + (1 − ν²/z²) 𝐀_ν(z) = (z − ν)/(πz²)`. At the integers it follows from the
non-integer orders by continuity in `ν`. -/
theorem angerWeberA_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (angerWeberA ν) z + deriv (angerWeberA ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * angerWeberA ν z = (z - ν) / (π * z ^ 2) := by
  -- The partial derivatives in `z` of the jointly analytic `(ν, z) ↦ 𝐀_ν(z)` are jointly analytic.
  set Φ := fun q : ℂ × ℂ => angerWeberA q.1 q.2
  set Φ₁ := fun q : ℂ × ℂ => fderiv ℂ Φ q (0, 1)
  set Φ₂ := fun q : ℂ × ℂ => fderiv ℂ Φ₁ q (0, 1)
  have hΦ : ∀ μ, AnalyticAt ℂ Φ (μ, z) := fun μ => analyticAt_uncurry_angerWeberA hz
  have hΦ₁ : ∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ Φ₁ q := fun q hq =>
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp
      (analyticAt_uncurry_angerWeberA hq).fderiv
  have hΦ₂ : ∀ μ, AnalyticAt ℂ Φ₂ (μ, z) := fun μ =>
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp (hΦ₁ (μ, z) hz).fderiv
  have hd : ∀ μ, deriv (angerWeberA μ) =ᶠ[𝓝 z] fun w => Φ₁ (μ, w) := fun μ => by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (TauCeti.hasDerivAt_slice_right
      (analyticAt_uncurry_angerWeberA (p := (μ, w)) hw).differentiableAt).deriv
  have hE : ∀ μ, deriv^[2] (angerWeberA μ) z + deriv (angerWeberA μ) z / z +
      (1 - μ ^ 2 / z ^ 2) * angerWeberA μ z =
        Φ₂ (μ, z) + Φ₁ (μ, z) / z + (1 - μ ^ 2 / z ^ 2) * Φ (μ, z) := fun μ => by
    rw [Function.iterate_succ_apply', Function.iterate_one, (hd μ).deriv_eq,
      (hd μ).self_of_nhds, (TauCeti.hasDerivAt_slice_right (hΦ₁ (μ, z) hz).differentiableAt).deriv]
  have hcont (g : ℂ × ℂ → ℂ) (hg : ∀ μ, AnalyticAt ℂ g (μ, z)) : Continuous fun μ => g (μ, z) :=
    continuous_iff_continuousAt.mpr fun μ => (hg μ).curry_left.continuousAt
  rw [hE ν]
  -- Both sides are continuous in the order, and they agree off the integers.
  refine congrFun (eq_of_forall_ne_intCast
    (f := fun μ => Φ₂ (μ, z) + Φ₁ (μ, z) / z + (1 - μ ^ 2 / z ^ 2) * Φ (μ, z))
    (g := fun μ => (z - μ) / (π * z ^ 2))
    (((hcont Φ₂ hΦ₂).add ((hcont Φ₁ fun μ => hΦ₁ (μ, z) hz).div_const z)).add
      ((continuous_const.sub ((continuous_id.pow 2).div_const _)).mul (hcont Φ hΦ)))
    (by fun_prop) fun μ hμ => ?_) ν
  rw [← hE μ]
  exact angerWeberA_ode_of_mem_integerComplement (mem_integerComplement_of_forall_ne_intCast hμ) hz

end Complex
