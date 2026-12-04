/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Bessel's equation and the Wronskians for `Y_ν`, and the Hankel functions

For every complex order `ν`, on the slit plane:

* the recurrences DLMF 10.6.1 hold for `Y_ν`: `Y_{ν−1} + Y_{ν+1} = (2ν/z) Y_ν` and
  `Y_{ν−1} − Y_{ν+1} = 2 Y′_ν`, so that `Y′_ν = (ν/z) Y_ν − Y_{ν+1}`;
* `Y_ν` solves Bessel's equation `z² w″ + z w′ + (z² − ν²) w = 0` (DLMF 10.2.1);
* the Wronskians are `𝒲{J_ν, J_{−ν}} = −2 sin(νπ)/(πz)` (DLMF 10.5.1) and
  `𝒲{J_ν, Y_ν} = 2/(πz)` (DLMF 10.5.2), with `J_{ν+1} Y_ν − J_ν Y_{ν+1} = 2/(πz)`;
* the Hankel functions `H⁽¹⁾_ν = J_ν + i Y_ν` and `H⁽²⁾_ν = J_ν − i Y_ν` (DLMF 10.4.3) solve
  Bessel's equation, satisfy 10.6.1, and `𝒲{J_ν, H⁽¹⁾_ν} = 2i/(πz)`,
  `𝒲{J_ν, H⁽²⁾_ν} = −2i/(πz)`, `𝒲{H⁽¹⁾_ν, H⁽²⁾_ν} = −4i/(πz)` (DLMF 10.5.3–10.5.5).

Off the integers, `Y_ν` is a combination of `J_ν` and `J_{−ν}`, and everything follows from the
corresponding facts for `J`. The Wronskian 10.5.1 comes from the identity
`𝐅(ν + 1; x) 𝐅(−ν; x) − x 𝐅(ν + 2; x) 𝐅(1 − ν; x) = Γ(ν + 1)⁻¹ Γ(−ν)⁻¹ = −sin(πν)/π` for the
regularized `₀F₁`, whose left side has derivative zero by the contiguous relation. At an integer
order, the recurrence and the cross product `J_{ν+1} Y_ν − J_ν Y_{ν+1}` follow by continuity in
`ν`, and the derivative of `Y_n = π⁻¹ (∂_ν J_ν|_{ν=n} + (−1)ⁿ ∂_ν J_ν|_{ν=−n})` is computed by
exchanging the derivatives in `z` and in `ν` of the jointly analytic `(ν, z) ↦ J_ν(z)`.

## Main definitions

* `Complex.hankelH1`, `Complex.hankelH2`: the Hankel functions.

## Main results

* `Complex.besselJ_sub_one_add_besselJ_add_one`, `Complex.besselY_sub_one_add_besselY_add_one`,
  `Complex.besselY_sub_one_sub_besselY_add_one`: DLMF 10.6.1 for `J` and `Y`.
* `Complex.hasDerivAt_besselY`, `Complex.deriv_besselY`: `Y′_ν = (ν/z) Y_ν − Y_{ν+1}`.
* `Complex.besselY_ode`: Bessel's equation for `Y_ν`, for every order.
* `Complex.besselJ_mul_deriv_besselJ_neg_sub`, `Complex.besselJ_mul_deriv_besselY_sub`:
  DLMF 10.5.1 and 10.5.2.
* `Complex.hankelH1_ode`, `Complex.hankelH2_ode`, `Complex.besselJ_mul_deriv_hankelH1_sub`,
  `Complex.besselJ_mul_deriv_hankelH2_sub`, `Complex.hankelH1_mul_deriv_hankelH2_sub`.

## References

* *NIST Digital Library of Mathematical Functions*, §§10.2, 10.4–10.6,
  <https://dlmf.nist.gov/10.2>, <https://dlmf.nist.gov/10.5>, <https://dlmf.nist.gov/10.6>.
* N. M. Temme, *Special Functions*, Wiley, 1996, (9.5)–(9.9), pp. 222–226, and (9.16)–(9.18),
  p. 229.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (5.9.1)–(5.9.4),
  p. 113.

The statements and the order-continuity argument are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Bessel/Basic/WeberAndHankel.lean`
(`besselY_add_sub`, `hasDerivAt_besselY`, `besselY_ode_all`, `besselWronskianSeries_eq`,
`wronskian_besselJ_neg`, `besselJ_succ_mul_besselY_sub`, `wronskian_besselJ_besselY`,
`hasDerivAt_hankelH1`, `hasDerivAt_hankelH2`, `wronskian_hankelH1_hankelH2`); the integer-order
derivative is proved here by exchanging partial derivatives instead of a uniform limit.
-/

public section

open Filter Set
open scoped Real Topology ContDiff

namespace Complex

/-! ### Auxiliary facts -/

/-- `sin νπ ≠ 0` off the integers. -/
private theorem sin_mul_pi_ne_zero {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) : sin (ν * π) ≠ 0 := fun h => by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp h
  exact hν n (mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hn)

/-- If `ν` is not an integer, neither is `ν + 1`. -/
private theorem add_one_ne_intCast {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (n : ℤ) : ν + 1 ≠ n :=
  fun h => hν (n - 1) (by push_cast; linear_combination h)

/-- If `ν` is not an integer, neither is `ν − 1`. -/
private theorem sub_one_ne_intCast {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (n : ℤ) : ν - 1 ≠ n :=
  fun h => hν (n + 1) (by push_cast; linear_combination h)

/-- Two continuous functions of the order that agree off the integers agree everywhere. -/
private theorem eq_of_continuous_of_forall_ne_intCast {f g : ℂ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ ν : ℂ, (∀ n : ℤ, ν ≠ n) → f ν = g ν) (ν : ℂ) : f ν = g ν := by
  by_cases hν : ∀ n : ℤ, ν ≠ n
  · exact h ν hν
  push Not at hν
  obtain ⟨n, rfl⟩ := hν
  have hfg : f =ᶠ[𝓝[≠] (n : ℂ)] g := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (n : ℂ) one_pos),
      self_mem_nhdsWithin] with μ hμ hne
    exact h μ (TauCeti.ne_intCast_of_mem_ball hμ hne)
  exact tendsto_nhds_unique ((hf.tendsto _).mono_left nhdsWithin_le_nhds)
    (((hg.tendsto _).mono_left nhdsWithin_le_nhds).congr' hfg.symm)

/-- For `G` analytic at `(a, b)`, the derivative in `w` at `b` of `w ↦ ∂_μ G(μ, w)|_{μ=a}`
is `∂_μ (∂_w G(μ, w)|_{w=b})|_{μ=a}`: the mixed partial derivatives agree. -/
private theorem hasDerivAt_deriv_left_of_analyticAt {G : ℂ × ℂ → ℂ} {a b : ℂ}
    (hG : AnalyticAt ℂ G (a, b)) :
    HasDerivAt (fun w => deriv (fun μ => G (μ, w)) a)
      (deriv (fun μ => deriv (fun w => G (μ, w)) b) a) b := by
  have hev := hG.eventually_analyticAt
  have hG' := hG.fderiv.differentiableAt.hasFDerivAt
  have hsymm := (hG.contDiffAt : ContDiffAt ℂ ω G (a, b)).isSymmSndFDerivAt_of_omega
  have h1 : ∀ᶠ w in 𝓝 b, deriv (fun μ => G (μ, w)) a = fderiv ℂ G (a, w) (1, 0) := by
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto b).eventually hev] with w hw
    exact (hw.differentiableAt.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a w))).deriv
  have h2 : ∀ᶠ μ in 𝓝 a, deriv (fun w => G (μ, w)) b = fderiv ℂ G (μ, b) (0, 1) := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto a).eventually hev] with μ hμ
    exact (hμ.differentiableAt.hasFDerivAt.comp_hasDerivAt b
      ((hasDerivAt_const b μ).prodMk (hasDerivAt_id' b))).deriv
  have c₁ := hG'.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))
  have k₁ := c₁.clm_apply (hasDerivAt_const b ((1 : ℂ), (0 : ℂ)))
  have hd1 : HasDerivAt (fun w => fderiv ℂ G (a, w) (1, 0))
      (fderiv ℂ (fderiv ℂ G) (a, b) (0, 1) (1, 0)) b :=
    k₁.congr_deriv (by rw [map_zero, add_zero])
  have c₂ := hG'.comp_hasDerivAt a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))
  have k₂ := c₂.clm_apply (hasDerivAt_const a ((0 : ℂ), (1 : ℂ)))
  have hd2 : HasDerivAt (fun μ => fderiv ℂ G (μ, b) (0, 1))
      (fderiv ℂ (fderiv ℂ G) (a, b) (1, 0) (0, 1)) a :=
    k₂.congr_deriv (by rw [map_zero, add_zero])
  rw [(hd2.congr_of_eventuallyEq h2).deriv, hsymm]
  exact hd1.congr_of_eventuallyEq h1

/-- At `z = 0`, the order derivative `∂_ν J_ν(0)` vanishes everywhere: `ν ↦ J_ν(0)` is the
indicator of `{0}`, locally constant off `0` and not differentiable at `0`. -/
private theorem deriv_besselJ_left_zero (x : ℂ) : deriv (fun μ => besselJ μ 0) x = 0 := by
  rw [funext besselJ_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · refine deriv_zero_of_not_differentiableAt fun h => (one_ne_zero (α := ℂ)) ?_
    have h₁ := h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [↓reduceIte] at h₁
    refine tendsto_nhds_unique h₁ (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    simp [show μ ≠ 0 from hμ]
  · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ)) ?_).trans (deriv_const x 0)
    filter_upwards [isOpen_ne.mem_nhds hx] with μ hμ
    simp [hμ]

/-- `Y_ν(0) = 0` for every order `ν`, as a value of the junk conventions. -/
private theorem besselY_zero_right (ν : ℂ) : besselY ν 0 = 0 := by
  by_cases hν : ∃ n : ℤ, (n : ℂ) = ν
  · obtain ⟨n, rfl⟩ := hν
    simp [besselY_intCast, deriv_besselJ_left_zero]
  · push Not at hν
    have h₀ : ν ≠ 0 := fun h => hν 0 (by simp [h])
    simp [besselY_eq_div_sin (fun n h => hν n h.symm), besselJ_zero, h₀]

/-! ### Recurrences and the derivative of `Y_ν` -/

/-- The first identity of DLMF 10.6.1 for `J_ν`: `J_{ν−1}(z) + J_{ν+1}(z) = (2ν/z) J_ν(z)` for
`z ≠ 0`. -/
theorem besselJ_sub_one_add_besselJ_add_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJ (ν - 1) z + besselJ (ν + 1) z = 2 * ν / z * besselJ ν z := by
  have h := two_mul_self_mul_besselJ ν z
  field_simp
  linear_combination -h

/-- The first identity of DLMF 10.6.1 for `Y_ν`: `Y_{ν−1}(z) + Y_{ν+1}(z) = (2ν/z) Y_ν(z)` for
every `z` and every order `ν`. -/
theorem besselY_sub_one_add_besselY_add_one (ν z : ℂ) :
    besselY (ν - 1) z + besselY (ν + 1) z = 2 * ν / z * besselY ν z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [besselY_zero_right]
  have hY := (differentiable_besselY_left hz).continuous
  refine eq_of_continuous_of_forall_ne_intCast
    (f := fun ν => besselY (ν - 1) z + besselY (ν + 1) z) (g := fun ν => 2 * ν / z * besselY ν z)
    ((hY.comp (continuous_sub_right 1)).add (hY.comp (continuous_id.add continuous_const)))
    (((continuous_const.mul continuous_id).div_const z).mul hY) (fun ν hν => ?_) ν
  have hJ₁ := besselJ_sub_one_add_besselJ_add_one ν hz
  have hJ₂ := besselJ_sub_one_add_besselJ_add_one (-ν) hz
  simp only [besselY_eq_div_sin hν, besselY_eq_div_sin (sub_one_ne_intCast hν),
    besselY_eq_div_sin (add_one_ne_intCast hν), sub_mul, add_mul, one_mul, cos_sub_pi,
    cos_add_pi, sin_sub_pi, sin_add_pi, neg_sub', sub_neg_eq_add, neg_add']
  linear_combination (cos (ν * π) / sin (ν * π)) * hJ₁ + (1 / sin (ν * π)) * hJ₂

/-- The derivative of `Y_ν` off the integers. -/
private theorem hasDerivAt_besselY_of_ne_intCast {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (besselY ν) (ν / z * besselY ν z - besselY (ν + 1) z) z := by
  refine ((((hasDerivAt_besselJ ν hz).mul_const (cos (ν * π))).sub
    (hasDerivAt_besselJ' (-ν) hz)).div_const (sin (ν * π))).congr_deriv ?_
    |>.congr_of_eventuallyEq (Eventually.of_forall (besselY_eq_div_sin hν))
  simp only [besselY_eq_div_sin hν, besselY_eq_div_sin (add_one_ne_intCast hν), add_mul,
    one_mul, cos_add_pi, sin_add_pi, neg_add']
  ring

/-- The derivative in `w` of `∂_ν J_ν(w)` at order `μ`, by exchanging the partial derivatives:
`∂_w ∂_ν J_ν(w)|_{ν=μ} = J_μ(w)/w + (μ/w) ∂_ν J_ν(w)|_{ν=μ} − ∂_ν J_ν(w)|_{ν=μ+1}`. -/
private theorem hasDerivAt_deriv_besselJ_left (μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => deriv (fun ν => besselJ ν w) μ)
      (besselJ μ z / z + μ / z * deriv (fun ν => besselJ ν z) μ -
        deriv (fun ν => besselJ ν z) (μ + 1)) z := by
  have hJ := differentiable_besselJ_left (slitPlane_ne_zero hz)
  refine (hasDerivAt_deriv_left_of_analyticAt
    (analyticAt_uncurry_besselJ (p := (μ, z)) hz)).congr_deriv ?_
  dsimp only
  have h2 : HasDerivAt (fun ν => ν / z * besselJ ν z - besselJ (ν + 1) z)
      (1 / z * besselJ μ z + μ / z * deriv (fun ν => besselJ ν z) μ -
        deriv (fun ν => besselJ ν z) (μ + 1)) μ :=
    (((hasDerivAt_id' μ).div_const z).mul (hJ μ).hasDerivAt).sub
      ((hJ (μ + 1)).hasDerivAt.comp_add_const μ 1)
  rw [funext fun ν => deriv_besselJ ν hz, h2.deriv]
  ring

/-- The derivative in the order of the first identity of DLMF 10.6.1 for `J_ν`. -/
private theorem deriv_besselJ_left_sub_one_add_add_one (z μ : ℂ) :
    deriv (fun ν => besselJ ν z) (μ - 1) + deriv (fun ν => besselJ ν z) (μ + 1) =
      2 / z * besselJ μ z + 2 * μ / z * deriv (fun ν => besselJ ν z) μ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [deriv_besselJ_left_zero]
  have hJ := differentiable_besselJ_left hz
  have h1 : HasDerivAt (fun ν => besselJ (ν - 1) z + besselJ (ν + 1) z)
      (deriv (fun ν => besselJ ν z) (μ - 1) + deriv (fun ν => besselJ ν z) (μ + 1)) μ :=
    ((hJ (μ - 1)).hasDerivAt.comp_sub_const μ 1).add ((hJ (μ + 1)).hasDerivAt.comp_add_const μ 1)
  have h2 : HasDerivAt (fun ν => 2 * ν / z * besselJ ν z)
      (2 / z * besselJ μ z + 2 * μ / z * deriv (fun ν => besselJ ν z) μ) μ := by
    refine ((((hasDerivAt_id' μ).const_mul 2).div_const z).mul (hJ μ).hasDerivAt).congr_deriv ?_
    ring
  exact h1.unique (h2.congr_of_eventuallyEq
    (Eventually.of_forall fun ν => besselJ_sub_one_add_besselJ_add_one ν hz))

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
    exact hasDerivAt_besselY_of_ne_intCast (fun n h => hν n h.symm) hz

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
  have hz0 := slitPlane_ne_zero hz
  have hd : deriv (besselY ν) =ᶠ[𝓝 z] fun w => ν / w * besselY ν w - besselY (ν + 1) w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact deriv_besselY ν hw
  have hY₁ := hasDerivAt_besselY' (ν + 1) hz
  rw [add_sub_cancel_right] at hY₁
  have h2 : HasDerivAt (fun w => ν / w * besselY ν w - besselY (ν + 1) w)
      ((0 * z - ν * 1) / z ^ 2 * besselY ν z + ν / z * (ν / z * besselY ν z - besselY (ν + 1) z) -
        (besselY ν z - (ν + 1) / z * besselY (ν + 1) z)) z :=
    (((hasDerivAt_const z ν).div (hasDerivAt_id' z) hz0).mul (hasDerivAt_besselY ν hz)).sub hY₁
  rw [Function.iterate_succ_apply', Function.iterate_one, hd.deriv_eq, h2.deriv,
    deriv_besselY ν hz]
  field_simp
  ring

/-! ### Wronskians -/

/-- The product identity behind the Wronskian of `J_ν` and `J_{−ν}`:
`𝐅(ν + 1; x) 𝐅(−ν; x) − x 𝐅(ν + 2; x) 𝐅(1 − ν; x) = −sin(πν)/π` for the regularized `₀F₁`. -/
private theorem regularizedHGFun_mul_sub_mul_eq (ν x : ℂ) :
    regularizedHGFun 0 {ν + 1} x * regularizedHGFun 0 {-ν} x -
      x * (regularizedHGFun 0 {ν + 2} x * regularizedHGFun 0 {1 - ν} x) = -(sin (π * ν) / π) := by
  set Φ : ℂ → ℂ := fun x => regularizedHGFun 0 {ν + 1} x * regularizedHGFun 0 {-ν} x -
    x * (regularizedHGFun 0 {ν + 2} x * regularizedHGFun 0 {1 - ν} x)
  have hd := hasDerivAt_regularizedHGFun_zero_singleton
  have hΦ (w : ℂ) : HasDerivAt Φ 0 w := by
    have h := ((hd (ν + 1) w).mul (hd (-ν) w)).sub
      ((hasDerivAt_id' w).mul ((hd (ν + 2) w).mul (hd (1 - ν) w)))
    have c₁ := regularizedHGFun_zero_singleton_eq_mul_add_mul (ν + 1) w
    have c₂ := regularizedHGFun_zero_singleton_eq_mul_add_mul (-ν) w
    rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 2 + 1 = ν + 1 + 2 by ring,
      show -ν + 1 = 1 - ν by ring, show 1 - ν + 1 = -ν + 2 by ring] at h
    simp only [Pi.mul_apply] at h
    rw [show ν + 1 + 1 = ν + 2 by ring] at c₁
    rw [show -ν + 1 = 1 - ν by ring] at c₂
    refine h.congr_deriv ?_
    linear_combination regularizedHGFun 0 {ν + 2} w * c₂ + regularizedHGFun 0 {1 - ν} w * c₁
  have hconst := is_const_of_deriv_eq_zero (fun w => (hΦ w).differentiableAt)
    (fun w => (hΦ w).deriv) x 0
  change Φ x = _
  rw [hconst]
  simp only [Φ, zero_mul, sub_zero, regularizedHGFun_zero, regularizedHGFunCoeff_zero_singleton,
    Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
  have h := Gamma_mul_Gamma_one_sub (-ν)
  rw [show 1 - -ν = ν + 1 by ring, mul_neg, sin_neg] at h
  rw [← mul_inv, mul_comm, h, inv_div, neg_div]

/-- The Wronskian of `J_ν` and `J_{−ν}` (DLMF 10.5.1) in cross-product form:
`J_ν(z) J_{−ν−1}(z) + J_{ν+1}(z) J_{−ν}(z) = −2 sin(νπ)/(πz)`; at `z = 0` both sides vanish. -/
theorem besselJ_mul_besselJ_neg_sub_one_add (ν z : ℂ) :
    besselJ ν z * besselJ (-ν - 1) z + besselJ (ν + 1) z * besselJ (-ν) z =
      -2 * sin (ν * π) / (π * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [besselJ_zero, mul_zero, div_zero]
    split_ifs <;> simp_all
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hS := regularizedHGFun_mul_sub_mul_eq ν (-(z / 2) ^ 2)
  have hp₁ : (z / 2) ^ ν * (z / 2) ^ (-ν - 1) = 2 / z := by
    rw [← cpow_add _ _ hz2, show ν + (-ν - 1) = -1 by ring, cpow_neg_one, inv_div]
  have hp₂ : (z / 2) ^ (ν + 1) * (z / 2) ^ (-ν) = z / 2 := by
    rw [← cpow_add _ _ hz2, show ν + 1 + -ν = 1 by ring, cpow_one]
  have hz' : 2 / z * (z / 2) ^ 2 = z / 2 := by
    field_simp
  simp only [besselJ_def]
  rw [show -ν - 1 + 1 = -ν by ring, show ν + 1 + 1 = ν + 2 by ring,
    show -ν + 1 = 1 - ν by ring, mul_comm ν]
  linear_combination (2 / z) * hS +
    (regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) * regularizedHGFun 0 {-ν} (-(z / 2) ^ 2)) * hp₁ +
    (regularizedHGFun 0 {ν + 2} (-(z / 2) ^ 2) * regularizedHGFun 0 {1 - ν} (-(z / 2) ^ 2)) *
      (hp₂ - hz')

/-- **DLMF 10.5.1**, the Wronskian `𝒲{J_ν, J_{−ν}} = J_ν J′_{−ν} − J′_ν J_{−ν} = −2 sin(νπ)/(πz)`
on the slit plane. -/
theorem besselJ_mul_deriv_besselJ_neg_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (besselJ (-ν)) z - deriv (besselJ ν) z * besselJ (-ν) z =
      -2 * sin (ν * π) / (π * z) := by
  rw [(hasDerivAt_besselJ' (-ν) hz).deriv, deriv_besselJ ν hz,
    ← besselJ_mul_besselJ_neg_sub_one_add ν z]
  ring

/-- The cross product `J_{ν+1}(z) Y_ν(z) − J_ν(z) Y_{ν+1}(z) = 2/(πz)`, for every order `ν`; at
`z = 0` both sides vanish. -/
theorem besselJ_add_one_mul_besselY_sub (ν z : ℂ) :
    besselJ (ν + 1) z * besselY ν z - besselJ ν z * besselY (ν + 1) z = 2 / (π * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [besselY_zero_right]
  have hJ := differentiable_besselJ_left hz
  have hY := differentiable_besselY_left hz
  refine eq_of_continuous_of_forall_ne_intCast
    (f := fun ν => besselJ (ν + 1) z * besselY ν z - besselJ ν z * besselY (ν + 1) z)
    (g := fun _ => 2 / (π * z))
    (((hJ.continuous.comp (continuous_id.add continuous_const)).mul hY.continuous).sub
      (hJ.continuous.mul (hY.continuous.comp (continuous_id.add continuous_const))))
    continuous_const
    (fun ν hν => ?_) ν
  have hs := sin_mul_pi_ne_zero hν
  have h := besselJ_mul_besselJ_neg_sub_one_add ν z
  simp only [besselY_eq_div_sin hν, besselY_eq_div_sin (add_one_ne_intCast hν), add_mul,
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

/-! ### The Hankel functions -/

/-- The Hankel function of the first kind, `H⁽¹⁾_ν(z) = J_ν(z) + i Y_ν(z)` (DLMF 10.4.3). -/
@[pp_nodot]
noncomputable def hankelH1 (ν z : ℂ) : ℂ := besselJ ν z + I * besselY ν z

/-- The Hankel function of the second kind, `H⁽²⁾_ν(z) = J_ν(z) − i Y_ν(z)` (DLMF 10.4.3). -/
@[pp_nodot]
noncomputable def hankelH2 (ν z : ℂ) : ℂ := besselJ ν z - I * besselY ν z

/-- A combination `f + c g` of two holomorphic solutions of Bessel's equation at `z` solves it at
`z`. -/
private theorem bessel_ode_add_const_mul {f g : ℂ → ℂ} {ν z : ℂ} (c : ℂ) (hz : z ∈ slitPlane)
    (hf : AnalyticOnNhd ℂ f slitPlane) (hg : AnalyticOnNhd ℂ g slitPlane)
    (hfo : z ^ 2 * deriv^[2] f z + z * deriv f z + (z ^ 2 - ν ^ 2) * f z = 0)
    (hgo : z ^ 2 * deriv^[2] g z + z * deriv g z + (z ^ 2 - ν ^ 2) * g z = 0) :
    z ^ 2 * deriv^[2] (fun w => f w + c * g w) z + z * deriv (fun w => f w + c * g w) z +
      (z ^ 2 - ν ^ 2) * (f z + c * g z) = 0 := by
  have hd : deriv (fun w => f w + c * g w) =ᶠ[𝓝 z] fun w => deriv f w + c * deriv g w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact ((hf w hw).differentiableAt.hasDerivAt.add
      ((hg w hw).differentiableAt.hasDerivAt.const_mul c)).deriv
  have h2 : deriv (fun w => deriv f w + c * deriv g w) z =
      deriv (deriv f) z + c * deriv (deriv g) z :=
    ((hf z hz).deriv.differentiableAt.hasDerivAt.add
      ((hg z hz).deriv.differentiableAt.hasDerivAt.const_mul c)).deriv
  rw [Function.iterate_succ_apply', Function.iterate_one] at hfo hgo ⊢
  rw [hd.deriv_eq, h2, hd.eq_of_nhds]
  linear_combination hfo + c * hgo

/-- `H⁽²⁾_ν = J_ν + (−i) Y_ν`. -/
private theorem hankelH2_eq (ν : ℂ) : hankelH2 ν = fun w => besselJ ν w + -I * besselY ν w :=
  funext fun w => by rw [hankelH2]; ring

/-- The derivative of `H⁽¹⁾_ν` on the slit plane: `H⁽¹⁾_ν′(z) = (ν/z) H⁽¹⁾_ν(z) − H⁽¹⁾_{ν+1}(z)`. -/
theorem hasDerivAt_hankelH1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH1 ν) (ν / z * hankelH1 ν z - hankelH1 (ν + 1) z) z := by
  refine ((hasDerivAt_besselJ ν hz).add ((hasDerivAt_besselY ν hz).const_mul I)).congr_deriv ?_
  simp only [hankelH1]
  ring

/-- The derivative of `H⁽²⁾_ν` on the slit plane: `H⁽²⁾_ν′(z) = (ν/z) H⁽²⁾_ν(z) − H⁽²⁾_{ν+1}(z)`. -/
theorem hasDerivAt_hankelH2 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH2 ν) (ν / z * hankelH2 ν z - hankelH2 (ν + 1) z) z := by
  refine ((hasDerivAt_besselJ ν hz).sub ((hasDerivAt_besselY ν hz).const_mul I)).congr_deriv ?_
  simp only [hankelH2]
  ring

/-- The derivative of `H⁽¹⁾_ν`, as a value of `deriv`. -/
theorem deriv_hankelH1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH1 ν) z = ν / z * hankelH1 ν z - hankelH1 (ν + 1) z :=
  (hasDerivAt_hankelH1 ν hz).deriv

/-- The derivative of `H⁽²⁾_ν`, as a value of `deriv`. -/
theorem deriv_hankelH2 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH2 ν) z = ν / z * hankelH2 ν z - hankelH2 (ν + 1) z :=
  (hasDerivAt_hankelH2 ν hz).deriv

/-- Bessel's equation (DLMF 10.2.1) for `H⁽¹⁾_ν` on the slit plane, for every order `ν`. -/
theorem hankelH1_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (hankelH1 ν) z + z * deriv (hankelH1 ν) z +
      (z ^ 2 - ν ^ 2) * hankelH1 ν z = 0 :=
  bessel_ode_add_const_mul I hz (analyticOnNhd_besselJ ν) (analyticOnNhd_besselY ν)
    (besselJ_ode ν hz) (besselY_ode ν hz)

/-- Bessel's equation (DLMF 10.2.1) for `H⁽²⁾_ν` on the slit plane, for every order `ν`. -/
theorem hankelH2_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (hankelH2 ν) z + z * deriv (hankelH2 ν) z +
      (z ^ 2 - ν ^ 2) * hankelH2 ν z = 0 := by
  rw [hankelH2_eq]
  exact bessel_ode_add_const_mul (-I) hz (analyticOnNhd_besselJ ν) (analyticOnNhd_besselY ν)
    (besselJ_ode ν hz) (besselY_ode ν hz)

/-- The first identity of DLMF 10.6.1 for `H⁽¹⁾_ν`. -/
theorem hankelH1_sub_one_add_hankelH1_add_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH1 (ν - 1) z + hankelH1 (ν + 1) z = 2 * ν / z * hankelH1 ν z := by
  simp only [hankelH1]
  linear_combination besselJ_sub_one_add_besselJ_add_one ν hz +
    I * besselY_sub_one_add_besselY_add_one ν z

/-- The first identity of DLMF 10.6.1 for `H⁽²⁾_ν`. -/
theorem hankelH2_sub_one_add_hankelH2_add_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH2 (ν - 1) z + hankelH2 (ν + 1) z = 2 * ν / z * hankelH2 ν z := by
  simp only [hankelH2]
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
  simp only [hankelH1]
  linear_combination I * besselJ_add_one_mul_besselY_sub ν z

/-- **DLMF 10.5.4**, `𝒲{J_ν, H⁽²⁾_ν} = −2i/(πz)` on the slit plane. -/
theorem besselJ_mul_deriv_hankelH2_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (hankelH2 ν) z - deriv (besselJ ν) z * hankelH2 ν z =
      -2 * I / (π * z) := by
  rw [deriv_hankelH2 ν hz, deriv_besselJ ν hz]
  simp only [hankelH2]
  linear_combination -I * besselJ_add_one_mul_besselY_sub ν z

/-- **DLMF 10.5.5**, `𝒲{H⁽¹⁾_ν, H⁽²⁾_ν} = −4i/(πz)` on the slit plane. -/
theorem hankelH1_mul_deriv_hankelH2_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    hankelH1 ν z * deriv (hankelH2 ν) z - deriv (hankelH1 ν) z * hankelH2 ν z =
      -4 * I / (π * z) := by
  rw [deriv_hankelH1 ν hz, deriv_hankelH2 ν hz]
  simp only [hankelH1, hankelH2]
  linear_combination (-2 * I) * besselJ_add_one_mul_besselY_sub ν z

end Complex
