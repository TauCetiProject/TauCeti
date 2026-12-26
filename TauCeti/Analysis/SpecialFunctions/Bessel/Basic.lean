/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Analytic.IteratedDeriv
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Analytic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Derivatives of the Bessel function of the first kind and Bessel's equation

Mathlib defines the Bessel function of the first kind as
`Complex.besselJ ν z = (z / 2) ^ ν ₀F₁(; ν + 1; -(z / 2) ^ 2)`, with the principal complex power
and the regularized hypergeometric function, and proves that it is holomorphic in `z` on the slit
plane. This file differentiates it there. The derivative of `₀F₁(; b; ·)` is `₀F₁(; b + 1; ·)`,
which gives `J_ν′(z) = (ν / z) J_ν(z) − J_{ν+1}(z)`; Mathlib's three-term recurrence
`2ν J_ν(z) = z J_{ν−1}(z) + z J_{ν+1}(z)` converts it into the other forms. Together they show
that `J_ν` solves Bessel's equation `z² w'' + z w′ + (z² − ν²) w = 0` on the slit plane, for every
complex order `ν`, and they express every iterated derivative of `J_ν` through the `J_μ` with
`μ − ν` an integer.

Since the regularized `₀F₁(; b; x)` is jointly analytic in `(b, x)`, `J_ν(z)` is jointly analytic
in the order and the argument on `ℂ × slitPlane`, and an entire function of the order for every
`z ≠ 0`. Its derivative in the order is therefore holomorphic in `z`, and its mixed partial
derivatives agree; this is what the Bessel function of the second kind is built from at integer
orders, and what differentiates it there.

The ladder relations `(z⁻¹ d/dz)ᵏ (z^ν J_ν(z)) = z^{ν−k} J_{ν−k}(z)` and
`(z⁻¹ d/dz)ᵏ (z^{−ν} J_ν(z)) = (−1)ᵏ z^{−ν−k} J_{ν+k}(z)` are the form of the recurrences used for
the spherical Bessel functions. The operator `z⁻¹ d/dz` is written
`fun f w => w⁻¹ * deriv f w` and its `k`-th power is a `Nat.iterate`.

## Main results

* `Complex.hasDerivAt_besselJ`: `J_ν′(z) = (ν / z) J_ν(z) − J_{ν+1}(z)` on the slit plane, and
  `Complex.hasDerivAt_besselJ'`: `J_ν′(z) = J_{ν−1}(z) − (ν / z) J_ν(z)` (DLMF 10.6.2).
* `Complex.hasDerivAt_besselJ_const_mul`, `Complex.hasDerivAt_besselJ_const_mul'`: the same two
  formulas for `w ↦ J_ν(aw)`, where `aw` lies on the slit plane.
* `Complex.besselJ_sub_one_add_besselJ_add_one`, `Complex.besselJ_sub_one_sub_besselJ_add_one`:
  `J_{ν−1}(z) + J_{ν+1}(z) = (2ν/z) J_ν(z)` and `J_{ν−1}(z) − J_{ν+1}(z) = 2 J_ν′(z)`
  (DLMF 10.6.1).
* `Complex.bessel_ode_of_hasDerivAt`: a shared criterion for Bessel's equation
  (`σ = 1`) and the modified Bessel equation (`σ = −1`).
* `Complex.besselJ_ode`: Bessel's equation `z² J_ν''(z) + z J_ν′(z) + (z² − ν²) J_ν(z) = 0` on the
  slit plane (DLMF 10.2.1).
* `Complex.bessel_ode_div_sq`, `Complex.bessel_ode_lhs_add_const_mul`: Bessel's equation divided
  by `z²`, and linearity of the operator `w ↦ w′′ + w′/z + (σ − ν²/z²) w`.
* `Complex.continuous_bessel_ode_lhs`: for a jointly analytic family `F μ`, the operator
  `w ↦ w′′ + w′/z + c w` applied to `F μ` is continuous in the parameter `μ`.
* `Complex.iteratedDeriv_besselJ`: `J_ν⁽ᵏ⁾(z) = 2⁻ᵏ ∑ₙ₌₀ᵏ (−1)ⁿ (k choose n) J_{ν−k+2n}(z)`
  (DLMF 10.6.7).
* `Complex.hasDerivAt_cpow_mul_besselJ`, `Complex.hasDerivAt_cpow_neg_mul_besselJ`: the
  derivatives of `z^ν J_ν(z)` and `z^{−ν} J_ν(z)`.
* `Complex.analyticAt_uncurry_besselJ`, `Complex.differentiable_besselJ_left`: `J_ν(z)` is jointly
  analytic in `(ν, z)` for `z` in the slit plane, and entire in `ν` for every `z ≠ 0`.
* `Complex.analyticOnNhd_deriv_besselJ_left`: `∂J_ν(z)/∂ν` is holomorphic in `z` on the slit plane.
* `Complex.deriv_besselJ_left_zero`, `Complex.hasDerivAt_deriv_besselJ_left`,
  `Complex.deriv_besselJ_left_sub_one_add_add_one`: `∂J_ν(0)/∂ν = 0`, the derivative in `z` of
  `∂J_ν(z)/∂ν`, and the derivative in `ν` of the first identity of DLMF 10.6.1.
* `Complex.besselJ_mul_besselJ_neg_sub_one_add`, `Complex.besselJ_mul_deriv_besselJ_neg_sub`:
  the Wronskian `𝒲{J_ν, J_{−ν}} = −2 sin(νπ)/(πz)` (DLMF 10.5.1).
* `Complex.iterate_inv_mul_deriv_cpow_mul_besselJ`,
  `Complex.iterate_inv_mul_deriv_cpow_neg_mul_besselJ`: the ladder relations (DLMF 10.6.6).
* `Complex.sqrt_mul_besselJ_two_div_mul_rpow`: for real `x > 0`, `m` and `ν`,
  `x^{1/2} J_ν((2/m) x^{m/2}) = (1/m)^ν x^{(1+mν)/2} 𝐅(; ν + 1; −x^m/m²)`, the series form of
  the transformed functions of DLMF 10.13.3.

## References

* *NIST Digital Library of Mathematical Functions*, §10.2 (Bessel's equation), §10.5
  (Wronskians) and §10.6 (recurrence relations and derivatives).
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.1) and (9.16)–(9.18).
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.6.1)–(4.6.8).

The Wronskian of `J_ν` and `J_{−ν}` is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Bessel/Basic/WeberAndHankel.lean`
(`besselWronskianSeries_eq`, `wronskian_besselJ_neg`); the series form
`Complex.sqrt_mul_besselJ_two_div_mul_rpow` is adapted from `cpow_half_mul_besselJ_smirnov` in its
file `DLMF/Airy/Generalized/OlverSmirnov.lean`.
-/

public section

noncomputable section

open Filter
open scoped Real Topology

namespace Complex

/-- The derivative of the Bessel function of the first kind on the slit plane:
`J_ν′(z) = (ν / z) J_ν(z) − J_{ν+1}(z)`. -/
theorem hasDerivAt_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJ ν) (ν / z * besselJ ν z - besselJ (ν + 1) z) z := by
  have hz2 : z / 2 ∈ slitPlane := by simpa using TauCeti.div_ofReal_mem_slitPlane hz two_pos
  have hz0 : z / 2 ≠ 0 := slitPlane_ne_zero hz2
  have hd : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) z := (hasDerivAt_id' z).div_const 2
  have hpow : HasDerivAt (fun w : ℂ => (w / 2) ^ ν) (ν * (z / 2) ^ (ν - 1) * (1 / 2)) z :=
    hd.cpow_const hz2
  have hg : HasDerivAt (fun w : ℂ => -(w / 2) ^ 2) (-(2 * (z / 2) ^ 1 * (1 / 2))) z :=
    (hd.pow 2).neg
  have hF : HasDerivAt (fun w : ℂ => regularizedHGFun 0 {ν + 1} (-(w / 2) ^ 2))
      (regularizedHGFun 0 {ν + 1 + 1} (-(z / 2) ^ 2) * -(2 * (z / 2) ^ 1 * (1 / 2))) z :=
    (hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) (-(z / 2) ^ 2)).comp z hg
  refine (hpow.mul hF).congr_deriv ?_
  simp only [besselJ, cpow_sub _ _ hz0, cpow_add _ _ hz0, cpow_one]
  field_simp
  ring

/-- The derivative of the Bessel function of the first kind on the slit plane, in the form
`J_ν′(z) = J_{ν−1}(z) − (ν / z) J_ν(z)`. -/
theorem hasDerivAt_besselJ' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJ ν) (besselJ (ν - 1) z - ν / z * besselJ ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_besselJ ν hz).congr_deriv ?_
  have h := two_mul_self_mul_besselJ ν z
  field_simp
  linear_combination h

/-- The derivative of `w ↦ J_ν(aw)` at `z`, for `az` on the slit plane. -/
theorem hasDerivAt_besselJ_const_mul (ν : ℂ) {a z : ℂ} (h : a * z ∈ slitPlane) :
    HasDerivAt (fun w => besselJ ν (a * w))
      (ν / z * besselJ ν (a * z) - a * besselJ (ν + 1) (a * z)) z := by
  have h0 := slitPlane_ne_zero h
  refine ((hasDerivAt_besselJ ν h).comp z ((hasDerivAt_id' z).const_mul a)).congr_deriv ?_
  have ha := left_ne_zero_of_mul h0
  have hz := right_ne_zero_of_mul h0
  field_simp

/-- The derivative of `w ↦ J_ν(aw)` on the slit plane for `aw`, expressed using `J_{ν−1}`. -/
theorem hasDerivAt_besselJ_const_mul' (ν : ℂ) {a z : ℂ} (h : a * z ∈ slitPlane) :
    HasDerivAt (fun w => besselJ ν (a * w))
      (a * besselJ (ν - 1) (a * z) - ν / z * besselJ ν (a * z)) z := by
  have ha := left_ne_zero_of_mul (slitPlane_ne_zero h)
  have hz := right_ne_zero_of_mul (slitPlane_ne_zero h)
  refine ((hasDerivAt_besselJ' ν h).comp z ((hasDerivAt_id' z).const_mul a)).congr_deriv ?_
  field_simp

/-- The derivative of the Bessel function of the first kind on the slit plane, as a value of
`deriv`: `J_ν′(z) = (ν / z) J_ν(z) − J_{ν+1}(z)`. -/
theorem deriv_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ ν) z = ν / z * besselJ ν z - besselJ (ν + 1) z :=
  (hasDerivAt_besselJ ν hz).deriv

/-- The first identity of DLMF 10.6.1 for `J_ν`: `J_{ν−1}(z) + J_{ν+1}(z) = (2ν/z) J_ν(z)` for
`z ≠ 0`. -/
theorem besselJ_sub_one_add_besselJ_add_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJ (ν - 1) z + besselJ (ν + 1) z = 2 * ν / z * besselJ ν z := by
  have h := two_mul_self_mul_besselJ ν z
  field_simp
  linear_combination -h

/-- The second identity of DLMF 10.6.1 for `J_ν`: `J_{ν−1}(z) − J_{ν+1}(z) = 2 J_ν′(z)` on the
slit plane. -/
theorem besselJ_sub_one_sub_besselJ_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ (ν - 1) z - besselJ (ν + 1) z = 2 * deriv (besselJ ν) z := by
  rw [deriv_besselJ ν hz]
  have hz0 := slitPlane_ne_zero hz
  have h := two_mul_self_mul_besselJ ν z
  field_simp
  linear_combination -h

/-- A function `f` with `f′(w) = (ν / w) f(w) − σ g(w)` near `z`, for a function `g` with
`g′(z) = f(z) − ((ν + 1) / z) g(z)`, satisfies a Bessel-type equation at `z`:
`z² f''(z) + z f′(z) + (σ z² − ν²) f(z) = 0`. For `σ = 1`, this is Bessel's equation
(DLMF 10.2.1), with `f = J_ν` and `g = J_{ν+1}`. For `σ = −1`, it is the modified equation
(DLMF 10.25.1), with `f = I_ν`, `g = I_{ν+1}`, or `f = K_ν`, `g = −K_{ν+1}`. -/
theorem bessel_ode_of_hasDerivAt {f g : ℂ → ℂ} {ν z σ : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, HasDerivAt f (ν / w * f w - σ * g w) w)
    (hg : HasDerivAt g (f z - (ν + 1) / z * g z) z) :
    z ^ 2 * deriv^[2] f z + z * deriv f z + (σ * z ^ 2 - ν ^ 2) * f z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · -- At `z = 0`, `f(w) = w (f′(w) + σ g(w)) / ν` off `0` forces `f(0) = 0` when `ν ≠ 0`.
    rcases eq_or_ne ν 0 with rfl | hν
    · simp
    obtain ⟨s, hs, hfs⟩ := hf.exists_mem
    have hfa : AnalyticAt ℂ f 0 :=
      DifferentiableOn.analyticAt (fun w hw => (hfs w hw).differentiableAt.differentiableWithinAt)
        hs
    have h₁ : Tendsto (fun w => w * (deriv f w + σ * g w) / ν) (𝓝[≠] 0) (𝓝 0) := by
      have h : Tendsto (fun w => w * (deriv f w + σ * g w) / ν) (𝓝 0)
          (𝓝 (0 * (deriv f 0 + σ * g 0) / ν)) :=
        ((continuousAt_id.mul
          (hfa.deriv.continuousAt.add (hg.continuousAt.const_mul σ))).div_const ν).tendsto
      rw [zero_mul, zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hfa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hf0 : f 0 = 0 := tendsto_nhds_unique h₂ (h₁.congr' (by
      filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with w hw hw0
      rw [(hfs w hw).deriv]
      field_simp [Set.mem_compl_singleton_iff.mp hw0]
      ring))
    simp [hf0]
  have hd : deriv f =ᶠ[𝓝 z] fun w => ν / w * f w - σ * g w := hf.mono fun w hw => hw.deriv
  have h2 : HasDerivAt (fun w => ν / w * f w - σ * g w)
      ((0 * z - ν * 1) / z ^ 2 * f z + ν / z * (ν / z * f z - σ * g z) -
        σ * (f z - (ν + 1) / z * g z)) z :=
    (((hasDerivAt_const z ν).div (hasDerivAt_id' z) hz).mul hf.self_of_nhds).sub (hg.const_mul σ)
  rw [Function.iterate_succ_apply', Function.iterate_one, hd.deriv_eq, h2.deriv,
    hf.self_of_nhds.deriv]
  field_simp
  ring

/-- Bessel's equation (DLMF 10.2.1): on the slit plane, `J_ν` satisfies
`z² J_ν''(z) + z J_ν′(z) + (z² − ν²) J_ν(z) = 0`, for every complex order `ν`. -/
theorem besselJ_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (besselJ ν) z + z * deriv (besselJ ν) z + (z ^ 2 - ν ^ 2) * besselJ ν z =
      0 := by
  have hJ₁ := hasDerivAt_besselJ' (ν + 1) hz
  rw [add_sub_cancel_right] at hJ₁
  simpa only [one_mul] using bessel_ode_of_hasDerivAt (σ := 1)
    (Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw =>
      by simpa only [one_mul] using hasDerivAt_besselJ ν hw)
    hJ₁

/-- Bessel's equation `z² w''(z) + z w′(z) + (z² − ν²) w(z) = 0` at `z ≠ 0`, divided by `z²`:
`w''(z) + w′(z)/z + (1 − ν²/z²) w(z) = 0`. -/
theorem bessel_ode_div_sq {ν z : ℂ} {w : ℂ → ℂ} (hz : z ≠ 0)
    (h : z ^ 2 * deriv^[2] w z + z * deriv w z + (z ^ 2 - ν ^ 2) * w z = 0) :
    deriv^[2] w z + deriv w z / z + (1 - ν ^ 2 / z ^ 2) * w z = 0 := by
  field_simp
  linear_combination h

/-- The inhomogeneous Bessel operator `w ↦ w′′ + w′/z + (σ − ν²/z²) w` is linear on functions
analytic at `z`: its value at `f + c g` is its value at `f` plus `c` times its value at `g`. For
`σ = 1` and `σ = −1` it is the operator of Bessel's equation and of the modified Bessel
equation. -/
theorem bessel_ode_lhs_add_const_mul {σ ν z c : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) :
    deriv^[2] (fun w => f w + c * g w) z + deriv (fun w => f w + c * g w) z / z +
        (σ - ν ^ 2 / z ^ 2) * (f z + c * g z) =
      (deriv^[2] f z + deriv f z / z + (σ - ν ^ 2 / z ^ 2) * f z) +
        c * (deriv^[2] g z + deriv g z / z + (σ - ν ^ 2 / z ^ 2) * g z) := by
  have hd : deriv (fun w => f w + c * g w) =ᶠ[𝓝 z] fun w => deriv f w + c * deriv g w := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with w hfw hgw
    exact (hfw.differentiableAt.hasDerivAt.add
      (hgw.differentiableAt.hasDerivAt.const_mul c)).deriv
  have hd₂ : deriv (fun w => deriv f w + c * deriv g w) z =
      deriv (deriv f) z + c * deriv (deriv g) z :=
    (hf.deriv.differentiableAt.hasDerivAt.add
      (hg.deriv.differentiableAt.hasDerivAt.const_mul c)).deriv
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [hd.deriv_eq, hd.self_of_nhds, hd₂]
  ring

/-- The inhomogeneous Bessel operator `w ↦ w′′ + w′/z + c w` is continuous in a parameter: if
`(μ, w) ↦ F μ w` is jointly analytic at `(μ, z)` for every `μ`, and the coefficient `c μ` is
continuous in `μ`, then `μ ↦ (F μ)′′(z) + (F μ)′(z)/z + c(μ) F μ z` is continuous. -/
theorem continuous_bessel_ode_lhs {F : ℂ → ℂ → ℂ} {c : ℂ → ℂ} {z : ℂ}
    (hF : ∀ μ, AnalyticAt ℂ (fun q : ℂ × ℂ => F q.1 q.2) (μ, z)) (hc : Continuous c) :
    Continuous fun μ => deriv^[2] (F μ) z + deriv (F μ) z / z + c μ * F μ z := by
  have hcont (g : ℂ × ℂ → ℂ) (hg : ∀ μ, AnalyticAt ℂ g (μ, z)) : Continuous fun μ => g (μ, z) :=
    continuous_iff_continuousAt.mpr fun μ => (hg μ).curry_left.continuousAt
  -- The first and second partial derivatives in the second variable are jointly analytic.
  have h₁ (μ : ℂ) : AnalyticAt ℂ (fun q : ℂ × ℂ => deriv (F q.1) q.2) (μ, z) :=
    (hF μ).deriv_snd
  have h₂ (μ : ℂ) : AnalyticAt ℂ (fun q : ℂ × ℂ => deriv (deriv (F q.1)) q.2) (μ, z) :=
    (h₁ μ).deriv_snd
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  exact ((hcont _ h₂).add ((hcont _ h₁).div_const z)).add (hc.mul (hcont _ hF))

/-- The iterated derivatives of the Bessel function of the first kind on the slit plane
(DLMF 10.6.7): `J_ν⁽ᵏ⁾(z) = 2⁻ᵏ ∑ₙ₌₀ᵏ (−1)ⁿ (k choose n) J_{ν−k+2n}(z)`. -/
theorem iteratedDeriv_besselJ (ν : ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv k (besselJ ν) z =
      (2 ^ k)⁻¹ * ∑ n ∈ Finset.range (k + 1), (-1) ^ n * (k.choose n : ℂ) *
        besselJ (ν - k + 2 * n) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have heq : iteratedDeriv k (besselJ ν) =ᶠ[𝓝 z] fun w => (2 ^ k)⁻¹ *
        ∑ n ∈ Finset.range (k + 1), (-1) ^ n * (k.choose n : ℂ) * besselJ (ν - k + 2 * n) w := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
      exact ih hw
    have hJ (μ : ℂ) : HasDerivAt (besselJ μ) ((besselJ (μ - 1) z - besselJ (μ + 1) z) / 2) z := by
      rw [besselJ_sub_one_sub_besselJ_add_one μ hz, mul_div_cancel_left₀ _ two_ne_zero]
      exact (analyticAt_besselJ μ hz).differentiableAt.hasDerivAt
    have hsum := (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range (k + 1)) =>
      (hJ (ν - k + 2 * n)).const_mul ((-1) ^ n * (k.choose n : ℂ))).const_mul (2 ^ k)⁻¹
    rw [iteratedDeriv_succ, heq.deriv_eq, hsum.deriv]
    -- the Pascal rule `C(k + 1, n) = C(k, n) + C(k, n - 1)` for the alternating binomial sum
    have hpascal (a : ℕ → ℂ) :
        ∑ n ∈ Finset.range (k + 1 + 1), (-1) ^ n * ((k + 1).choose n : ℂ) * a n =
          ∑ n ∈ Finset.range (k + 1), (-1) ^ n * (k.choose n : ℂ) * (a n - a (n + 1)) := by
      calc _ = ∑ n ∈ Finset.range (k + 2), ((k + 1).choose n : ℂ) * ((-1) ^ n * a n) :=
            Finset.sum_congr rfl fun n _ => by ring
        _ = _ := Finset.sum_choose_succ_mul (fun n _ => (-1) ^ n * a n) k
        _ = _ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun n _ => by ring
    have h₁ (n : ℕ) : besselJ (ν - k + 2 * n - 1) z = besselJ (ν - (k + 1 : ℕ) + 2 * n) z := by
      congr 1; push_cast; ring
    have h₂ (n : ℕ) :
        besselJ (ν - k + 2 * n + 1) z = besselJ (ν - (k + 1 : ℕ) + 2 * (n + 1 : ℕ)) z := by
      congr 1; push_cast; ring
    have h := hpascal fun n => besselJ (ν - (k + 1 : ℕ) + 2 * n) z
    simp only [h₁, h₂]
    rw [h, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring

/-- The derivative of `z^ν J_ν(z)` on the slit plane is `z^ν J_{ν−1}(z)`. -/
theorem hasDerivAt_cpow_mul_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ ν * besselJ ν w) (z ^ ν * besselJ (ν - 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := ν) hz).mul (hasDerivAt_besselJ' ν hz)).congr_deriv
    ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- The derivative of `z^{−ν} J_ν(z)` on the slit plane is `−z^{−ν} J_{ν+1}(z)`. -/
theorem hasDerivAt_cpow_neg_mul_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ (-ν) * besselJ ν w) (-(z ^ (-ν) * besselJ (ν + 1) z)) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := -ν) hz).mul (hasDerivAt_besselJ ν hz)).congr_deriv
    ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- The ladder relation of DLMF 10.6.6 for `z^ν J_ν(z)`: on the slit plane,
`(z⁻¹ d/dz)ᵏ (z^ν J_ν(z)) = z^{ν−k} J_{ν−k}(z)`. -/
theorem iterate_inv_mul_deriv_cpow_mul_besselJ (ν : ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k] (fun w => w ^ ν * besselJ ν w) z =
      z ^ (ν - k) * besselJ (ν - k) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have heq : (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k] (fun w => w ^ ν * besselJ ν w)
        =ᶠ[𝓝 z] fun w => w ^ (ν - k) * besselJ (ν - k) w := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
      exact ih hw
    have hk : ν - (k + 1 : ℕ) = ν - k - 1 := by push_cast; ring
    rw [Function.iterate_succ_apply', heq.deriv_eq,
      (hasDerivAt_cpow_mul_besselJ (ν - k) hz).deriv, hk,
      cpow_sub (ν - k) 1 (slitPlane_ne_zero hz), cpow_one]
    ring

/-- The ladder relation of DLMF 10.6.6 for `z^{−ν} J_ν(z)`: on the slit plane,
`(z⁻¹ d/dz)ᵏ (z^{−ν} J_ν(z)) = (−1)ᵏ z^{−ν−k} J_{ν+k}(z)`. -/
theorem iterate_inv_mul_deriv_cpow_neg_mul_besselJ (ν : ℂ) (k : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k] (fun w => w ^ (-ν) * besselJ ν w) z =
      (-1) ^ k * z ^ (-ν - k) * besselJ (ν + k) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have heq : (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k] (fun w => w ^ (-ν) * besselJ ν w)
        =ᶠ[𝓝 z] fun w => (-1) ^ k * (w ^ (-(ν + k)) * besselJ (ν + k) w) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
      rw [ih hw, neg_add', mul_assoc]
    have hk₁ : -ν - (k + 1 : ℕ) = -(ν + k) - 1 := by push_cast; ring
    have hk₂ : ν + (k + 1 : ℕ) = ν + k + 1 := by push_cast; ring
    rw [Function.iterate_succ_apply', heq.deriv_eq,
      ((hasDerivAt_cpow_neg_mul_besselJ (ν + k) hz).const_mul _).deriv, hk₁, hk₂,
      cpow_sub (-(ν + k)) 1 (slitPlane_ne_zero hz), cpow_one, pow_succ]
    ring

/-! ### Dependence on the order -/

/-- `J_ν(z)` is jointly analytic in the order `ν` and the argument `z`, for `z` in the slit
plane. -/
theorem analyticAt_uncurry_besselJ {p : ℂ × ℂ} (hp : p.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => besselJ q.1 q.2) p := by
  have h2 : p.2 / 2 ∈ slitPlane := by simpa using TauCeti.div_ofReal_mem_slitPlane hp two_pos
  have hfst : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) p := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2 / 2) p := analyticAt_snd.div_const
  rw [besselJ_def]
  exact (hsnd.cpow hfst h2).mul
    ((hfst.add analyticAt_const).regularizedHGFun_zero_singleton (hsnd.pow 2).neg)

/-- For `z ≠ 0`, `J_ν(z)` is an entire function of the order `ν`. -/
theorem differentiable_besselJ_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => besselJ ν z := fun ν =>
  (differentiableAt_id.const_cpow (Or.inl (div_ne_zero hz two_ne_zero))).mul
    ((differentiable_id.add_const 1).regularizedHGFun_zero_singleton (differentiable_const _) ν)

/-- The derivative `∂J_ν(z)/∂ν` in the order is holomorphic in `z` on the slit plane. -/
theorem analyticOnNhd_deriv_besselJ_left (ν : ℂ) :
    AnalyticOnNhd ℂ (fun z => deriv (fun μ => besselJ μ z) ν) slitPlane := by
  set F : ℂ × ℂ → ℂ := fun q => besselJ q.1 q.2
  -- The derivative in the order is the partial derivative `fderiv ℂ F (ν, z) (1, 0)`.
  have heq (z : ℂ) (hz : z ∈ slitPlane) :
      fderiv ℂ F (ν, z) (1, 0) = deriv (fun μ => besselJ μ z) ν :=
    ((analyticAt_uncurry_besselJ (p := (ν, z)) hz).differentiableAt.hasFDerivAt.comp_hasDerivAt ν
      ((hasDerivAt_id ν).prodMk (hasDerivAt_const ν z))).deriv.symm
  intro z hz
  have hF : AnalyticAt ℂ (fderiv ℂ F) (ν, z) := (analyticAt_uncurry_besselJ (p := (ν, z)) hz).fderiv
  have hA : AnalyticAt ℂ (fun w => fderiv ℂ F (ν, w) (1, 0)) z :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _).comp
      (hF.comp (analyticAt_const.prod analyticAt_id))
  exact hA.congr (Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) heq)


/-- At `z = 0`, the order derivative `∂_ν J_ν(0)` vanishes for every `ν`: `ν ↦ J_ν(0)` is the
indicator of `{0}`, locally constant off `0` and not differentiable at `0`. -/
@[simp]
theorem deriv_besselJ_left_zero (x : ℂ) : deriv (fun μ => besselJ μ 0) x = 0 := by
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

/-- The derivative in `w` of `∂_ν J_ν(w)` at order `μ`, on the slit plane:
`∂_w ∂_ν J_ν(w)|_{ν=μ} = J_μ(w)/w + (μ/w) ∂_ν J_ν(w)|_{ν=μ} − ∂_ν J_ν(w)|_{ν=μ+1}`. -/
theorem hasDerivAt_deriv_besselJ_left (μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => deriv (fun ν => besselJ ν w) μ)
      (besselJ μ z / z + μ / z * deriv (fun ν => besselJ ν z) μ -
        deriv (fun ν => besselJ ν z) (μ + 1)) z := by
  have hJ := differentiable_besselJ_left (slitPlane_ne_zero hz)
  have hA := analyticAt_uncurry_besselJ (p := (μ, z)) hz
  have hc := deriv_deriv_comm (g := fun q : ℂ × ℂ => besselJ q.1 q.2) (t := μ) (x := z)
    hA.contDiffAt
  refine ((TauCeti.contDiffAt_deriv_slice_left (n := 1) hA.contDiffAt).differentiableAt
    one_ne_zero).hasDerivAt.congr_deriv ?_
  dsimp only at hc ⊢
  rw [← hc]
  have h2 : HasDerivAt (fun ν => ν / z * besselJ ν z - besselJ (ν + 1) z)
      (1 / z * besselJ μ z + μ / z * deriv (fun ν => besselJ ν z) μ -
        deriv (fun ν => besselJ ν z) (μ + 1)) μ :=
    (((hasDerivAt_id' μ).div_const z).mul (hJ μ).hasDerivAt).sub
      ((hJ (μ + 1)).hasDerivAt.comp_add_const μ 1)
  rw [funext fun ν => deriv_besselJ ν hz, h2.deriv]
  ring

/-- The derivative in the order of the first identity of DLMF 10.6.1 for `J_ν`:
`∂_ν J_ν(z)|_{ν=μ−1} + ∂_ν J_ν(z)|_{ν=μ+1} = (2/z) J_μ(z) + (2μ/z) ∂_ν J_ν(z)|_{ν=μ}`. -/
theorem deriv_besselJ_left_sub_one_add_add_one (z μ : ℂ) :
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
    (Filter.Eventually.of_forall fun ν => besselJ_sub_one_add_besselJ_add_one ν hz))

/-! ### The Wronskian of `J_ν` and `J_{−ν}` -/

/-- The Wronskian of `J_ν` and `J_{−ν}` (DLMF 10.5.1) in cross-product form:
`J_ν(z) J_{−ν−1}(z) + J_{ν+1}(z) J_{−ν}(z) = −2 sin(νπ)/(πz)`; at `z = 0` both sides vanish. -/
theorem besselJ_mul_besselJ_neg_sub_one_add (ν z : ℂ) :
    besselJ ν z * besselJ (-ν - 1) z + besselJ (ν + 1) z * besselJ (-ν) z =
      -2 * sin (ν * π) / (π * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [besselJ_zero, mul_zero, div_zero]
    split_ifs <;> simp_all
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hS := regularizedHGFun_zero_singleton_mul_sub_mul ν (-(z / 2) ^ 2)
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

/-- For real `x > 0`, `m` and `ν`, with real powers of `x` and `𝐅(; b; w) = ₀F₁(; b; w) / Γ(b)`,
`x^{1/2} J_ν((2/m) x^{m/2}) = (1/m)^ν x^{(1+mν)/2} 𝐅(; ν + 1; −x^m/m²)` (principal power
`(1/m)^ν`). -/
theorem sqrt_mul_besselJ_two_div_mul_rpow {m x : ℝ} (hx : 0 < x) (ν : ℝ) :
    ((√x : ℝ) : ℂ) * besselJ (ν : ℂ) ((2 / m * x ^ (m / 2) : ℝ) : ℂ) =
      ((m⁻¹ : ℝ) : ℂ) ^ (ν : ℂ) * ((x ^ ((1 + m * ν) / 2) : ℝ) : ℂ) *
        regularizedHGFun 0 {(ν : ℂ) + 1} (-((x ^ m / m ^ 2 : ℝ) : ℂ)) := by
  have hx0 : 0 ≤ x ^ (m / 2) := Real.rpow_nonneg hx.le _
  have h2 : ((2 / m * x ^ (m / 2) : ℝ) : ℂ) / 2 = ((x ^ (m / 2) * m⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  have hsq : ((x ^ (m / 2) * m⁻¹ : ℝ) : ℂ) ^ 2 = ((x ^ m / m ^ 2 : ℝ) : ℂ) := by
    rw [← ofReal_pow, mul_pow, ← Real.rpow_natCast (x ^ (m / 2)), ← Real.rpow_mul hx.le,
      show m / 2 * ((2 : ℕ) : ℝ) = m by push_cast; ring, inv_pow, div_eq_mul_inv]
  rw [besselJ_def]
  beta_reduce
  rw [h2, hsq, ofReal_mul, ofReal_mul_cpow hx0, ← ofReal_cpow hx0, ← Real.rpow_mul hx.le,
    Real.sqrt_eq_rpow, show (1 + m * ν) / 2 = 1 / 2 + m / 2 * ν by ring, Real.rpow_add hx,
    ofReal_mul]
  ring

end Complex
