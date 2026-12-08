/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Quadratic transformations of the Gauss function near the origin

Kummer's quadratic transformations relate a Gauss function `F(a, b; c; z)` to a Gauss function
of an argument of degree two in `z`. This file proves three of them as identities of germs at
`z = 0`, for Mathlib's series `₂F₁`:

* `F(a, b; 2b; z) = (1 − z/2)^{−a} F(a/2, a/2 + 1/2; b + 1/2; (z/(2 − z))²)` (DLMF 15.8.13);
* `F(a, b; a + b + 1/2; 4z(1 − z)) = F(2a, 2b; a + b + 1/2; z)` (DLMF 15.8.18);
* `F(a, 1 − a; c; z) = (1 − z)^{c−1} F(c/2 − a/2, c/2 + a/2 − 1/2; c; 4z(1 − z))` (DLMF 15.8.20).

In each identity both sides are analytic at `0`, take the value `1` there, and solve the same
hypergeometric equation near `0`. For `w = 4z(1 − z)` this rests on `1 − w = (1 − 2z)²`, and for
`w = (z/(2 − z))²` on `1 − w = 4(1 − z)/(2 − z)²`: the change of variable carries the equation
of `F(·; w)` into a multiple of the equation in `z`, and the factor `(1 − z/2)^{−a}`,
respectively `(1 − z)^{c−1}`, shifts the exponents as required. When the third parameter is not a
nonpositive integer, a solution analytic at `0` is determined by its value there
(`AnalyticAt.eventuallyEq_mul_ordinaryHypergeometric_of_gaussEquation`), which gives the
identities. By the identity theorem, each identity then holds on every connected open set
containing `0` on which both sides have holomorphic continuations.

## Main results

* `TauCeti.ordinaryHypergeometric_two_mul_eventuallyEq`: DLMF 15.8.13 near `0`.
* `TauCeti.ordinaryHypergeometric_four_mul_mul_one_sub_eventuallyEq`: DLMF 15.8.18 near `0`, over
  `ℝ` and `ℂ`.
* `TauCeti.ordinaryHypergeometric_one_sub_eventuallyEq`: DLMF 15.8.20 near `0`.

## References

* NIST Digital Library of Mathematical Functions, §15.8(iii), <https://dlmf.nist.gov/15.8.iii>.
* N. N. Lebedev, *Special Functions and Their Applications*, §9.6, pp. 250–251.
* N. M. Temme, *Special Functions*, §5.8, pp. 122–123.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

section RCLike

variable {𝕂 : Type*} [RCLike 𝕂]

/-- The hypergeometric operator with parameters `(A, B, C)`, applied to `p · (F ∘ φ)` at `z`,
where `F = ₂F₁(a, b; c; ·)`, written through the derivatives of `p`, `φ` and `F`. -/
private theorem gaussOperator_mul_comp {a b c A B C z : 𝕂} {p φ : 𝕂 → 𝕂}
    (hp : AnalyticAt 𝕂 p z) (hφ : AnalyticAt 𝕂 φ z) (hz : ‖φ z‖ < 1) :
    z * (1 - z) * deriv (deriv fun y => p y * ₂F₁ a b c (φ y)) z +
        (C - (A + B + 1) * z) * deriv (fun y => p y * ₂F₁ a b c (φ y)) z -
        A * B * (p z * ₂F₁ a b c (φ z)) =
      z * (1 - z) * (deriv (deriv p) z * ₂F₁ a b c (φ z) +
          2 * deriv p z * (deriv (₂F₁ a b c) (φ z) * deriv φ z) +
          p z * (deriv (deriv (₂F₁ a b c)) (φ z) * deriv φ z ^ 2 +
            deriv (₂F₁ a b c) (φ z) * deriv (deriv φ) z)) +
        (C - (A + B + 1) * z) * (deriv p z * ₂F₁ a b c (φ z) +
          p z * (deriv (₂F₁ a b c) (φ z) * deriv φ z)) -
        A * B * (p z * ₂F₁ a b c (φ z)) := by
  have hF : AnalyticAt 𝕂 (₂F₁ a b c) (φ z) :=
    analyticOnNhd_ordinaryHypergeometric 𝕂 a b c _ (mem_ball_zero_iff.mpr hz)
  rw [(hp.hasDerivAt_deriv_mul_comp hφ hF).deriv,
    (hp.deriv_mul_comp_eventuallyEq hφ hF).self_of_nhds]

/-- The map `z ↦ 4z(1 − z)` has derivative `4 − 8z`. -/
private theorem hasDerivAt_four_mul_mul_one_sub (z : 𝕂) :
    HasDerivAt (fun y : 𝕂 => 4 * y * (1 - y)) (4 - 8 * z) z := by
  have h := hasDerivAt_quadratic (0 : 𝕂) 4 (-4) z
  convert h using 1
  · funext y
    ring
  · ring

private theorem deriv_four_mul_mul_one_sub (z : 𝕂) :
    deriv (fun y : 𝕂 => 4 * y * (1 - y)) z = 4 - 8 * z :=
  (hasDerivAt_four_mul_mul_one_sub z).deriv

private theorem deriv_deriv_four_mul_mul_one_sub (z : 𝕂) :
    deriv (deriv fun y : 𝕂 => 4 * y * (1 - y)) z = -8 := by
  rw [funext deriv_four_mul_mul_one_sub]
  have h := ((hasDerivAt_id z).const_mul (8 : 𝕂)).const_sub 4
  simp at h
  exact h.deriv

/-- Near `0`, the argument `4z(1 − z)` lies in the open unit disk. -/
private theorem eventually_norm_four_mul_mul_one_sub_lt_one :
    ∀ᶠ z in 𝓝 (0 : 𝕂), ‖z‖ < 1 ∧ ‖4 * z * (1 - z)‖ < 1 := by
  have hc : Continuous fun y : 𝕂 => 4 * y * (1 - y) := by fun_prop
  filter_upwards [Metric.ball_mem_nhds (0 : 𝕂) one_pos,
    hc.continuousAt (x := 0) |>.eventually (Metric.ball_mem_nhds _ one_pos)] with z hz hφ
  simp only [mul_zero, zero_mul, Metric.mem_ball, dist_zero_right] at hz hφ
  exact ⟨hz, hφ⟩

/-- **A quadratic transformation of the Gauss function** (DLMF 15.8.18), near `0`: if
`a + b + 1/2` is not a nonpositive integer, then
`F(a, b; a + b + 1/2; 4z(1 − z)) = F(2a, 2b; a + b + 1/2; z)` for `z` near `0`. -/
theorem ordinaryHypergeometric_four_mul_mul_one_sub_eventuallyEq {a b : 𝕂}
    (hc : ∀ k : ℕ, (k : 𝕂) ≠ -(a + b + 1 / 2)) :
    (fun z : 𝕂 => ₂F₁ a b (a + b + 1 / 2) (4 * z * (1 - z))) =ᶠ[𝓝 0]
      (₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) : 𝕂 → 𝕂) := by
  set c := a + b + 1 / 2
  set g : 𝕂 → 𝕂 := fun z => 1 * ₂F₁ a b c (4 * z * (1 - z)) with hg
  have hφ (z : 𝕂) : AnalyticAt 𝕂 (fun y : 𝕂 => 4 * y * (1 - y)) z := by fun_prop
  have hg0 : AnalyticAt 𝕂 g 0 :=
    analyticAt_const.mul <| AnalyticAt.comp_of_eq
      (analyticOnNhd_ordinaryHypergeometric 𝕂 a b c 0 (by simp)) (hφ 0) (by simp)
  have hode : ∀ᶠ z in 𝓝 0, z * (1 - z) * deriv (deriv g) z +
      (c - (2 * a + 2 * b + 1) * z) * deriv g z - 2 * a * (2 * b) * g z = 0 := by
    filter_upwards [eventually_norm_four_mul_mul_one_sub_lt_one] with z ⟨_, hz⟩
    have hF := ordinaryHypergeometric_gaussEquation_of_norm_lt_one a b c hc hz
    have h := gaussOperator_mul_comp (a := a) (b := b) (c := c) (A := 2 * a) (B := 2 * b) (C := c)
      (p := fun _ => 1) analyticAt_const (hφ z) hz
    rw [deriv_deriv_four_mul_mul_one_sub, deriv_four_mul_mul_one_sub] at h
    simp only [deriv_const', mul_zero, zero_mul, one_mul, add_zero, zero_add] at h
    rw [hg]
    simp only [one_mul] at h ⊢
    rw [h]
    -- The equation of `F` at `w = 4z(1 − z)`, where `1 − w = (1 − 2z)²`, times `4`.
    linear_combination 4 * hF
  have key := hg0.eventuallyEq_mul_ordinaryHypergeometric_of_gaussEquation hc hode
  refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun z => ?_)
    (key.trans (Filter.Eventually.of_forall fun z => ?_))
  · simp [hg]
  · simp [hg]

end RCLike

open Complex

/-- The power `p(y) = (1 − κ y)^μ` and its first two derivatives at a point `z` with
`1 − κ z ∈ slitPlane`, written through `Q = (1 − κ z)^{μ−2}`: `p = Q (1 − κ z)²`,
`p′ = −κ μ Q (1 − κ z)` and `p′′ = κ² μ (μ − 1) Q`. -/
private theorem one_sub_mul_cpow_derivs {κ μ z : ℂ} (hz : 1 - κ * z ∈ slitPlane) :
    (1 - κ * z) ^ μ = (1 - κ * z) ^ (μ - 2) * (1 - κ * z) ^ 2 ∧
    deriv (fun y => (1 - κ * y) ^ μ) z = -(κ * μ) * ((1 - κ * z) ^ (μ - 2) * (1 - κ * z)) ∧
    deriv (deriv fun y => (1 - κ * y) ^ μ) z = κ ^ 2 * μ * (μ - 1) * (1 - κ * z) ^ (μ - 2) := by
  have hne : 1 - κ * z ≠ 0 := slitPlane_ne_zero hz
  have hd (y : ℂ) (hy : 1 - κ * y ∈ slitPlane) :
      HasDerivAt (fun y => (1 - κ * y) ^ μ) (μ * (1 - κ * y) ^ (μ - 1) * -(κ * 1)) y :=
    (((hasDerivAt_id' y).const_mul κ).const_sub 1).cpow_const hy
  have hev : deriv (fun y => (1 - κ * y) ^ μ) =ᶠ[𝓝 z]
      fun y => μ * (1 - κ * y) ^ (μ - 1) * -(κ * 1) := by
    have hc : Continuous fun y : ℂ => 1 - κ * y := by fun_prop
    filter_upwards [hc.continuousAt.eventually (isOpen_slitPlane.mem_nhds hz)] with y hy
    exact (hd y hy).deriv
  have hd2 : HasDerivAt (fun y => μ * (1 - κ * y) ^ (μ - 1) * -(κ * 1))
      (μ * ((μ - 1) * (1 - κ * z) ^ (μ - 1 - 1) * -(κ * 1)) * -(κ * 1)) z :=
    (((((hasDerivAt_id' z).const_mul κ).const_sub 1).cpow_const hz).const_mul μ).mul_const _
  have h₁ : (1 - κ * z) ^ (μ - 1) = (1 - κ * z) ^ (μ - 2) * (1 - κ * z) := by
    rw [show μ - 1 = (μ - 2) + 1 by ring, cpow_add _ _ hne, cpow_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [show μ = (μ - 1) + 1 by ring, cpow_add _ _ hne, cpow_one,
      show μ - 1 + 1 - 2 = μ - 2 by ring, h₁]
    ring
  · rw [(hd z hz).deriv, h₁]
    ring
  · rw [(hd2.congr_of_eventuallyEq hev).deriv, show μ - 1 - 1 = μ - 2 by ring]
    ring

/-- **A quadratic transformation of the Gauss function** (DLMF 15.8.20), near `0`: if `c` is not
a nonpositive integer, then
`F(a, 1 − a; c; z) = (1 − z)^{c−1} F(c/2 − a/2, c/2 + a/2 − 1/2; c; 4z(1 − z))` for `z` near
`0`. -/
theorem ordinaryHypergeometric_one_sub_eventuallyEq {a c : ℂ}
    (hc : ∀ k : ℕ, (k : ℂ) ≠ -c) :
    (₂F₁ a (1 - a) c : ℂ → ℂ) =ᶠ[𝓝 0] fun z =>
      (1 - z) ^ (c - 1) * ₂F₁ (c / 2 - a / 2) (c / 2 + a / 2 - 1 / 2) c (4 * z * (1 - z)) := by
  set a' := c / 2 - a / 2
  set b' := c / 2 + a / 2 - 1 / 2
  set p : ℂ → ℂ := fun z => (1 - 1 * z) ^ (c - 1) with hp
  set g : ℂ → ℂ := fun z => p z * ₂F₁ a' b' c (4 * z * (1 - z)) with hg
  have hφ (z : ℂ) : AnalyticAt ℂ (fun y : ℂ => 4 * y * (1 - y)) z := by fun_prop
  have hslit (z : ℂ) (hz : ‖z‖ < 1) : 1 - 1 * z ∈ slitPlane := by
    simpa using one_sub_mem_slitPlane_of_norm_lt_one hz
  have hpa (z : ℂ) (hz : ‖z‖ < 1) : AnalyticAt ℂ p z :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const (hslit z hz)
  have hg0 : AnalyticAt ℂ g 0 :=
    (hpa 0 (by simp)).mul <| AnalyticAt.comp_of_eq
      (analyticOnNhd_ordinaryHypergeometric ℂ a' b' c 0 (by simp)) (hφ 0) (by simp)
  have hode : ∀ᶠ z in 𝓝 0, z * (1 - z) * deriv (deriv g) z +
      (c - (a + (1 - a) + 1) * z) * deriv g z - a * (1 - a) * g z = 0 := by
    filter_upwards [eventually_norm_four_mul_mul_one_sub_lt_one] with z ⟨hz₁, hz⟩
    have hF := ordinaryHypergeometric_gaussEquation_of_norm_lt_one a' b' c hc hz
    have h := gaussOperator_mul_comp (a := a') (b := b') (c := c) (A := a) (B := 1 - a) (C := c)
      (hpa z hz₁) (hφ z) hz
    obtain ⟨hp₀, hp₁, hp₂⟩ := one_sub_mul_cpow_derivs (μ := c - 1) (hslit z hz₁)
    rw [hg, h, hp₁, hp₂]
    simp only [hp]
    rw [hp₀, deriv_deriv_four_mul_mul_one_sub, deriv_four_mul_mul_one_sub]
    -- The equation of `F` at `w = 4z(1 − z)`, times `4 (1 − z)^{c−1}`.
    linear_combination 4 * (1 - 1 * z) ^ (c - 1 - 2) * (1 - 1 * z) ^ 2 * hF
  have key := hg0.eventuallyEq_mul_ordinaryHypergeometric_of_gaussEquation hc hode
  refine ((key.trans (Filter.Eventually.of_forall fun z => ?_)).symm.trans
    (Filter.Eventually.of_forall fun z => ?_))
  · simp [hg, hp]
  · simp [hg, hp]

/-- The map `z ↦ (z/(2 − z))²` has derivative `4z/(2 − z)³` at `z ≠ 2`. -/
private theorem hasDerivAt_div_two_sub_sq {z : ℂ} (hz : 2 - z ≠ 0) :
    HasDerivAt (fun y : ℂ => (y / (2 - y)) ^ 2) (4 * z / (2 - z) ^ 3) z := by
  have h := ((hasDerivAt_id' z).div ((hasDerivAt_id' z).const_sub 2) hz).pow 2
  convert h using 1
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-- The map `z ↦ (z/(2 − z))²` has second derivative `(8 + 8z)/(2 − z)⁴` at `z ≠ 2`. -/
private theorem deriv_deriv_div_two_sub_sq {z : ℂ} (hz : 2 - z ≠ 0) :
    deriv (deriv fun y : ℂ => (y / (2 - y)) ^ 2) z = (8 + 8 * z) / (2 - z) ^ 4 := by
  have hev : deriv (fun y : ℂ => (y / (2 - y)) ^ 2) =ᶠ[𝓝 z] fun y => 4 * y / (2 - y) ^ 3 := by
    have hc : Continuous fun y : ℂ => 2 - y := by fun_prop
    filter_upwards [hc.continuousAt.eventually (isOpen_ne.mem_nhds hz)] with y hy
    exact (hasDerivAt_div_two_sub_sq hy).deriv
  have h := ((hasDerivAt_id' z).const_mul 4).div (((hasDerivAt_id' z).const_sub 2).pow 3)
    (pow_ne_zero 3 hz)
  rw [(h.congr_of_eventuallyEq hev).deriv]
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- **A quadratic transformation of the Gauss function** (DLMF 15.8.13), near `0`: if `2b` is not
a nonpositive integer, then
`F(a, b; 2b; z) = (1 − z/2)^{−a} F(a/2, a/2 + 1/2; b + 1/2; (z/(2 − z))²)` for `z` near `0`. -/
theorem ordinaryHypergeometric_two_mul_eventuallyEq {a b : ℂ}
    (hb : ∀ k : ℕ, (k : ℂ) ≠ -(2 * b)) :
    (₂F₁ a b (2 * b) : ℂ → ℂ) =ᶠ[𝓝 0] fun z =>
      (1 - z / 2) ^ (-a) * ₂F₁ (a / 2) (a / 2 + 1 / 2) (b + 1 / 2) ((z / (2 - z)) ^ 2) := by
  set a' := a / 2
  set b' := a / 2 + 1 / 2
  set c' := b + 1 / 2
  -- The third parameter `b + 1/2` of the right side is not a nonpositive integer either.
  have hc' : ∀ k : ℕ, (k : ℂ) ≠ -c' := fun k hk =>
    hb (2 * k + 1) (by push_cast; linear_combination 2 * hk)
  set p : ℂ → ℂ := fun z => (1 - 2⁻¹ * z) ^ (-a) with hp
  set g : ℂ → ℂ := fun z => p z * ₂F₁ a' b' c' ((z / (2 - z)) ^ 2) with hg
  have hφ (z : ℂ) (hz : 2 - z ≠ 0) : AnalyticAt ℂ (fun y : ℂ => (y / (2 - y)) ^ 2) z := by
    fun_prop (disch := assumption)
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 ∧ ‖(z / (2 - z)) ^ 2‖ < 1 := by
    have hc : ContinuousAt (fun y : ℂ => (y / (2 - y)) ^ 2) 0 :=
      (hφ 0 (by norm_num)).continuousAt
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos,
      hc.eventually (Metric.ball_mem_nhds _ one_pos)] with z hz hφz
    simp only [Metric.mem_ball, dist_zero_right, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hz hφz
    exact ⟨hz, hφz⟩
  have htwo (z : ℂ) (hz : ‖z‖ < 1) : 2 - z ≠ 0 := fun h => by
    norm_num [show z = 2 by linear_combination -h] at hz
  have hslit (z : ℂ) (hz : ‖z‖ < 1) : 1 - 2⁻¹ * z ∈ slitPlane :=
    one_sub_mem_slitPlane_of_norm_lt_one (by rw [norm_mul]; norm_num; linarith)
  have hpa (z : ℂ) (hz : ‖z‖ < 1) : AnalyticAt ℂ p z :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const (hslit z hz)
  have hg0 : AnalyticAt ℂ g 0 :=
    (hpa 0 (by simp)).mul <| AnalyticAt.comp_of_eq
      (analyticOnNhd_ordinaryHypergeometric ℂ a' b' c' 0 (by simp)) (hφ 0 (by norm_num))
      (by simp)
  have hode : ∀ᶠ z in 𝓝 0, z * (1 - z) * deriv (deriv g) z +
      (2 * b - (a + b + 1) * z) * deriv g z - a * b * g z = 0 := by
    filter_upwards [hball] with z ⟨hz₁, hz⟩
    have h2 := htwo z hz₁
    have hF := ordinaryHypergeometric_gaussEquation_of_norm_lt_one a' b' c' hc' hz
    have h := gaussOperator_mul_comp (a := a') (b := b') (c := c') (A := a) (B := b) (C := 2 * b)
      (hpa z hz₁) (hφ z h2) hz
    obtain ⟨hp₀, hp₁, hp₂⟩ := one_sub_mul_cpow_derivs (μ := -a) (hslit z hz₁)
    rw [hg, h, hp₁, hp₂]
    simp only [hp]
    rw [hp₀, deriv_deriv_div_two_sub_sq h2, (hasDerivAt_div_two_sub_sq h2).deriv]
    -- The equation of `F` at `w = (z/(2 − z))²`, times `z (1 − z/2)^{−a−2}`.
    field_simp at hF ⊢
    linear_combination 4 * z * ((2 - z) / 2) ^ (-a - 2) * hF
  have key := hg0.eventuallyEq_mul_ordinaryHypergeometric_of_gaussEquation hb hode
  refine ((key.trans (Filter.Eventually.of_forall fun z => ?_)).symm.trans
    (Filter.Eventually.of_forall fun z => ?_))
  · simp [hg, hp]
  · simp only [hg, hp]
    rw [show (1 : ℂ) - 2⁻¹ * z = 1 - z / 2 by ring]

end TauCeti
