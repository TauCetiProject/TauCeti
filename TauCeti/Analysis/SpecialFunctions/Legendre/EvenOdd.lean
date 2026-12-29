/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
public import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Ferrers
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Contiguous
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Derivative.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Quadratic.Values
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
import TauCeti.Analysis.SpecialFunctions.Legendre.Wronskian

/-!
# The Ferrers function of the first kind at the origin and in even and odd components

The value and the derivative of the Ferrers function `ferrersP ν μ` at `0` are quotients of Gamma
values. The associated Legendre equation has the even solution
`(1 - z²)^{-μ/2} 𝐅(-ν/2 - μ/2, ν/2 - μ/2 + 1/2; 1/2; z²)` and the odd solution
`z (1 - z²)^{-μ/2} 𝐅(1/2 - ν/2 - μ/2, ν/2 - μ/2 + 1; 3/2; z²)` on the doubly cut plane
`D = {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane}`, for all complex `ν` and `μ`. Their Wronskian at
`0` is `(Γ(1/2) Γ(3/2))⁻¹ ≠ 0`, so they span the solutions, and the values at `0` give the
expansion of `ferrersP ν μ` on `D`, for all `ν` and `μ`. When `ν + μ` is not a negative integer,
the reflection formula of `Γ` turns it into
`ferrersP ν μ = cos((ν + μ)π/2) ferrersW₁ ν μ + sin((ν + μ)π/2) ferrersW₂ ν μ`.

The value at `0` is Bailey's value of the Gauss function at `1/2`. The derivative at `0` is
`(μ - ν - 1)` times the value at `0` for the degree `ν + 1`, by contiguous relations at `1/2`.

## Main results

* `Complex.regularizedGaussHypergeometric_self_one_sub_one_half`: Bailey's summation theorem for
  the regularized Gauss function, for all parameters.
* `Complex.ferrersP_zero`, `Complex.deriv_ferrersP_zero`: the value and the derivative of
  `ferrersP ν μ` at `0`.
* `Complex.legendreEquation_one_sub_sq_cpow_mul`: the associated Legendre equation for
  `(1 - z²)^{-μ/2} g(z)` in terms of an equation for `g`.
* `Complex.legendreEquation_even`, `Complex.legendreEquation_odd`: the even and the odd solution.
* `Complex.ferrersP_eq_even_add_odd`: the expansion of `ferrersP ν μ` in these, for all `ν`, `μ`.
* `Complex.ferrersP_eq_ferrersW`: the form with `ferrersW₁` and `ferrersW₂`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 5 §15.2, (15.10)–(15.12).
* N. N. Lebedev, *Special Functions and Their Applications*, §7.6, (7.6.6)–(7.6.10).
* NIST *Digital Library of Mathematical Functions*, 14.3.11, 14.5.1, 14.5.2, 15.4.30,
  <https://dlmf.nist.gov/14.5>.
* The Lean project DLMF (https://github.com/bjbraams/lean-DLMF, Apache 2.0),
  `DLMF/Legendre/Associated/QuadraticFerrers.lean`, proves 14.3.11 on `(-1, 1)` by a quadratic
  transformation (`ferrersP_w1_w2`, `ferrersP_even_odd`); the proof here is different.
-/

public section

open Filter Set
open scoped Real Topology

namespace Complex

local notation "𝐅" => regularizedGaussHypergeometric

/-! ### Values at the origin -/

/-- **Bailey's summation theorem** (DLMF 15.4.30) for the regularized Gauss function:
`𝐅(a, 1 - a; c; 1/2) = 2^{1-c} √π / (Γ((a + c)/2) Γ((c - a + 1)/2))` for all `a` and `c`. -/
theorem regularizedGaussHypergeometric_self_one_sub_one_half (a c : ℂ) :
    𝐅 a (1 - a) c (1 / 2) =
      2 ^ (1 - c) * √π * (Gamma ((a + c) / 2))⁻¹ * (Gamma ((c - a + 1) / 2))⁻¹ := by
  -- Both sides are entire in `c`, and they agree for `0 < re c`.
  have hl : Differentiable ℂ fun c ↦ 𝐅 a (1 - a) c (1 / 2) :=
    (differentiable_const a).regularizedGaussHypergeometric (differentiable_const (1 - a))
      differentiable_id (1 / 2)
  have hr : Differentiable ℂ fun c : ℂ ↦
      2 ^ (1 - c) * (√π : ℂ) * (Gamma ((a + c) / 2))⁻¹ * (Gamma ((c - a + 1) / 2))⁻¹ := by
    refine ((((differentiable_id.const_sub 1).const_cpow (Or.inl two_ne_zero)).mul_const _).mul
      (differentiable_one_div_Gamma.comp ?_)).mul (differentiable_one_div_Gamma.comp ?_) <;>
    fun_prop
  refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 1)
    (hl.differentiableOn.analyticOnNhd isOpen_univ)
    (hr.differentiableOn.analyticOnNhd isOpen_univ) ?_) c
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (0 : ℝ) < (1 : ℂ).re by simp)] with c hc
  have hc' := ne_neg_natCast_of_re_pos hc
  have h := ordinaryHypergeometric_self_one_sub_one_half (a := a) hc'
  rw [← gaussHypergeometric_eq_ordinaryHypergeometric _ _ hc' (by norm_num),
    gaussHypergeometric_def] at h
  refine mul_left_cancel₀ (Gamma_ne_zero hc') (h.trans ?_)
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- The value of the Ferrers function of the first kind at `0` (DLMF 14.5.1), for all `ν`, `μ`. -/
theorem ferrersP_zero (ν μ : ℂ) :
    ferrersP ν μ 0 = 2 ^ μ * √π * (Gamma (ν / 2 - μ / 2 + 1))⁻¹ *
      (Gamma (1 / 2 - ν / 2 - μ / 2))⁻¹ := by
  have h := regularizedGaussHypergeometric_self_one_sub_one_half (ν + 1) (1 - μ)
  rw [show 1 - (ν + 1) = -ν by ring, show 1 - (1 - μ) = μ by ring,
    show (ν + 1 + (1 - μ)) / 2 = ν / 2 - μ / 2 + 1 by ring,
    show (1 - μ - (ν + 1) + 1) / 2 = 1 / 2 - ν / 2 - μ / 2 by ring] at h
  simpa [ferrersP_def] using h

/-- A contiguous relation at `1/2`: for `a + b = 1`, the derivative of `𝐅(a, b; c; ·)` at `1/2` in
terms of the values of `𝐅(a, b; c; ·)` and `𝐅(a + 1, b - 1; c; ·)` there. -/
private theorem half_mul_deriv_regularizedGaussHypergeometric_one_half (a c : ℂ) :
    1 / 2 * (a * (1 - a) * 𝐅 (a + 1) (1 - a + 1) (c + 1) (1 / 2)) =
      (1 - c) * 𝐅 a (1 - a) c (1 / 2) + (c + a - 1) * 𝐅 (a + 1) (1 - a - 1) c (1 / 2) := by
  have h₁ := regularizedGaussHypergeometric_contiguous_a_sub_one (a + 1) (1 - a) c (1 / 2)
  have h₂ := regularizedGaussHypergeometric_contiguous_a_sub_one (1 - a) (a + 1) c (1 / 2)
  have h₃ := regularizedGaussHypergeometric_shift_a a (1 - a) c (1 / 2)
  rw [add_sub_cancel_right] at h₁
  rw [regularizedGaussHypergeometric_comm (1 - a + 1), regularizedGaussHypergeometric_comm (1 - a),
    regularizedGaussHypergeometric_comm (1 - a - 1)] at h₂
  linear_combination h₂ - h₁ + a * h₃

/-- The derivative of the Ferrers function at `0` is `(μ - ν - 1)` times the value at `0` for the
degree `ν + 1`. -/
theorem deriv_ferrersP_zero_eq_mul_ferrersP_add_one (ν μ : ℂ) :
    deriv (ferrersP ν μ) 0 = (μ - ν - 1) * ferrersP (ν + 1) μ 0 := by
  have hp := hasDerivAt_one_add_div_one_sub_cpow (μ / 2) (x := 0) (by simp) (by simp)
  have hF := (hasDerivAt_regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ)
    (z := (1 - 0) / 2) (one_sub_one_sub_div_two_mem_slitPlane_iff.2 (by simp))).comp (0 : ℂ)
      (((hasDerivAt_id' (0 : ℂ)).const_sub 1).div_const 2)
  have h := half_mul_deriv_regularizedGaussHypergeometric_one_half (ν + 1) (1 - μ)
  rw [show 1 - (ν + 1) = -ν by ring] at h
  rw [funext (ferrersP_def ν μ), ferrersP_def, neg_add']
  refine (hp.mul hF).deriv.trans ?_
  simp only [Function.comp_apply, sub_zero, add_zero, div_one, one_cpow, one_mul, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  linear_combination -h

/-- The derivative of the Ferrers function of the first kind at `0` (DLMF 14.5.2), for all
`ν`, `μ`. -/
theorem deriv_ferrersP_zero (ν μ : ℂ) :
    deriv (ferrersP ν μ) 0 = -(2 ^ (μ + 1) * √π * (Gamma (ν / 2 - μ / 2 + 1 / 2))⁻¹ *
      (Gamma (-ν / 2 - μ / 2))⁻¹) := by
  have h := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν / 2 - μ / 2 + 1 / 2)
  rw [deriv_ferrersP_zero_eq_mul_ferrersP_add_one, ferrersP_zero, h, cpow_add _ _ two_ne_zero,
    cpow_one, show (ν + 1) / 2 - μ / 2 + 1 = ν / 2 - μ / 2 + 1 / 2 + 1 by ring,
    show 1 / 2 - (ν + 1) / 2 - μ / 2 = -ν / 2 - μ / 2 by ring]
  ring

/-! ### The even and the odd solution of the associated Legendre equation -/

/-- Removal of the factor `(1 - z²)^{-μ/2}` from the associated Legendre equation. If `g` solves
`(1 - z²) g'' - 2 (1 - μ) z g' + (ν + μ) (ν - μ + 1) g = 0` at `z`, then `(1 - z²)^{-μ/2} g(z)`
solves the associated Legendre equation of degree `ν` and order `μ` at `z`. -/
theorem legendreEquation_one_sub_sq_cpow_mul {ν μ z : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z)
    (hz : 1 - z ^ 2 ∈ slitPlane)
    (h : (1 - z ^ 2) * deriv^[2] g z - 2 * (1 - μ) * z * deriv g z +
      (ν + μ) * (ν - μ + 1) * g z = 0) :
    let w : ℂ → ℂ := fun y ↦ (1 - y ^ 2) ^ (-μ / 2) * g y
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  intro w
  have hsq (y : ℂ) : HasDerivAt (fun y : ℂ ↦ 1 - y ^ 2) (-(2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_sub 1
  have hp {y : ℂ} (hy : 1 - y ^ 2 ∈ slitPlane) : HasDerivAt (fun y : ℂ ↦ (1 - y ^ 2) ^ (-μ / 2))
      ((1 - y ^ 2) ^ (-μ / 2) * (μ * y / (1 - y ^ 2))) y := by
    refine ((hsq y).cpow_const hy).congr_deriv ?_
    rw [cpow_sub _ _ (slitPlane_ne_zero hy), cpow_one]
    ring
  have hd {y : ℂ} (hy : 1 - y ^ 2 ∈ slitPlane) (hgy : AnalyticAt ℂ g y) : HasDerivAt w
      ((1 - y ^ 2) ^ (-μ / 2) * (deriv g y + μ * y / (1 - y ^ 2) * g y)) y :=
    ((hp hy).mul hgy.differentiableAt.hasDerivAt).congr_deriv (by ring)
  have hev : deriv w =ᶠ[𝓝 z] fun y ↦
      (1 - y ^ 2) ^ (-μ / 2) * (deriv g y + μ * y / (1 - y ^ 2) * g y) := by
    filter_upwards [(by fun_prop : ContinuousAt (fun y : ℂ ↦ 1 - y ^ 2) z).eventually_mem
      (isOpen_slitPlane.mem_nhds hz), hg.eventually_analyticAt] with y hy hgy
    exact (hd hy hgy).deriv
  have hz₀ := slitPlane_ne_zero hz
  have hq := ((hasDerivAt_id' z).const_mul μ).fun_div (hsq z) hz₀
  have hd₂ := (hp hz).fun_mul (hg.deriv.differentiableAt.hasDerivAt.fun_add
    (hq.fun_mul hg.differentiableAt.hasDerivAt))
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h ⊢
  rw [hev.deriv_eq, hd₂.deriv, hev.eq_of_nhds]
  have hg₂ : deriv (deriv g) z =
      (2 * (1 - μ) * z * deriv g z - (ν + μ) * (ν - μ + 1) * g z) / (1 - z ^ 2) := by
    rw [eq_div_iff hz₀]
    linear_combination h
  rw [hg₂]
  simp only [w]
  field_simp
  ring

/-- First and second derivative of `y ↦ u (y ^ 2)`. -/
private theorem deriv_comp_sq {u : ℂ → ℂ} {z : ℂ} (hu : AnalyticAt ℂ u (z ^ 2)) :
    deriv (fun y ↦ u (y ^ 2)) z = 2 * z * deriv u (z ^ 2) ∧
      deriv^[2] (fun y ↦ u (y ^ 2)) z =
        2 * deriv u (z ^ 2) + 4 * z ^ 2 * deriv (deriv u) (z ^ 2) := by
  have hsq (y : ℂ) : HasDerivAt (fun y : ℂ ↦ y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have hd {v : ℂ → ℂ} {y : ℂ} (hv : AnalyticAt ℂ v (y ^ 2)) :
      HasDerivAt (fun y ↦ v (y ^ 2)) (2 * y * deriv v (y ^ 2)) y :=
    (hv.differentiableAt.hasDerivAt.comp y (hsq y)).congr_deriv (mul_comm _ _)
  refine ⟨(hd hu).deriv, ?_⟩
  have hev : deriv (fun y ↦ u (y ^ 2)) =ᶠ[𝓝 z] fun y ↦ 2 * y * deriv u (y ^ 2) := by
    filter_upwards [(by fun_prop : ContinuousAt (fun y : ℂ ↦ y ^ 2) z).eventually
      hu.eventually_analyticAt] with y hy
    exact (hd hy).deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [hev.deriv_eq, (((hasDerivAt_id' z).const_mul 2).fun_mul (hd hu.deriv)).deriv]
  ring

/-- A function that vanishes on the real rays `z² ≥ 1` has derivative `0` there, since the points of
a ray are not isolated in it. -/
private theorem deriv_eq_zero_of_one_sub_sq_notMem_slitPlane {w : ℂ → ℂ}
    (hw : ∀ y, 1 - y ^ 2 ∉ slitPlane → w y = 0) {z : ℂ} (hz : 1 - z ^ 2 ∉ slitPlane) :
    deriv w z = 0 := by
  have hz₀ : z ≠ 0 := by rintro rfl; simp at hz
  have hlim : Tendsto (fun t : ℝ ↦ (t : ℂ) * z) (𝓝[>] 1) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * z) 1 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      simpa [mul_eq_right₀ hz₀] using ht.ne'
  refine deriv_zero_of_frequently_const (c := 0) (hlim.frequently (Eventually.frequently ?_))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  refine hw _ fun h ↦ hz ?_
  rw [mul_pow, ← ofReal_pow, mem_slitPlane_iff] at h
  rw [mem_slitPlane_iff]
  simp only [sub_re, one_re, re_ofReal_mul, sub_im, one_im, im_ofReal_mul, zero_sub, neg_ne_zero,
    mul_ne_zero_iff] at h ⊢
  refine h.imp (fun h ↦ ?_) And.right
  nlinarith [one_lt_pow₀ ht two_ne_zero]

/-- A function that vanishes on the real rays `z² ≥ 1` solves the associated Legendre equation
there. -/
private theorem legendreEquation_of_one_sub_sq_notMem_slitPlane (ν μ : ℂ) {w : ℂ → ℂ}
    (hw : ∀ y, 1 - y ^ 2 ∉ slitPlane → w y = 0) {z : ℂ} (hz : 1 - z ^ 2 ∉ slitPlane) :
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  have h₁ {y : ℂ} := deriv_eq_zero_of_one_sub_sq_notMem_slitPlane (z := y) hw
  have h₂ := deriv_eq_zero_of_one_sub_sq_notMem_slitPlane (w := deriv w) (fun _ ↦ h₁) hz
  simp [h₁ hz, h₂, hw z hz]

/-- The even solution `(1 - z²)^{-μ/2} 𝐅(-ν/2 - μ/2, ν/2 - μ/2 + 1/2; 1/2; z²)` of the associated
Legendre equation, for all `ν` and `μ`. Off the doubly cut plane the function has the junk value
`0`, and the equation holds trivially. -/
theorem legendreEquation_even (ν μ z : ℂ) :
    let w : ℂ → ℂ := fun y ↦
      (1 - y ^ 2) ^ (-μ / 2) * 𝐅 (-ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1 / 2) (1 / 2) (y ^ 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  by_cases hz : 1 - z ^ 2 ∈ slitPlane
  swap
  · exact legendreEquation_of_one_sub_sq_notMem_slitPlane ν μ (fun y hy ↦ by simp [hy]) hz
  have hu := analyticOnNhd_regularizedGaussHypergeometric (-ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1 / 2)
    (1 / 2) _ hz
  have h := regularizedGaussHypergeometric_hypergeometricEquation (-ν / 2 - μ / 2)
    (ν / 2 - μ / 2 + 1 / 2) (1 / 2) hz
  obtain ⟨h₁, h₂⟩ := deriv_comp_sq hu
  refine legendreEquation_one_sub_sq_cpow_mul
    (hu.comp_of_eq (f := fun y ↦ y ^ 2) (by fun_prop) rfl) hz ?_
  rw [h₁, h₂]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h
  linear_combination 4 * h

/-- The odd solution `z (1 - z²)^{-μ/2} 𝐅(1/2 - ν/2 - μ/2, ν/2 - μ/2 + 1; 3/2; z²)` of the
associated Legendre equation, for all `ν` and `μ`. Off the doubly cut plane the function has the
junk value `0`, and the equation holds trivially. -/
theorem legendreEquation_odd (ν μ z : ℂ) :
    let w : ℂ → ℂ := fun y ↦
      (1 - y ^ 2) ^ (-μ / 2) *
        (y * 𝐅 (1 / 2 - ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1) (3 / 2) (y ^ 2))
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * w z = 0 := by
  by_cases hz : 1 - z ^ 2 ∈ slitPlane
  swap
  · exact legendreEquation_of_one_sub_sq_notMem_slitPlane ν μ (fun y hy ↦ by simp [hy]) hz
  have hu := analyticOnNhd_regularizedGaussHypergeometric (1 / 2 - ν / 2 - μ / 2)
    (ν / 2 - μ / 2 + 1) (3 / 2) _ hz
  have h := regularizedGaussHypergeometric_hypergeometricEquation (1 / 2 - ν / 2 - μ / 2)
    (ν / 2 - μ / 2 + 1) (3 / 2) hz
  set u := 𝐅 (1 / 2 - ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1) (3 / 2)
  obtain ⟨h₁, h₂⟩ := deriv_comp_sq hu
  have hv : AnalyticAt ℂ (fun y ↦ u (y ^ 2)) z :=
    hu.comp_of_eq (f := fun y ↦ y ^ 2) (by fun_prop) rfl
  have hd {y : ℂ} (hy : AnalyticAt ℂ (fun y ↦ u (y ^ 2)) y) :=
    (hasDerivAt_id' y).fun_mul hy.differentiableAt.hasDerivAt
  have hev : deriv (fun y ↦ y * u (y ^ 2)) =ᶠ[𝓝 z] fun y ↦
      1 * u (y ^ 2) + y * deriv (fun y ↦ u (y ^ 2)) y :=
    hv.eventually_analyticAt.mono fun y hy ↦ (hd hy).deriv
  refine legendreEquation_one_sub_sq_cpow_mul (analyticAt_id.mul hv) hz ?_
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h h₂ ⊢
  rw [hev.deriv_eq, ((hv.differentiableAt.hasDerivAt.const_mul 1).fun_add
    ((hasDerivAt_id' z).fun_mul hv.deriv.differentiableAt.hasDerivAt)).deriv, hev.eq_of_nhds,
    h₁, h₂]
  linear_combination 4 * z * h

/-! ### The even–odd representation -/

/-- Holomorphy of `z ↦ 𝐅(a, b; c; z²)` on the doubly cut plane. -/
private theorem differentiableOn_regularizedGaussHypergeometric_sq (a b c : ℂ) :
    DifferentiableOn ℂ (fun y ↦ 𝐅 a b c (y ^ 2)) {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} :=
  fun y hy ↦ ((analyticOnNhd_regularizedGaussHypergeometric a b c _
    (one_sub_sq_mem_slitPlane_iff.2 hy)).differentiableAt.comp y
      (f := fun y ↦ y ^ 2) (differentiableAt_pow 2)).differentiableWithinAt

/-- The even function `(1 - z²)^{-μ/2} 𝐅(a, b; 1/2; z²)` and its initial values. -/
private theorem even_initial_values (μ a b : ℂ) :
    let f : ℂ → ℂ := fun y ↦ (1 - y ^ 2) ^ (-μ / 2) * 𝐅 a b (1 / 2) (y ^ 2)
    DifferentiableOn ℂ f {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} ∧ f 0 = (√π : ℂ)⁻¹ ∧
      deriv f 0 = 0 :=
  ⟨(differentiableOn_one_sub_sq_cpow (-μ / 2)).mul
      (differentiableOn_regularizedGaussHypergeometric_sq _ _ _),
    by simpa using Gamma_one_half_eq_sqrt, Function.Even.deriv_zero fun y ↦ by simp⟩

/-- The odd function `z (1 - z²)^{-μ/2} 𝐅(a, b; 3/2; z²)` and its initial values. -/
private theorem odd_initial_values (μ a b : ℂ) :
    let g : ℂ → ℂ := fun y ↦ (1 - y ^ 2) ^ (-μ / 2) * (y * 𝐅 a b (3 / 2) (y ^ 2))
    DifferentiableOn ℂ g {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} ∧ g 0 = 0 ∧
      deriv g 0 = 2 / √π := by
  have hpow := differentiableOn_one_sub_sq_cpow (-μ / 2)
  have hv := differentiableOn_regularizedGaussHypergeometric_sq a b (3 / 2)
  refine ⟨hpow.mul (differentiableOn_id.mul hv), by simp, ?_⟩
  have h0 := isOpen_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane.mem_nhds
    (show (0 : ℂ) ∈ {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} by simp)
  refine ((hpow.differentiableAt h0).hasDerivAt.mul
    ((hasDerivAt_id' 0).mul (hv.differentiableAt h0).hasDerivAt)).deriv.trans ?_
  simp [Gamma_three_halves]

/-- **The even–odd representation of the Ferrers function of the first kind**, for all complex `ν`
and `μ`: on the doubly cut plane, `ferrersP ν μ z` is `2^μ π (1 - z²)^{-μ/2}` times
`𝐅(-ν/2 - μ/2, ν/2 - μ/2 + 1/2; 1/2; z²) / (Γ(ν/2 - μ/2 + 1) Γ(1/2 - ν/2 - μ/2)) -
z 𝐅(1/2 - ν/2 - μ/2, ν/2 - μ/2 + 1; 3/2; z²) / (Γ(ν/2 - μ/2 + 1/2) Γ(-ν/2 - μ/2))`. If
`1 - z ∈ slitPlane` and `1 + z ∉ slitPlane`, both sides have the junk value `0`. -/
theorem ferrersP_eq_even_add_odd (ν μ : ℂ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) :
    ferrersP ν μ z = 2 ^ μ * π * (1 - z ^ 2) ^ (-μ / 2) *
      ((Gamma (ν / 2 - μ / 2 + 1))⁻¹ * (Gamma (1 / 2 - ν / 2 - μ / 2))⁻¹ *
          𝐅 (-ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1 / 2) (1 / 2) (z ^ 2) -
        (Gamma (ν / 2 - μ / 2 + 1 / 2))⁻¹ * (Gamma (-ν / 2 - μ / 2))⁻¹ *
          (z * 𝐅 (1 / 2 - ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1) (3 / 2) (z ^ 2))) := by
  by_cases hz₂ : 1 + z ∈ slitPlane
  swap
  · -- Both sides have the junk value `0`.
    simp [ferrersP_def, one_sub_one_sub_div_two_mem_slitPlane_iff.not.2 hz₂,
      (mt one_sub_sq_mem_slitPlane_iff.1 fun h ↦ hz₂ h.2 : 1 - z ^ 2 ∉ slitPlane)]
  set u := 𝐅 (-ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1 / 2) (1 / 2)
  set v := 𝐅 (1 / 2 - ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1) (3 / 2)
  set f : ℂ → ℂ := fun y ↦ (1 - y ^ 2) ^ (-μ / 2) * u (y ^ 2)
  set g : ℂ → ℂ := fun y ↦ (1 - y ^ 2) ^ (-μ / 2) * (y * v (y ^ 2))
  set D := {z : ℂ | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane}
  have hD : IsOpen D := isOpen_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane
  have h0 : (0 : ℂ) ∈ D := by simp [D]
  obtain ⟨hf, hf₀, hf₁⟩ : DifferentiableOn ℂ f D ∧ f 0 = (√π : ℂ)⁻¹ ∧ deriv f 0 = 0 :=
    even_initial_values μ _ _
  obtain ⟨hg, hg₀, hg₁⟩ : DifferentiableOn ℂ g D ∧ g 0 = 0 ∧ deriv g 0 = 2 / √π :=
    odd_initial_values μ _ _
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  -- `f` and `g` span the solutions, since their Wronskian at `0` is nonzero.
  obtain ⟨α, β, h⟩ := TauCeti.exists_eq_mul_add_mul_of_legendreEquation hD
    isConnected_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane.isPreconnected hf hg
    (analyticOnNhd_ferrersP ν μ).differentiableOn
    (fun y _ _ ↦ legendreEquation_even ν μ y)
    (fun y _ _ ↦ legendreEquation_odd ν μ y)
    (fun y hy _ ↦ ferrersP_legendreEquation ν μ hy.1 hy.2) h0 (by simp [hf₀, hf₁, hg₁, hπ])
  -- The coefficients follow from the value and the derivative at `0`.
  have hα := h 0 h0
  have hβ := (eventuallyEq_of_mem (hD.mem_nhds h0) h).deriv_eq
  have hf' := hf.differentiableAt (hD.mem_nhds h0)
  have hg' := hg.differentiableAt (hD.mem_nhds h0)
  rw [deriv_fun_add (hf'.const_mul α) (hg'.const_mul β), deriv_const_mul _ hf',
    deriv_const_mul _ hg', hf₁, hg₁, deriv_ferrersP_zero, cpow_add _ _ two_ne_zero, cpow_one] at hβ
  rw [hf₀, hg₀, ferrersP_zero] at hα
  have hsqrt : (√π : ℂ) * √π = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hα' : α = (α * (√π : ℂ)⁻¹ + β * 0) * √π := by field_simp; ring
  have hβ' : β = (α * 0 + β * (2 / √π)) * √π / 2 := by field_simp; ring
  rw [← hα] at hα'
  rw [← hβ] at hβ'
  rw [h z ⟨hz₁, hz₂⟩, hα', hβ', ← hsqrt]
  simp only [f, g]
  ring

/-- **The even–odd form of the Ferrers function of the first kind** (DLMF 14.3.11): on the doubly
cut plane, for `ν + μ` not a negative integer,
`ferrersP ν μ = cos((ν + μ)π/2) ferrersW₁ ν μ + sin((ν + μ)π/2) ferrersW₂ ν μ`. If
`1 - z ∈ slitPlane` and `1 + z ∉ slitPlane`, both sides have the junk value `0`. -/
theorem ferrersP_eq_ferrersW {ν μ : ℂ} (hνμ : ∀ n : ℕ, ν + μ ≠ -(n + 1)) {z : ℂ}
    (hz₁ : 1 - z ∈ slitPlane) :
    ferrersP ν μ z = cos ((ν + μ) * π / 2) * ferrersW₁ ν μ z +
      sin ((ν + μ) * π / 2) * ferrersW₂ ν μ z := by
  have h₁ := Gamma_mul_sin_pi_mul (s := ν / 2 + μ / 2 + 1 / 2)
    fun n hn ↦ hνμ (2 * n) (by push_cast; linear_combination 2 * hn)
  have h₂ := Gamma_mul_sin_pi_mul (s := ν / 2 + μ / 2 + 1)
    fun n hn ↦ hνμ (2 * n + 1) (by push_cast; linear_combination 2 * hn)
  rw [show (π : ℂ) * (ν / 2 + μ / 2 + 1 / 2) = (ν + μ) * π / 2 + π / 2 by ring,
    sin_add_pi_div_two, show 1 - (ν / 2 + μ / 2 + 1 / 2) = 1 / 2 - ν / 2 - μ / 2 by ring,
    div_eq_mul_inv (π : ℂ)] at h₁
  rw [show (π : ℂ) * (ν / 2 + μ / 2 + 1) = (ν + μ) * π / 2 + π by ring, sin_add_pi,
    show 1 - (ν / 2 + μ / 2 + 1) = -ν / 2 - μ / 2 by ring,
    div_eq_mul_inv (π : ℂ)] at h₂
  rw [ferrersP_eq_even_add_odd ν μ hz₁, ferrersW₁_def, ferrersW₂_def]
  linear_combination
    -(2 ^ μ * (1 - z ^ 2) ^ (-μ / 2) * (Gamma (ν / 2 - μ / 2 + 1))⁻¹ *
      𝐅 (-ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1 / 2) (1 / 2) (z ^ 2)) * h₁ +
    2 ^ μ * (1 - z ^ 2) ^ (-μ / 2) * (Gamma (ν / 2 - μ / 2 + 1 / 2))⁻¹ * z *
      𝐅 (1 / 2 - ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1) (3 / 2) (z ^ 2) * h₂

end Complex
