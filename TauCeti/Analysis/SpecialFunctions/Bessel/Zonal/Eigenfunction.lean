/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Radial
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.ODE.DampedUniqueness

/-!
# The zonal Bessel functions as radial eigenfunctions

On a nonzero real inner product space `E` of finite dimension `n`, the radial eigenfunctions of
the Laplacian are the multiples of the zonal Bessel functions `x ↦ Ω_n(λ, ‖x‖)`
(`TauCeti.besselZonal`): a radial `C²` function `u : E → ℂ` with `Δ u = -λ² u` is
`u 0 * Ω_n(λ, ‖x‖)`.

It follows that the multiples of the zonal Bessel functions are the only continuous radial functions
`F` on `E` that every convolution with a smooth radial function of compact support multiplies by a
constant: such an `F` is itself a multiple of a convolution, hence smooth, and convolution with the
Laplacian of a radial function shows that `F` is an eigenfunction of `Δ`.

## Main results

* `TauCeti.eq_mul_besselZonal_of_ode`: regular solutions of the radial equation.
* `TauCeti.eq_mul_besselZonal_of_laplacian_eq`: radial eigenfunctions of the Laplacian.
* `TauCeti.exists_eq_mul_besselZonal_of_integral_smul_eq_mul`: radial eigenfunctions of convolution.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.3.2, p. 48.
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS 42, AMS, 1980,
  §16, pp. 55–57.
-/

public section

open ContinuousLinearMap InnerProductSpace Laplacian MeasureTheory Set
open scoped ContDiff Convolution RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- **Regular solutions of the radial equation.** For `n ≥ 1`, a `C²` function `f` with `f' 0 = 0`
and `f'' + ((n - 1) / r) f' = -λ² f` for `r > 0` is `f 0 * Ω_n(λ, r)` for `r ≥ 0`. -/
theorem eq_mul_besselZonal_of_ode {n : ℕ} (hn : 1 ≤ n) {lam : ℂ} {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hf0 : deriv f 0 = 0) (hode : ∀ r : ℝ, 0 < r →
      deriv (deriv f) r + ((n : ℂ) - 1) / r * deriv f r = -lam ^ 2 * f r) {r : ℝ} (hr : 0 ≤ r) :
    f r = f 0 * besselZonal n lam r := by
  have hΩ : ContDiff ℝ 2 (besselZonal n lam) := (contDiff_besselZonal n lam).of_le le_top
  -- The difference `w` solves the same equation and starts from rest at `0`.
  let w (r : ℝ) : ℂ := f r - f 0 * besselZonal n lam r
  have hw : ContDiff ℝ 2 w := hf.sub (contDiff_const.mul hΩ)
  have hw1 : ContDiff ℝ 1 (deriv w) := hw.deriv' (n := 1)
  have hdw (r : ℝ) : deriv w r = deriv f r - f 0 * deriv (besselZonal n lam) r := by
    rw [deriv_fun_sub (hf.differentiable two_ne_zero r)
      ((hΩ.differentiable two_ne_zero r).const_mul _), deriv_const_mul_field]
  have hddw (r : ℝ) : deriv (deriv w) r =
      deriv (deriv f) r - f 0 * deriv (deriv (besselZonal n lam)) r := by
    rw [funext hdw, deriv_fun_sub ((hf.deriv' (n := 1)).differentiable one_ne_zero r)
      (((hΩ.deriv' (n := 1)).differentiable one_ne_zero r).const_mul _), deriv_const_mul_field]
  have hwode (r : ℝ) (hr : 0 < r) :
      deriv (deriv w) r = -lam ^ 2 * w r - (((n : ℝ) - 1) / r) • deriv w r := by
    rw [hddw, hdw]
    simp only [w, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_one]
    linear_combination hode r hr - f 0 * besselZonal_ode n lam hr.ne'
  refine sub_eq_zero.1 (eq_zero_of_inner_deriv_le (w := w) (w' := deriv w) (w'' := deriv (deriv w))
    (K := ‖-lam ^ 2‖) hw.continuous.continuousOn hw1.continuous.continuousOn
    (fun r _ ↦ (hw.differentiable two_ne_zero r).hasDerivAt)
    (fun r _ ↦ (hw1.differentiable one_ne_zero r).hasDerivAt) (fun r hr ↦ ?_) ?_ ?_ hr)
  · -- The damping term has a sign.
    rw [hwode r hr, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← mul_assoc,
      ← norm_mul]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 ≤ ((n : ℝ) - 1) / r * ‖deriv w r‖ ^ 2 := by
      have := sub_nonneg.2 h1
      positivity
    linarith [real_inner_le_norm (-lam ^ 2 * w r) (deriv w r)]
  · simp [w, besselZonal_zero_right hn]
  · rw [hdw, hf0, deriv_besselZonal_zero, mul_zero, sub_zero]

/-- **Radial eigenfunctions of the Laplacian.** On a nonzero real inner product space of finite
dimension `n`, a radial `C²` function `u` with `Δ u = -λ² u` is `u 0 * Ω_n(λ, ‖x‖)`. -/
theorem eq_mul_besselZonal_of_laplacian_eq {u : E → ℂ} {lam : ℂ} (hu : ContDiff ℝ 2 u)
    (hrad : u.IsRadial) (hΔ : ∀ x, Δ u x = -lam ^ 2 * u x) (x : E) :
    u x = u 0 * besselZonal (Module.finrank ℝ E) lam ‖x‖ := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  -- The radial profile of `u`.
  let f (r : ℝ) : ℂ := u (r • e)
  have hfu (y : E) : f ‖y‖ = u y := hrad (by simp [norm_smul, he])
  have hf : ContDiff ℝ 2 f := hu.comp (contDiff_id.smul contDiff_const)
  have hf0 : deriv f 0 = 0 := by
    rw [← iteratedDeriv_one]
    refine iteratedDeriv_eq_zero_of_eventually_even (Filter.Eventually.of_forall fun r ↦ ?_)
      odd_one
    exact hrad (by simp [norm_smul])
  have h0 : f 0 = u 0 := by simp only [f, zero_smul]
  rw [← hfu x, ← h0]
  refine eq_mul_besselZonal_of_ode Module.finrank_pos hf hf0 (fun r hr ↦ ?_) (norm_nonneg x)
  have hre : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.le]
  have h1 := hΔ (r • e)
  rw [← funext hfu, (hf.contDiffAt).laplacian_comp_norm' (norm_ne_zero_iff.1 (hre.trans_ne hr.ne')),
    hre] at h1
  simpa only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_one, hre] using h1

section Convolution

variable [MeasurableSpace E] [BorelSpace E] {F : E → ℂ}

/-- **Radial eigenfunctions of convolution.** Let `F` be a continuous radial function on a nonzero
real inner product space of finite dimension `n`. If convolution with every smooth radial function
`g` of compact support multiplies `F` by a constant, then `F` is `F 0 * Ω_n(λ, ‖·‖)` for some
`λ ∈ ℂ`. -/
theorem exists_eq_mul_besselZonal_of_integral_smul_eq_mul (hF : Continuous F)
    (hrad : F.IsRadial)
    (hconv : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → g.IsRadial →
      ∃ c : ℂ, ∀ a, ∫ b, g b • F (a + b) = c * F a) :
    ∃ lam : ℂ, ∀ x, F x = F 0 * besselZonal (Module.finrank ℝ E) lam ‖x‖ := by
  by_cases hF0 : ∀ x, F x = 0
  · exact ⟨0, by simp [hF0]⟩
  push Not at hF0
  obtain ⟨x₀, hx₀⟩ := hF0
  have hflip {g : E → ℝ} (hg : g.IsRadial) (a : E) :
      (F ⋆[(lsmul ℝ ℝ).flip, volume] g) a = ∫ b, g b • F (a + b) := by
    rw [convolution_def, ← integral_add_left_eq_self _ a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
    simp [hg (norm_neg b)]
  obtain ⟨h, hsm, hhrad, hc, hS⟩ := Measure.exists_contDiff_radial_integral_smul_ne_zero volume
    (hF.comp (continuous_const_add x₀)) (by simpa using hx₀)
  have hsm2 : ContDiff ℝ 2 h := hsm.of_le (by simp)
  obtain ⟨c, hch⟩ := hconv h hsm hc hhrad
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hS (by simpa using hch x₀)
  have hcF : F ⋆[(lsmul ℝ ℝ).flip, volume] h = c • F := funext fun a ↦ by
    rw [hflip hhrad, hch, Pi.smul_apply, smul_eq_mul]
  -- `F` is a multiple of a convolution with a smooth function.
  have hFsm : ContDiff ℝ 2 F := by
    have h1 : ContDiff ℝ 2 (F ⋆[(lsmul ℝ ℝ).flip, volume] h) :=
      hc.contDiff_convolution_right _ hF.locallyIntegrable hsm2
    have h2 := h1.const_smul c⁻¹
    simpa only [hcF, Pi.smul_apply, inv_smul_smul₀ hc0] using h2
  -- The Laplacian of `h` is again radial, and the Laplacian commutes with the convolution.
  have hΔrad : (Δ h).IsRadial := fun x y hxy ↦ by
    obtain ⟨l, rfl⟩ : ∃ l : E ≃ₗᵢ[ℝ] E, l x = y :=
      ⟨(ℝ ∙ (x - y))ᗮ.reflection, Submodule.reflection_sub hxy⟩
    have hl : h ∘ l = h := funext fun z ↦ hhrad (l.norm_map z)
    have h1 := congrFun (laplacian_comp_linearIsometryEquiv_right l h) x
    rwa [hl] at h1
  obtain ⟨c', hc'⟩ := hconv (Δ h) (hsm.laplacian (by simp)) hc.laplacian hΔrad
  have hΔ (a : E) : c * Δ F a = c' * F a := by
    rw [← hc', ← hflip hΔrad, ← hc.laplacian_convolution_right _ hF.locallyIntegrable hsm2, hcF,
      laplacian_smul _ hFsm.contDiffAt, smul_eq_mul]
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq (-(c' / c)) two_pos
  refine ⟨lam, eq_mul_besselZonal_of_laplacian_eq hFsm hrad fun a ↦ ?_⟩
  rw [hlam, neg_neg, eq_comm, div_mul_eq_mul_div, div_eq_iff hc0, ← hΔ, mul_comm]

end Convolution

end TauCeti
