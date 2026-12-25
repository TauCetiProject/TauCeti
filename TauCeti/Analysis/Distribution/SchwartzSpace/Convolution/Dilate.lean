/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.NormalizedDilation
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Convolution.Basic

/-!
# Convolutions with the dilates of a Schwartz function

For a Schwartz function `φ` on a finite-dimensional real normed space `E` of
dimension `n` and `c ≠ 0`, let `φ_c x = |c ^ n| φ (c x)`. These are the scale-uniform kernel
estimates used for Littlewood–Paley and paraproduct operators: the value at points where the
function is locally constant, a uniform `L^∞` bound, and decay against mean-zero functions.
This file evaluates and bounds the
convolutions `φ_c ⋆ g` of `φ_c` with a function `g`, taken with respect to an additive Haar
measure `μ`: it locates the support of `φ_c ⋆ g`, computes `φ_c ⋆ f` at a point where `f` is
constant, bounds `φ_c ⋆ f` uniformly in the scale, and bounds the decay
`‖φ_c ⋆ g‖ ≤ C |c| ^ (n + 1)` when `∫ g = 0`.

* `SchwartzMap.support_convolution_abs_pow_finrank_smul_dilate_subset`: if `φ` and `g` have
  support in `ball 0 R` and `ball 0 ρ`, and `c ≠ 0`, then `φ_c ⋆ g` has its support in
  `ball 0 (|c|⁻¹ * R + ρ)`.
* `SchwartzMap.convolution_abs_pow_finrank_smul_dilate_apply_of_eq`: if `F` is complete, `φ` has
  support in `ball 0 R`, `c ≠ 0` and `f = a` on `ball x (|c|⁻¹ * R)`, then
  `(φ_c ⋆ f) x = (∫ φ ∂μ) • a`.
* `SchwartzMap.norm_convolution_abs_pow_finrank_smul_dilate_le`: if `‖f‖ ≤ M` almost everywhere,
  then `‖(φ_c ⋆ f) x‖ ≤ (∫ ‖φ‖ ∂μ) * M` for every `c ≠ 0` and `x`.
* `SchwartzMap.norm_convolution_abs_pow_finrank_smul_dilate_le_seminorm_mul_pow`: if `g` and
  `t ↦ ‖t‖ ‖g t‖` are integrable and `∫ g ∂μ = 0`, then
  `‖(φ_c ⋆ g) x‖ ≤ seminorm ℝ 0 1 φ * (∫ t, ‖t‖ * ‖g t‖ ∂μ) * |c| ^ (n + 1)`
  for every `c ≠ 0` and `x`. The bound is small as `c → 0`, that is, when the kernel `φ_c`
  is spread over a scale `|c|⁻¹ → ∞`.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module
open scoped Convolution SchwartzMap

namespace SchwartzMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- If `φ` has support in `ball 0 R` and `g` in `ball 0 ρ`, the convolution of
`x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, with `g` has its support in `ball 0 (|c|⁻¹ * R + ρ)`. -/
theorem support_convolution_abs_pow_finrank_smul_dilate_subset {φ : 𝓢(E, 𝕜)} {g : E → F} {R ρ : ℝ}
    (hφ : Function.support φ ⊆ ball 0 R) (hg : Function.support g ⊆ ball 0 ρ) {c : ℝ}
    (hc : c ≠ 0) :
    Function.support (⇑(|c ^ finrank ℝ E| • φ.dilate hc) ⋆[lsmul 𝕜 𝕜, μ] g) ⊆
      ball 0 (|c|⁻¹ * R + ρ) :=
  support_convolution_subset_ball _ (support_abs_pow_finrank_smul_dilate_subset hφ hc) hg

/-- If `φ` has support in `ball 0 R` and `f` is the constant `a` on `ball x (|c|⁻¹ * R)`,
`c ≠ 0`, then the convolution of `y ↦ |c ^ dim E| φ (c y)` with `f` has the value
`(∫ φ ∂μ) • a` at `x`. -/
theorem convolution_abs_pow_finrank_smul_dilate_apply_of_eq [CompleteSpace F] {φ : 𝓢(E, 𝕜)} {R : ℝ}
    (hφ : Function.support φ ⊆ ball 0 R) {c : ℝ} (hc : c ≠ 0) {f : E → F} {x : E} {a : F}
    (hf : ∀ y ∈ ball x (|c|⁻¹ * R), f y = a) :
    (⇑(|c ^ finrank ℝ E| • φ.dilate hc) ⋆[lsmul 𝕜 𝕜, μ] f) x = (∫ y, φ y ∂μ) • a := by
  rcases le_or_gt R 0 with hR | hR
  · have hφ0 : φ = 0 := by
      ext y
      by_contra hy
      rw [FunLike.coe_zero, Pi.zero_apply] at hy
      have hy' := mem_ball_zero_iff.1 (hφ (Function.mem_support.2 hy))
      linarith [norm_nonneg y]
    rw [hφ0]
    have hz : ⇑(|c ^ finrank ℝ E| • (0 : 𝓢(E, 𝕜)).dilate hc) = 0 := by
      ext y
      simp
    rw [hz, zero_convolution]
    simp
  · have hrad : 0 < |c|⁻¹ * R := mul_pos (inv_pos.2 (abs_pos.2 hc)) hR
    rw [convolution_eq_right' _ (support_abs_pow_finrank_smul_dilate_subset hφ hc)
      fun y hy ↦ (hf y hy).trans (hf x (mem_ball_self hrad)).symm]
    simp_rw [lsmul_apply, hf x (mem_ball_self hrad), integral_smul_const,
      integral_abs_pow_finrank_smul_dilate φ hc]

/-- If `‖f‖ ≤ M` almost everywhere, the convolutions of `f` with the dilates
`x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, are at most `(∫ ‖φ‖ ∂μ) * M` in norm. -/
theorem norm_convolution_abs_pow_finrank_smul_dilate_le (φ : 𝓢(E, 𝕜)) {c : ℝ} (hc : c ≠ 0)
    {f : E → F} {M : ℝ} (hM : ∀ᵐ y ∂μ, ‖f y‖ ≤ M) (x : E) :
    ‖(⇑(|c ^ finrank ℝ E| • φ.dilate hc) ⋆[lsmul 𝕜 𝕜, μ] f) x‖ ≤ (∫ y, ‖φ y‖ ∂μ) * M :=
  (norm_convolution_lsmul_le_integral_norm_mul_of_ae_norm_le
    (|c ^ finrank ℝ E| • φ.dilate hc).integrable hM x).trans_eq
    (by
      congr 1
      exact integral_norm_abs_pow_finrank_smul_dilate φ hc)

/-- **Convolutions of a function of integral zero, small as `c → 0`.** Let `g` and
`t ↦ ‖t‖ ‖g t‖` be integrable, and let `∫ g ∂μ = 0`. Then the convolutions of `g` with the
dilates `x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, are at most
`seminorm ℝ 0 1 φ * (∫ t, ‖t‖ * ‖g t‖ ∂μ) * |c| ^ (dim E + 1)` in norm. The bound tends to `0`
as `c → 0`, that is, when the kernel `φ_c` is spread over a scale `|c|⁻¹ → ∞`. -/
theorem norm_convolution_abs_pow_finrank_smul_dilate_le_seminorm_mul_pow (φ : 𝓢(E, 𝕜))
    {g : E → F} (hg : Integrable g μ) (hg1 : Integrable (fun t ↦ ‖t‖ * ‖g t‖) μ)
    (hg0 : ∫ x, g x ∂μ = 0) {c : ℝ} (hc : c ≠ 0) (x : E) :
    ‖(⇑(|c ^ finrank ℝ E| • φ.dilate hc) ⋆[lsmul 𝕜 𝕜, μ] g) x‖ ≤
      SchwartzMap.seminorm ℝ 0 1 φ * (∫ t, ‖t‖ * ‖g t‖ ∂μ) * |c| ^ (finrank ℝ E + 1) := by
  set Λ := SchwartzMap.seminorm ℝ 0 1 φ
  have hΛ (u v : E) : ‖φ u - φ v‖ ≤ Λ * ‖u - v‖ := by
    simpa only [norm_sub_rev] using φ.norm_sub_le_seminorm_mul_norm ℝ (x := u) (y := v)
  have hle (t : E) : ‖(|c ^ finrank ℝ E| • φ.dilate hc) (x - t) -
      (|c ^ finrank ℝ E| • φ.dilate hc) x‖ ≤ Λ * |c| ^ (finrank ℝ E + 1) * ‖t‖ := by
    simp only [smul_apply, dilate_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_abs,
      abs_pow]
    calc
      |c| ^ finrank ℝ E * ‖φ (c • (x - t)) - φ (c • x)‖
          ≤ |c| ^ finrank ℝ E * (Λ * ‖c • (x - t) - c • x‖) := by
            gcongr
            exact hΛ _ _
      _ = Λ * |c| ^ (finrank ℝ E + 1) * ‖t‖ := by
            rw [← smul_sub, sub_sub_cancel_left, norm_smul, norm_neg, Real.norm_eq_abs]
            ring
  refine (norm_convolution_lsmul_le_mul_integral_norm_mul_norm_of_integral_eq_zero
    (K := ⇑(|c ^ finrank ℝ E| • φ.dilate hc))
    hg hg1 hg0 x hle).trans_eq ?_
  ring

end SchwartzMap
