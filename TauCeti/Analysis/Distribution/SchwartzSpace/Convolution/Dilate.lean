/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.NormalizedDilation
public import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.Integral

/-!
# Convolutions with the dilates of a Schwartz function

For a Schwartz function `φ` on a finite-dimensional real normed space `E` of dimension `n` and
`c ≠ 0`, let `φ_c x = |c ^ n| φ (c x)`. This file evaluates and bounds the convolutions `φ_c ⋆ g`
with respect to an additive Haar measure `μ`: their support, their value at `x` when `φ` is
supported in `ball 0 R` and `g` is constant on `ball x (|c|⁻¹ * R)`, a bound uniform in the scale
`c` for essentially bounded `g`, and the decay `C |c| ^ (n + 1)` for integrable `g` with integral
zero and finite first moment. They are the kernel estimates for Littlewood–Paley and paraproduct
operators.

* `SchwartzMap.support_convolution_abs_pow_finrank_smul_dilate_subset`: if `φ` and `g` have
  support in `ball 0 R` and `ball 0 ρ`, and `c ≠ 0`, then `φ_c ⋆ g` has its support in
  `ball 0 (|c|⁻¹ * R + ρ)`, and
  `SchwartzMap.tsupport_convolution_abs_pow_finrank_smul_dilate_subset`: its topological support is
  in the closed ball.
* `SchwartzMap.tsupport_schwartzMap_convolution_abs_pow_finrank_smul_dilate_subset`: the same for
  `SchwartzMap.convolution` of Schwartz functions, and
  `SchwartzMap.tsupport_schwartzMap_convolution_abs_pow_finrank_smul_dilate_subset_of_pos`: the same
  for topological supports in open balls and `c > 0`.
* `SchwartzMap.convolution_abs_pow_finrank_smul_dilate_apply_of_eq`: if `F` is complete, `φ` has
  support in `ball 0 R`, `c ≠ 0` and `f = a` on `ball x (|c|⁻¹ * R)`, then
  `(φ_c ⋆ f) x = (∫ φ ∂μ) • a`.
* `SchwartzMap.norm_convolution_abs_pow_finrank_smul_dilate_le`: if `‖f‖ ≤ M` almost everywhere,
  then `‖(φ_c ⋆ f) x‖ ≤ (∫ ‖φ‖ ∂μ) * M` for every `c ≠ 0` and `x`.
* `SchwartzMap.norm_convolution_abs_pow_finrank_smul_dilate_le_seminorm_mul_pow`: if `g` and
  `t ↦ ‖t‖ ‖g t‖` are integrable and `∫ g ∂μ = 0`, then
  `‖(φ_c ⋆ g) x‖ ≤ seminorm ℝ 0 1 φ * (∫ t, ‖t‖ * ‖g t‖ ∂μ) * |c| ^ (n + 1)`
  for every `c ≠ 0` and `x`. The bound is small as `c → 0`, that is, when the kernel `φ_c`
  is spread over a scale `|c|⁻¹ → ∞`. For the convolution `SchwartzMap.convolution` of Schwartz
  functions the constant is not written out:
  `SchwartzMap.exists_norm_schwartzMap_convolution_abs_pow_finrank_smul_dilate_le_mul_pow`.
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

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- If `φ` has support in `ball 0 R` and `g` in `ball 0 ρ`, the convolution of
`x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, with `g` has its topological support in
`closedBall 0 (|c|⁻¹ * R + ρ)`. -/
theorem tsupport_convolution_abs_pow_finrank_smul_dilate_subset {φ : 𝓢(E, 𝕜)} {g : E → F}
    {R ρ : ℝ} (hφ : Function.support φ ⊆ ball 0 R) (hg : Function.support g ⊆ ball 0 ρ) {c : ℝ}
    (hc : c ≠ 0) :
    tsupport (⇑(|c ^ finrank ℝ E| • φ.dilate hc) ⋆[lsmul 𝕜 𝕜, μ] g) ⊆
      closedBall 0 (|c|⁻¹ * R + ρ) :=
  (closure_mono (support_convolution_abs_pow_finrank_smul_dilate_subset hφ hg hc)).trans
    closure_ball_subset_closedBall

/-- If the Schwartz functions `φ` and `g` have support in `ball 0 R` and in `ball 0 ρ`, the Schwartz
function that is the convolution of `x ↦ |c ^ dim V| φ (c x)`, `c ≠ 0`, with `g` has its
topological support in `closedBall 0 (|c|⁻¹ * R + ρ)`. -/
theorem tsupport_schwartzMap_convolution_abs_pow_finrank_smul_dilate_subset {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W] {φ : 𝓢(V, ℂ)} {g : 𝓢(V, W)}
    {R ρ : ℝ} (hφ : Function.support φ ⊆ ball 0 R) (hg : Function.support g ⊆ ball 0 ρ) {c : ℝ}
    (hc : c ≠ 0) :
    tsupport (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • φ.dilate hc) g) ⊆
      closedBall 0 (|c|⁻¹ * R + ρ) := by
  by_cases hW : CompleteSpace W
  swap
  · rw [convolution_eq_zero_of_not_completeSpace_target _ hW,
      tsupport_eq_empty_iff.2 FunLike.coe_zero]
    exact Set.empty_subset _
  rw [coe_convolution]
  exact tsupport_convolution_abs_pow_finrank_smul_dilate_subset hφ hg hc

/-- If the Schwartz functions `φ` and `g` have topological support in `ball 0 R` and in `ball 0 ρ`,
the Schwartz function that is the convolution of `x ↦ |c ^ dim V| φ (c x)`, `c > 0`, with `g` has
its topological support in `closedBall 0 (c⁻¹ * R + ρ)`. -/
theorem tsupport_schwartzMap_convolution_abs_pow_finrank_smul_dilate_subset_of_pos {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W] {φ : 𝓢(V, ℂ)} {g : 𝓢(V, W)}
    {R ρ : ℝ} (hφ : tsupport φ ⊆ ball 0 R) (hg : tsupport g ⊆ ball 0 ρ) {c : ℝ} (hc : 0 < c) :
    tsupport (convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • φ.dilate hc.ne') g) ⊆
      closedBall 0 (c⁻¹ * R + ρ) := by
  simpa only [abs_of_pos hc] using
    tsupport_schwartzMap_convolution_abs_pow_finrank_smul_dilate_subset
      ((subset_tsupport φ).trans hφ) ((subset_tsupport g).trans hg) hc.ne'

/-- If `φ` has support in `ball 0 R` and `f` is the constant `a` on `ball x (|c|⁻¹ * R)`,
`c ≠ 0`, then the convolution of `y ↦ |c ^ dim E| φ (c y)` with `f` has the value
`(∫ φ ∂μ) • a` at `x`. -/
theorem convolution_abs_pow_finrank_smul_dilate_apply_of_eq [CompleteSpace F] {φ : 𝓢(E, 𝕜)} {R : ℝ}
    (hφ : Function.support φ ⊆ ball 0 R) {c : ℝ} (hc : c ≠ 0) {f : E → F} {x : E} {a : F}
    (hf : ∀ y ∈ ball x (|c|⁻¹ * R), f y = a) :
    (⇑(|c ^ finrank ℝ E| • φ.dilate hc) ⋆[lsmul 𝕜 𝕜, μ] f) x = (∫ y, φ y ∂μ) • a := by
  rcases le_or_gt R 0 with hR | hR
  · have hφ0 : ⇑φ = 0 := Function.support_eq_empty_iff.1 <|
      Set.subset_empty_iff.1 (hφ.trans_eq (ball_eq_empty.2 hR))
    simp [convolution_def, hφ0]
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
  have hle (t : E) : ‖(|c ^ finrank ℝ E| • φ.dilate hc) (x - t) -
      (|c ^ finrank ℝ E| • φ.dilate hc) x‖ ≤ Λ * |c| ^ (finrank ℝ E + 1) * ‖t‖ := by
    simp only [smul_apply, dilate_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_abs,
      abs_pow]
    calc
      |c| ^ finrank ℝ E * ‖φ (c • (x - t)) - φ (c • x)‖
          ≤ |c| ^ finrank ℝ E * (Λ * ‖c • (x - t) - c • x‖) := by
            gcongr
            exact φ.norm_sub_le_seminorm_mul_norm ℝ
      _ = Λ * |c| ^ (finrank ℝ E + 1) * ‖t‖ := by
            rw [← smul_sub, sub_sub_cancel_left, norm_smul, norm_neg, Real.norm_eq_abs]
            ring
  refine (norm_convolution_lsmul_le_mul_integral_norm_mul_norm_of_integral_eq_zero
    (K := ⇑(|c ^ finrank ℝ E| • φ.dilate hc))
    hg hg1 hg0 x (.of_forall hle)).trans_eq ?_
  ring

/-- **Decay of the low frequencies.** Let `φ` and `g` be Schwartz functions, `∫ g = 0`. The Schwartz
function that is the convolution of `x ↦ |c ^ dim V| φ (c x)`, `c ≠ 0`, with `g` is at most
`C * |c| ^ (dim V + 1)` in norm, with one constant `C` for all `c`. -/
theorem exists_norm_schwartzMap_convolution_abs_pow_finrank_smul_dilate_le_mul_pow
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W] (φ : 𝓢(V, ℂ))
    {g : 𝓢(V, W)} (hg0 : ∫ x, g x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℝ} (hc : c ≠ 0) (x : V),
      ‖convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • φ.dilate hc) g x‖ ≤
        C * |c| ^ (finrank ℝ V + 1) := by
  have hC : 0 ≤ SchwartzMap.seminorm ℝ 0 1 φ * ∫ y, ‖y‖ * ‖g y‖ :=
    mul_nonneg (apply_nonneg _ _) (integral_nonneg fun _ ↦ by positivity)
  refine ⟨_, hC, fun {c} hc x ↦ ?_⟩
  by_cases hW : CompleteSpace W
  · rw [coe_convolution]
    exact φ.norm_convolution_abs_pow_finrank_smul_dilate_le_seminorm_mul_pow g.integrable
      (by simpa only [pow_one] using g.integrable_pow_mul volume 1) hg0 hc x
  · have h0 : convolution (lsmul ℂ ℂ) (|c ^ finrank ℝ V| • φ.dilate hc) g x = 0 := by
      simp [convolution_eq_zero_of_not_completeSpace_target _ hW]
    rw [h0, norm_zero]
    exact mul_nonneg hC (by positivity)

end SchwartzMap
