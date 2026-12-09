/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Topology.MetricSpace.LogLipschitz
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Rescale
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Log.PosLog

/-!
# Mollifying log-Lipschitz fields

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, and let
`f : E → F` be log-Lipschitz with constant `C` (`TauCeti.LogLipschitzWith`): at distances
`r ≤ 1`, `‖f x - f y‖ ≤ C ℓ(r)` with `ℓ(r) = r (1 + log⁺ r⁻¹)`. Mollifying `f` with a
`μ`-normalized bump `η` of radii `η.rIn` and `η.rOut = 2 η.rIn ≤ 1` gives a Lipschitz map with
constant `C K₁ (1 + log⁺ η.rIn⁻¹)`
(`TauCeti.lipschitzWith_normed_convolution_of_logLipschitzWith`). Here
`K₁ = ∫ ‖y‖ ‖D η₀ y‖ dμ(y)` is the first moment of the derivative of the reference bump `η₀` of
radii `1` and `2` (`TauCeti.mollifierMoment`); it bounds the first moment of the derivative of every
bump with `η.rOut = 2 η.rIn`, by scaling. The mollification is within `3 C √η.rOut` of `f`
(`TauCeti.dist_normed_convolution_le_of_logLipschitzWith`).

## Main declarations

* `TauCeti.mollifierMoment`: the first moment of the derivative of the reference bump.
* `TauCeti.lipschitzWith_normed_convolution_of_logLipschitzWith`: the Lipschitz constant of a
  mollified log-Lipschitz field.
* `TauCeti.dist_normed_convolution_le_of_logLipschitzWith`: the distance of a mollified
  log-Lipschitz field to the field.
-/

public section

noncomputable section

open ContinuousLinearMap Function MeasureTheory Metric Real
open scoped Convolution NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Bump

variable [HasContDiffBump E]

/-- A normalized bump is constant on the ball of its inner radius, so its derivative vanishes
there. -/
theorem _root_.ContDiffBump.fderiv_normed_eq_zero_of_norm_lt {μ : Measure E}
    (η : ContDiffBump (0 : E)) {y : E} (hy : ‖y‖ < η.rIn) : fderiv ℝ (η.normed μ) y = 0 := by
  have h : η.normed μ =ᶠ[𝓝 y] fun _ ↦ 1 / ∫ z, η z ∂μ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
    rw [ContDiffBump.normed_def, η.one_of_mem_closedBall (ball_subset_closedBall hz)]
  rw [h.fderiv_eq, fderiv_const_apply]

/-- The directional derivative `y ↦ ∂ᵥ η y` of a normalized bump is continuous. -/
theorem _root_.ContDiffBump.continuous_fderiv_normed_apply {μ : Measure E}
    (η : ContDiffBump (0 : E)) (v : E) : Continuous fun y ↦ fderiv ℝ (η.normed μ) y v :=
  (η.contDiff_normed (n := 1)).continuous_fderiv_apply_const one_ne_zero v

/-- The first moment `∫ ‖y‖ ‖D η₀ y‖ dμ(y)` of the derivative of the reference bump `η₀` of radii
`1` and `2`, normalized with respect to `μ`. It controls the Lipschitz constants of mollified
log-Lipschitz fields (`TauCeti.lipschitzWith_normed_convolution_of_logLipschitzWith`). -/
def mollifierMoment (μ : Measure E) : ℝ :=
  ∫ y, ‖y‖ * ‖fderiv ℝ ((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).normed μ) y‖ ∂μ

/-- The definition of `TauCeti.mollifierMoment`, as a rewriting rule. -/
theorem mollifierMoment_def (μ : Measure E) : mollifierMoment μ =
    ∫ y, ‖y‖ * ‖fderiv ℝ ((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).normed μ) y‖ ∂μ :=
  by rw [mollifierMoment]

theorem mollifierMoment_nonneg (μ : Measure E) : 0 ≤ mollifierMoment μ := by
  rw [mollifierMoment_def]
  exact integral_nonneg fun _ ↦ by positivity

end Bump

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [CompleteSpace F]

/-- **The first moment of the derivative of a mollifier.** Every normalized bump `η` with
`η.rOut = 2 η.rIn` satisfies `∫ ‖y‖ |∂ᵥ η y| dμ(y) ≤ K₁ ‖v‖`, `K₁ = mollifierMoment μ`. -/
theorem _root_.ContDiffBump.integral_norm_mul_norm_fderiv_normed_le (η : ContDiffBump (0 : E))
    (hη : η.rOut = 2 * η.rIn) (v : E) :
    ∫ y, ‖y‖ * ‖fderiv ℝ (η.normed μ) y v‖ ∂μ ≤ mollifierMoment μ * ‖v‖ := by
  let η₀ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hη₀in : η₀.rIn = 1 := rfl
  have hη₀out : η₀.rOut = 2 := rfl
  have hη₀ := η₀.contDiff_normed (μ := μ) (n := 1)
  have hc : Continuous fun y : E ↦ ‖y‖ * ‖fderiv ℝ (η₀.normed μ) y‖ :=
    continuous_norm.mul (hη₀.continuous_fderiv one_ne_zero).norm
  have hcs : HasCompactSupport fun y : E ↦ ‖y‖ * ‖fderiv ℝ (η₀.normed μ) y‖ :=
    ((η₀.hasCompactSupport_normed.fderiv ℝ).norm).mul_left
  -- Directional first moments, as lower integrals, agree for `η` and `η₀`.
  have hlin := ContDiffBump.lintegral_eNorm_mul_eNorm_fderiv_normed_apply_eq (μ := μ) η η₀
    (by rw [hη, hη₀in, hη₀out]; field_simp [η.rIn_pos.ne']) v
  have hconv (φ : ContDiffBump (0 : E)) : ∫ y, ‖y‖ * ‖fderiv ℝ (φ.normed μ) y v‖ ∂μ =
      (∫⁻ y, ‖y‖ₑ * ‖fderiv ℝ (φ.normed μ) y v‖ₑ ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (f := fun y ↦ ‖y‖ * ‖fderiv ℝ (φ.normed μ) y v‖)
      (ae_of_all _ fun y ↦ mul_nonneg (norm_nonneg y) (norm_nonneg _))
      (continuous_norm.mul (φ.continuous_fderiv_normed_apply v).norm).aestronglyMeasurable]
    congr 1; refine lintegral_congr fun y ↦ ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [hconv η, hlin, ← hconv η₀, mollifierMoment_def, ← integral_mul_const]
  exact integral_mono ((continuous_norm.mul (η₀.continuous_fderiv_normed_apply v).norm
    ).integrable_of_hasCompactSupport (η₀.hasCompactSupport_normed.fderiv_apply ℝ v).norm.mul_left)
    ((hc.integrable_of_hasCompactSupport hcs).mul_const _) fun y ↦ by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)

/-- The directional derivative of a mollification:
`∂ᵥ (η ⋆ f) x = ∫ ∂ᵥη(y) (f (x - y) - f x) dμ(y)`. -/
theorem fderiv_normed_convolution_apply_eq_integral {f : E → F} (hf : Continuous f)
    (η : ContDiffBump (0 : E)) (x v : E) :
    fderiv ℝ (η.normed μ ⋆[lsmul ℝ ℝ, μ] f) x v =
      ∫ y, fderiv ℝ (η.normed μ) y v • (f (x - y) - f x) ∂μ := by
  set η' := η.normed μ
  have hη1 : ContDiff ℝ 1 η' := η.contDiff_normed
  have hηc : HasCompactSupport η' := η.hasCompactSupport_normed
  set D : E → ℝ := fun y ↦ fderiv ℝ η' y v
  have hDc : Continuous D := η.continuous_fderiv_normed_apply v
  have hDs : HasCompactSupport D := hηc.fderiv_apply ℝ v
  have hzero : ∫ y, D y • f x ∂μ = 0 := by
    rw [integral_smul_const, integral_fderiv_apply_eq_zero_of_hasCompactSupport hη1 hηc v,
      zero_smul]
  have hex : Integrable (fun y ↦ D y • f (x - y)) μ := by
    simpa [convolution_def] using
      (hDs.convolutionExists_left (lsmul ℝ ℝ) hDc (hf.locallyIntegrable (μ := μ))
        x).integrable
  have hex' : Integrable (fun y ↦ D y • f x) μ :=
    (hDc.integrable_of_hasCompactSupport hDs).smul_const _
  rw [hηc.fderiv_convolution_left_apply (lsmul ℝ ℝ) hη1 (hf.locallyIntegrable (μ := μ)) x v,
    convolution_def]
  simp only [lsmul_apply, smul_sub]
  rw [integral_sub hex hex', hzero, sub_zero]

/-- **Mollifying a log-Lipschitz field gives a Lipschitz field.** If `f` is `C`-log-Lipschitz,
then for every normalized bump `η` with `η.rOut = 2 η.rIn ≤ 1` the mollification `η ⋆ f` is
Lipschitz with constant `C K₁ (1 + log⁺ η.rIn⁻¹)`, `K₁ = mollifierMoment μ`. -/
theorem lipschitzWith_normed_convolution_of_logLipschitzWith {f : E → F} {C : ℝ≥0}
    (hf : LogLipschitzWith C f) (η : ContDiffBump (0 : E)) (hη : η.rOut = 2 * η.rIn)
    (hη₁ : η.rOut ≤ 1) :
    LipschitzWith (C * mollifierMoment μ * (1 + log⁺ η.rIn⁻¹)).toNNReal
      (η.normed μ ⋆[lsmul ℝ ℝ, μ] f) := by
  set K₁ := mollifierMoment μ
  have hK₁ : 0 ≤ K₁ := mollifierMoment_nonneg μ
  set L := C * K₁ * (1 + log⁺ η.rIn⁻¹)
  have hL : 0 ≤ L := by have := posLog_nonneg (x := η.rIn⁻¹); positivity
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((η.contDiff_normed_convolution hf.continuous.locallyIntegrable (n := 1)).differentiable
      one_ne_zero) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL]
  refine opNorm_le_bound _ hL fun v ↦ ?_
  set D : E → ℝ := fun y ↦ fderiv ℝ (η.normed μ) y v
  have hDc : Continuous D := η.continuous_fderiv_normed_apply v
  have hDs : HasCompactSupport D := η.hasCompactSupport_normed.fderiv_apply ℝ v
  rw [fderiv_normed_convolution_apply_eq_integral hf.continuous η x v]
  -- Pointwise, `|D y| ‖f (x - y) - f x‖ ≤ C (1 + log⁺ rIn⁻¹) ‖y‖ |D y|`, as `D` vanishes
  -- on the inner ball and outside the outer ball.
  have hpt (y : E) : ‖D y • (f (x - y) - f x)‖ ≤
      C * (1 + log⁺ η.rIn⁻¹) * (‖y‖ * ‖D y‖) := by
    rw [norm_smul]
    by_cases hy : ‖y‖ < η.rIn ∨ 1 < ‖y‖
    · have h0 : D y = 0 := by
        rcases hy with hy | hy
        · simp only [D, η.fderiv_normed_eq_zero_of_norm_lt hy, zero_apply]
        · simp only [D, fderiv_of_notMem_tsupport ℝ (f := η.normed μ) (x := y) (by
            rw [η.tsupport_normed_eq, mem_closedBall_zero_iff, not_le]; linarith), zero_apply]
      simp [h0]
    push Not at hy
    have hlog : log⁺ (‖y‖)⁻¹ ≤ log⁺ η.rIn⁻¹ :=
      posLog_le_posLog (by have := inv_nonneg.2 (norm_nonneg y); linarith)
        (inv_anti₀ η.rIn_pos hy.1)
    have hd := hf.dist_le_mul_one_add_posLog_inv (x := x - y) (y := x)
      (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.2)
    rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg] at hd
    calc ‖D y‖ * ‖f (x - y) - f x‖ ≤ ‖D y‖ * (C * (‖y‖ * (1 + log⁺ (‖y‖)⁻¹))) :=
          mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ ≤ ‖D y‖ * (C * (‖y‖ * (1 + log⁺ η.rIn⁻¹))) := by gcongr
      _ = C * (1 + log⁺ η.rIn⁻¹) * (‖y‖ * ‖D y‖) := by ring
  calc ‖∫ y, D y • (f (x - y) - f x) ∂μ‖ ≤
        ∫ y, C * (1 + log⁺ η.rIn⁻¹) * (‖y‖ * ‖D y‖) ∂μ :=
        norm_integral_le_of_norm_le
          (((continuous_norm.mul hDc.norm).integrable_of_hasCompactSupport
            hDs.norm.mul_left).const_mul _) (ae_of_all _ hpt)
    _ = C * (1 + log⁺ η.rIn⁻¹) * ∫ y, ‖y‖ * ‖D y‖ ∂μ := integral_const_mul _ _
    _ ≤ C * (1 + log⁺ η.rIn⁻¹) * (K₁ * ‖v‖) := by
        have := posLog_nonneg (x := η.rIn⁻¹)
        exact mul_le_mul_of_nonneg_left (η.integral_norm_mul_norm_fderiv_normed_le hη v)
          (by positivity)
    _ = L * ‖v‖ := by ring

/-- A normalized bump of outer radius `r ≤ 1` moves a `C`-log-Lipschitz map by at most
`3 C √r`. -/
theorem dist_normed_convolution_le_of_logLipschitzWith {f : E → F} {C : ℝ≥0}
    (hf : LogLipschitzWith C f) (η : ContDiffBump (0 : E)) (hη : η.rOut ≤ 1) (x : E) :
    dist ((η.normed μ ⋆[lsmul ℝ ℝ, μ] f) x) (f x) ≤ 3 * C * √η.rOut :=
  η.dist_normed_convolution_le hf.continuous.aestronglyMeasurable fun y hy ↦ by
    have hy' : dist y x < η.rOut := hy
    refine (hf.dist_le_mul_one_add_posLog_inv (by linarith)).trans ?_
    calc C * (dist y x * (1 + log⁺ (dist y x)⁻¹)) ≤ C * (3 * √(dist y x)) :=
          mul_le_mul_of_nonneg_left
            (mul_one_add_posLog_inv_le_three_mul_sqrt dist_nonneg (by linarith)) C.coe_nonneg
      _ ≤ C * (3 * √η.rOut) := by gcongr
      _ = 3 * C * √η.rOut := by ring

end TauCeti
