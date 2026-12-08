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
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Topology.MetricSpace.LogLipschitz
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Rescale
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.SpecialFunctions.Log.PosLog

/-!
# Mollifying log-Lipschitz fields

Let `f : E → E` be log-Lipschitz with constant `C` (`TauCeti.LogLipschitzWith`): at distances
`r ≤ 1`, `‖f x - f y‖ ≤ C ℓ(r)` with `ℓ(r) = r (1 + log⁺ r⁻¹)`. Mollifying `f` with a normalized
bump `η` of radii `η.rIn` and `η.rOut = 2 η.rIn ≤ 1` gives a Lipschitz field with constant
`C K₁ (1 + log⁺ η.rIn⁻¹)` (`TauCeti.lipschitzWith_normed_convolution_of_logLipschitz`). Here
`K₁ = ∫ ‖y‖ ‖D η₀ y‖ dy` is the first moment of the derivative of the reference bump `η₀` of radii
`1` and `2` (`TauCeti.mollifierMoment`); it bounds the first moment of the derivative of every
bump with `η.rOut = 2 η.rIn`, by scaling. The mollification is within `3 C √η.rOut` of `f`
(`TauCeti.dist_normed_convolution_le_of_logLipschitz`).

## Main declarations

* `TauCeti.mollifierMoment`: the first moment of the derivative of the reference bump.
* `TauCeti.lipschitzWith_normed_convolution_of_logLipschitz`: the Lipschitz constant of a
  mollified log-Lipschitz field.
* `TauCeti.dist_normed_convolution_le_of_logLipschitz`: the distance of a mollified log-Lipschitz
  field to the field.
-/

public section

noncomputable section

open ContinuousLinearMap Function MeasureTheory Metric Real
open scoped Convolution NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- A normalized bump is constant on the ball of its inner radius, so its derivative vanishes
there. -/
theorem fderiv_normed_eq_zero_of_norm_lt {μ : Measure E} (η : ContDiffBump (0 : E)) {y : E}
    (hy : ‖y‖ < η.rIn) : fderiv ℝ (η.normed μ) y = 0 := by
  have h : η.normed μ =ᶠ[𝓝 y] fun _ ↦ 1 / ∫ z, η z ∂μ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
    rw [ContDiffBump.normed_def, η.one_of_mem_closedBall (ball_subset_closedBall hz)]
  rw [h.fderiv_eq, fderiv_const_apply]

variable (E) in
/-- The first moment `∫ ‖y‖ ‖D η₀ y‖ dy` of the derivative of the normalized reference bump `η₀` of
radii `1` and `2`. It controls the Lipschitz constants of mollified log-Lipschitz fields
(`TauCeti.lipschitzWith_normed_convolution_of_logLipschitz`). -/
def mollifierMoment : ℝ :=
  ∫ y, ‖y‖ * ‖fderiv ℝ ((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).normed volume) y‖

/-- The definition of `TauCeti.mollifierMoment`, as a rewriting rule. -/
theorem mollifierMoment_def : mollifierMoment E =
    ∫ y, ‖y‖ * ‖fderiv ℝ ((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).normed volume) y‖ :=
  by rw [mollifierMoment]

theorem mollifierMoment_nonneg : 0 ≤ mollifierMoment E := by
  rw [mollifierMoment_def]
  exact integral_nonneg fun _ ↦ by positivity

/-- **The first moment of the derivative of a mollifier.** Every normalized bump `η` with
`η.rOut = 2 η.rIn` satisfies `∫ ‖y‖ |∂ᵥ η y| dy ≤ K₁ ‖v‖`, `K₁ = mollifierMoment E`. -/
theorem integral_norm_mul_norm_fderiv_normed_le (η : ContDiffBump (0 : E))
    (hη : η.rOut = 2 * η.rIn) (v : E) :
    ∫ y, ‖y‖ * ‖fderiv ℝ (η.normed volume) y v‖ ≤ mollifierMoment E * ‖v‖ := by
  let η₀ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hη₀in : η₀.rIn = 1 := rfl
  have hη₀out : η₀.rOut = 2 := rfl
  have hη₀ := η₀.contDiff_normed (μ := volume) (n := 1)
  have hc : Continuous fun y : E ↦ ‖y‖ * ‖fderiv ℝ (η₀.normed volume) y‖ :=
    continuous_norm.mul (hη₀.continuous_fderiv one_ne_zero).norm
  have hcs : HasCompactSupport fun y : E ↦ ‖y‖ * ‖fderiv ℝ (η₀.normed volume) y‖ :=
    ((η₀.hasCompactSupport_normed.fderiv ℝ).norm).mul_left
  -- Directional first moments, as lower integrals, agree for `η` and `η₀`.
  have hlin := ContDiffBump.lintegral_eNorm_mul_eNorm_fderiv_normed_apply_eq (μ := volume) η η₀
    (by rw [hη, hη₀in, hη₀out]; field_simp [η.rIn_pos.ne']) v
  have hconv (φ : ContDiffBump (0 : E)) : ∫ y, ‖y‖ * ‖fderiv ℝ (φ.normed volume) y v‖ =
      (∫⁻ y, ‖y‖ₑ * ‖fderiv ℝ (φ.normed volume) y v‖ₑ).toReal := by
    have hφ1 : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
    rw [integral_eq_lintegral_of_nonneg_ae
      (f := fun y ↦ ‖y‖ * ‖fderiv ℝ (φ.normed volume) y v‖)
      (ae_of_all _ fun y ↦ mul_nonneg (norm_nonneg y) (norm_nonneg _))
      (((continuous_norm.mul ((hφ1.continuous_fderiv_apply_const
        one_ne_zero v).norm)).aestronglyMeasurable))]
    congr 1; refine lintegral_congr fun y ↦ ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [hconv η, hlin, ← hconv η₀, mollifierMoment_def, ← integral_mul_const]
  exact integral_mono ((continuous_norm.mul ((hη₀.continuous_fderiv_apply_const one_ne_zero
    v).norm)).integrable_of_hasCompactSupport
      (((η₀.hasCompactSupport_normed.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℝ ↦ A v)
        (zero_apply v)).norm.mul_left))
    ((hc.integrable_of_hasCompactSupport hcs).mul_const _) fun y ↦ by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)

/-- The directional derivative of a mollification:
`∂ᵥ (η ⋆ f) x = ∫ ∂ᵥη(y) (f (x - y) - f x) dy`. -/
theorem fderiv_normed_convolution_apply_eq_integral {f : E → E} (hf : Continuous f)
    (η : ContDiffBump (0 : E)) (x v : E) :
    fderiv ℝ (η.normed volume ⋆[lsmul ℝ ℝ, volume] f) x v =
      ∫ y, fderiv ℝ (η.normed volume) y v • (f (x - y) - f x) := by
  set η' := η.normed volume
  have hη1 : ContDiff ℝ 1 η' := η.contDiff_normed
  have hηc : HasCompactSupport η' := η.hasCompactSupport_normed
  set D : E → ℝ := fun y ↦ fderiv ℝ η' y v
  have hDc : Continuous D := hη1.continuous_fderiv_apply_const one_ne_zero v
  have hDs : HasCompactSupport D :=
    (hηc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℝ ↦ A v) (zero_apply v)
  -- The derivative of the mollification of a constant vanishes.
  have hzero : ∫ y, D y • f x = 0 := by
    have hconst : (η' ⋆[lsmul ℝ ℝ, volume] fun _ : E ↦ f x) = fun _ ↦ f x := by
      ext z; simp [convolution_def, integral_smul_const, η', η.integral_normed]
    have h := hηc.fderiv_convolution_left_apply (lsmul ℝ ℝ) hη1
      (locallyIntegrable_const (μ := volume) (f x)) x v
    rw [hconst, fderiv_const_apply, zero_apply] at h
    simpa [convolution_def, D] using h.symm
  have hex : Integrable fun y ↦ D y • f (x - y) := by
    simpa [convolution_def] using
      (hDs.convolutionExists_left (lsmul ℝ ℝ) hDc (hf.locallyIntegrable (μ := volume))
        x).integrable
  have hex' : Integrable fun y ↦ D y • f x := (hDc.integrable_of_hasCompactSupport hDs).smul_const _
  rw [hηc.fderiv_convolution_left_apply (lsmul ℝ ℝ) hη1 (hf.locallyIntegrable (μ := volume)) x v,
    convolution_def]
  simp only [lsmul_apply, smul_sub]
  rw [integral_sub hex hex', hzero, sub_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A `C`-log-Lipschitz map moves points at distance `r ≤ 1` by at most `C r (1 + log⁺ r⁻¹)`. -/
private theorem norm_sub_le_of_logLipschitzWith {f : E → E} {C : ℝ≥0} (hf : LogLipschitzWith C f)
    {x y : E} (hxy : dist x y ≤ 1) :
    ‖f x - f y‖ ≤ C * (dist x y * (1 + log⁺ (dist x y)⁻¹)) := by
  rw [← dist_eq_norm, mul_one_add_posLog_inv_of_le_one dist_nonneg hxy]
  exact hf.dist_le hxy

/-- **Mollifying a log-Lipschitz field gives a Lipschitz field.** If `f` is `C`-log-Lipschitz,
then for every normalized bump `η` with `η.rOut = 2 η.rIn ≤ 1` the mollification `η ⋆ f` is
Lipschitz with constant `C K₁ (1 + log⁺ η.rIn⁻¹)`, `K₁ = mollifierMoment E`. -/
theorem lipschitzWith_normed_convolution_of_logLipschitz {f : E → E} {C : ℝ≥0}
    (hf : LogLipschitzWith C f) (η : ContDiffBump (0 : E)) (hη : η.rOut = 2 * η.rIn)
    (hη₁ : η.rOut ≤ 1) :
    LipschitzWith (C * mollifierMoment E * (1 + log⁺ η.rIn⁻¹)).toNNReal
      (η.normed volume ⋆[lsmul ℝ ℝ, volume] f) := by
  set K₁ := mollifierMoment E
  have hK₁ : 0 ≤ K₁ := mollifierMoment_nonneg
  set L := C * K₁ * (1 + log⁺ η.rIn⁻¹)
  have hL : 0 ≤ L := by have := posLog_nonneg (x := η.rIn⁻¹); positivity
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((η.contDiff_normed_convolution hf.continuous.locallyIntegrable (n := 1)).differentiable
      one_ne_zero) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL]
  refine opNorm_le_bound _ hL fun v ↦ ?_
  set D : E → ℝ := fun y ↦ fderiv ℝ (η.normed volume) y v
  have hDc : Continuous D :=
    (η.contDiff_normed (n := 1)).continuous_fderiv_apply_const one_ne_zero v
  have hDs : HasCompactSupport D := (η.hasCompactSupport_normed.fderiv ℝ).comp_left
    (g := fun A : E →L[ℝ] ℝ ↦ A v) (zero_apply v)
  rw [fderiv_normed_convolution_apply_eq_integral hf.continuous η x v]
  -- Pointwise, `|D y| ‖f (x - y) - f x‖ ≤ C (1 + log⁺ rIn⁻¹) ‖y‖ |D y|`, as `D` vanishes
  -- on the inner ball and outside the outer ball.
  have hpt (y : E) : ‖D y • (f (x - y) - f x)‖ ≤
      C * (1 + log⁺ η.rIn⁻¹) * (‖y‖ * ‖D y‖) := by
    rw [norm_smul]
    by_cases hy : ‖y‖ < η.rIn ∨ 1 < ‖y‖
    · have h0 : D y = 0 := by
        rcases hy with hy | hy
        · simp only [D, fderiv_normed_eq_zero_of_norm_lt η hy, zero_apply]
        · simp only [D, fderiv_of_notMem_tsupport ℝ (f := η.normed volume) (x := y) (by
            rw [η.tsupport_normed_eq, mem_closedBall_zero_iff, not_le]; linarith), zero_apply]
      simp [h0]
    push Not at hy
    have hlog : log⁺ (‖y‖)⁻¹ ≤ log⁺ η.rIn⁻¹ :=
      posLog_le_posLog (by have := inv_nonneg.2 (norm_nonneg y); linarith)
        (inv_anti₀ η.rIn_pos hy.1)
    have hd := norm_sub_le_of_logLipschitzWith hf (x := x - y) (y := x)
      (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.2)
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg] at hd
    calc ‖D y‖ * ‖f (x - y) - f x‖ ≤ ‖D y‖ * (C * (‖y‖ * (1 + log⁺ (‖y‖)⁻¹))) :=
          mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ ≤ ‖D y‖ * (C * (‖y‖ * (1 + log⁺ η.rIn⁻¹))) := by gcongr
      _ = C * (1 + log⁺ η.rIn⁻¹) * (‖y‖ * ‖D y‖) := by ring
  calc ‖∫ y, D y • (f (x - y) - f x)‖ ≤ ∫ y, C * (1 + log⁺ η.rIn⁻¹) * (‖y‖ * ‖D y‖) :=
        norm_integral_le_of_norm_le
          (((continuous_norm.mul hDc.norm).integrable_of_hasCompactSupport
            hDs.norm.mul_left).const_mul _) (ae_of_all _ hpt)
    _ = C * (1 + log⁺ η.rIn⁻¹) * ∫ y, ‖y‖ * ‖D y‖ := integral_const_mul _ _
    _ ≤ C * (1 + log⁺ η.rIn⁻¹) * (K₁ * ‖v‖) := by
        have := posLog_nonneg (x := η.rIn⁻¹)
        exact mul_le_mul_of_nonneg_left (integral_norm_mul_norm_fderiv_normed_le η hη v)
          (by positivity)
    _ = L * ‖v‖ := by ring

/-- A normalized bump of outer radius `r ≤ 1` moves a `C`-log-Lipschitz field by at most
`3 C √r`. -/
theorem dist_normed_convolution_le_of_logLipschitz {f : E → E} {C : ℝ≥0}
    (hf : LogLipschitzWith C f) (η : ContDiffBump (0 : E)) (hη : η.rOut ≤ 1) (x : E) :
    dist ((η.normed volume ⋆[lsmul ℝ ℝ, volume] f) x) (f x) ≤ 3 * C * √η.rOut :=
  η.dist_normed_convolution_le hf.continuous.aestronglyMeasurable fun y hy ↦ by
    have hy' : dist y x < η.rOut := hy
    rw [dist_eq_norm]
    refine (norm_sub_le_of_logLipschitzWith hf (by linarith)).trans ?_
    calc C * (dist y x * (1 + log⁺ (dist y x)⁻¹)) ≤ C * (3 * √(dist y x)) :=
          mul_le_mul_of_nonneg_left
            (mul_one_add_posLog_inv_le_three_mul_sqrt dist_nonneg (by linarith)) C.coe_nonneg
      _ ≤ C * (3 * √η.rOut) := by gcongr
      _ = 3 * C * √η.rOut := by ring

end TauCeti
