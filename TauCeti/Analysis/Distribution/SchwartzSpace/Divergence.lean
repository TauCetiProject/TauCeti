/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Gradient and divergence on real Schwartz space

These are continuous linear operators on Schwartz space. Integrating by parts
against a scalar function of temperate growth requires no cutoff, since the
product of that function with a Schwartz vector field is itself Schwartz.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Gradient LineDeriv

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E]

section Normed

variable [NormedSpace ℝ E]

/-- On a nontrivial real normed space, a Schwartz map has zero derivative exactly when it
vanishes. No finite-dimensionality or completeness assumption is needed. -/
@[simp]
theorem fderivCLM_eq_zero_iff [Nontrivial E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : 𝓢(E, F)} : fderivCLM ℝ E F f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hd (x : E) : fderiv ℝ f x = 0 := by
    rw [← fderivCLM_apply ℝ, h, zero_apply]
  have hc := is_const_of_fderiv_eq_zero (fun _ ↦ f.differentiableAt) hd
  -- The first decay bound rules out a nonzero constant even without compact balls.
  obtain ⟨C, _, hC⟩ := f.decay 1 0
  refine SchwartzMap.ext fun x ↦ ?_
  rw [zero_apply]
  by_contra hx
  obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ E (C / ‖f x‖)
  have hb := hC y
  rw [pow_one, norm_iteratedFDeriv_zero, hc y x] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ (norm_pos_iff.mpr hx)).mp hy)

variable [FiniteDimensional ℝ E]

variable (E) in
/-- Divergence, as a continuous map of Schwartz spaces. -/
def divergenceCLM : 𝓢(E, E) →L[ℝ] 𝓢(E, ℝ) :=
  (postcompCLM (TauCeti.traceCLM ℝ E)).comp (fderivCLM ℝ E E)

@[simp]
theorem divergenceCLM_apply (v : 𝓢(E, E)) (x : E) :
    divergenceCLM E v x = LinearMap.trace ℝ E (fderiv ℝ v x : E →ₗ[ℝ] E) := by
  rw [divergenceCLM, ContinuousLinearMap.comp_apply, postcompCLM_apply,
    fderivCLM_apply, TauCeti.traceCLM_apply]

theorem divergenceCLM_smulLeftCLM_apply {a : E → ℝ} (ha : a.HasTemperateGrowth)
    (v : 𝓢(E, E)) (x : E) :
    divergenceCLM E (smulLeftCLM E a v) x =
      a x * divergenceCLM E v x + fderiv ℝ a x (v x) := by
  rw [divergenceCLM_apply, smulLeftCLM_apply ha, divergenceCLM_apply]
  exact TauCeti.trace_fderiv_smul (ha.1.differentiable (by simp) x) v.differentiableAt

variable [MeasurableSpace E] [BorelSpace E] (V : 𝓢(E, E))

theorem integrable_trace_fderiv {μ : Measure E} [μ.HasTemperateGrowth] :
    Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) μ := by
  simp_rw [← divergenceCLM_apply]
  exact (divergenceCLM E V).integrable

/-- The integral of a Schwartz divergence vanishes for every additive Haar measure. -/
theorem integral_trace_fderiv_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂μ = 0 := by
  have hi : Integrable (fderiv ℝ V) μ := (fderivCLM ℝ E E V).integrable
  -- First integrate the derivative in each fixed direction, then take its trace.
  have hz : ∫ x, fderiv ℝ V x ∂μ = 0 := by
    ext v
    rw [ContinuousLinearMap.integral_apply hi v, FunLike.coe_zero, Pi.zero_apply]
    apply TauCeti.integral_fderiv_apply_eq_zero_of_integrable (fun _ ↦ V.differentiableAt)
      V.integrable
    exact (∂_{v} V).integrable
  simp_rw [← TauCeti.traceCLM_apply]
  rw [(TauCeti.traceCLM ℝ E).integral_comp_comm hi, hz, map_zero]

/-- Integration by parts against a scalar function of temperate growth on a finite-dimensional
real normed space. The right-hand side pairs its differential with the vector field. -/
theorem integral_mul_divergenceCLM_eq_neg_integral_fderiv_apply
    {a : E → ℝ} (ha : a.HasTemperateGrowth) (v : 𝓢(E, E))
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∫ x, a x * divergenceCLM E v x ∂μ = -∫ x, fderiv ℝ a x (v x) ∂μ := by
  have h₁ : Integrable (fun x ↦ a x * divergenceCLM E v x) μ := by
    simpa only [smulLeftCLM_apply ha, smul_eq_mul] using
      (smulLeftCLM ℝ a (divergenceCLM E v)).integrable (μ := μ)
  have h₂ : Integrable (fun x ↦ fderiv ℝ a x (v x)) μ := by
    simpa only [bilinLeftCLM_apply, ContinuousLinearMap.apply_apply] using
      (bilinLeftCLM (ContinuousLinearMap.apply ℝ ℝ) ha.fderiv v).integrable (μ := μ)
  have h := (smulLeftCLM E a v).integral_trace_fderiv_eq_zero μ
  simp_rw [← divergenceCLM_apply, divergenceCLM_smulLeftCLM_apply ha] at h
  rw [integral_add h₁ h₂] at h
  exact eq_neg_of_add_eq_zero_left h

end Normed

variable [InnerProductSpace ℝ E]

variable (E) [CompleteSpace E] in
/-- Gradient, as a continuous map of real Schwartz spaces. -/
def gradientCLM : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, E) :=
  (postcompCLM (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (fderivCLM ℝ E ℝ)

@[simp]
theorem gradientCLM_apply [CompleteSpace E] (a : 𝓢(E, ℝ)) (x : E) :
    gradientCLM E a x = ∇ a x := by
  rw [gradientCLM, ContinuousLinearMap.comp_apply, postcompCLM_apply,
    fderivCLM_apply, TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- On a nontrivial real Hilbert space, a Schwartz function has zero gradient exactly
when it vanishes. -/
@[simp]
theorem gradientCLM_eq_zero_iff [CompleteSpace E] [Nontrivial E] {a : 𝓢(E, ℝ)} :
    gradientCLM E a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ fderivCLM_eq_zero_iff.mp ?_, fun h ↦ by rw [h, map_zero]⟩
  refine SchwartzMap.ext fun x ↦ ?_
  rw [fderivCLM_apply, zero_apply, ← TauCeti.gradient_eq_zero_iff,
    ← gradientCLM_apply, h, zero_apply]

variable [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Pairing the divergence with a multiplier of temperate growth gives the negative
pairing of its gradient with the Schwartz vector field. -/
theorem integral_mul_divergenceCLM_eq_neg_integral_inner_gradient
    {a : E → ℝ} (ha : a.HasTemperateGrowth) (v : 𝓢(E, E)) :
    ∫ x, a x * divergenceCLM E v x ∂μ = -∫ x, ⟪∇ a x, v x⟫ ∂μ := by
  simp only [inner_gradient_left]
  exact integral_mul_divergenceCLM_eq_neg_integral_fderiv_apply ha v μ

/-- The divergence and negative gradient are adjoint on real Schwartz data. -/
theorem inner_toLp_divergenceCLM (a : 𝓢(E, ℝ)) (v : 𝓢(E, E)) :
    ⟪a.toLp 2 μ, (divergenceCLM E v).toLp 2 μ⟫ =
      -⟪(gradientCLM E a).toLp 2 μ, v.toLp 2 μ⟫ := by
  rw [inner_toLp, inner_toLp]
  simp only [Real.inner_apply, gradientCLM_apply]
  exact integral_mul_divergenceCLM_eq_neg_integral_inner_gradient μ a.hasTemperateGrowth v

end SchwartzMap
