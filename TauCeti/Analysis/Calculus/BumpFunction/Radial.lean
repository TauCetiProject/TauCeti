/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Radial

/-!
# Smooth radial mollifiers

On a finite-dimensional real inner product space with a measure `μ` finite on compact sets
and positive on nonempty open sets, every ball
`ball 0 R` carries a smooth nonnegative kernel of integral `1` whose value depends only on the
norm and whose support is exactly the ball
(`MeasureTheory.Measure.exists_contDiff_radial_mollifier`). The kernel is a normalisation of
the radial cutoff `y ↦ smoothTransition (1 - ‖y‖ ^ 2 / R ^ 2)` of
`Real.smoothTransition.contDiff_add_mul_norm_sub_sq`. A continuous function that does not vanish
at `0` therefore has nonzero integral against some smooth radial function of compact support
(`MeasureTheory.Measure.exists_contDiff_radial_integral_smul_ne_zero`).

The bumps `ContDiffBump` of Mathlib are built from a base bump chosen by an instance, which on a
finite-dimensional inner product space need not be the radial one; arguments that average over
spheres, such as the comparison of a mollification of a subharmonic function with the function
itself, need the kernel to be radial and use these kernels instead.
-/

public section

namespace MeasureTheory.Measure

open Metric Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Smooth radial mollifiers.** For every `R > 0` there is a smooth nonnegative function on `E`
of integral `1` for `μ`, whose value at `y` depends only on `‖y‖` and whose support is
`ball 0 R`; in particular it has compact support. -/
theorem exists_contDiff_radial_mollifier (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {R : ℝ}
    (hR : 0 < R) :
    ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ ρ.IsRadial ∧ (∀ y, 0 ≤ ρ y) ∧
      ∫ y, ρ y ∂μ = 1 ∧ Function.support ρ = ball 0 R ∧ HasCompactSupport ρ := by
  set ψ : E → ℝ := fun y ↦ Real.smoothTransition (1 + -(R ^ 2)⁻¹ * ‖y - 0‖ ^ 2)
  have hψc : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff_add_mul_norm_sub_sq 0 1 _
  have hψs : Function.support ψ = ball 0 R := by
    ext y
    simp only [ψ, Function.mem_support, ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le,
      sub_zero, mem_ball_zero_iff, neg_mul, ← sub_eq_add_neg, sub_pos,
      inv_mul_lt_one₀ (by positivity : (0 : ℝ) < R ^ 2)]
    exact sq_lt_sq₀ (norm_nonneg y) hR.le
  have hψ0 (y : E) : 0 ≤ ψ y := Real.smoothTransition.nonneg _
  have hψk : HasCompactSupport ψ := by
    rw [HasCompactSupport, tsupport, hψs, closure_ball _ hR.ne']
    exact isCompact_closedBall _ _
  have hψpos : 0 < ∫ y, ψ y ∂μ := by
    refine hψc.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) hψk hψ0 ?_
    rw [← Function.mem_support, hψs]
    exact mem_ball_self hR
  refine ⟨fun y ↦ (∫ y, ψ y ∂μ)⁻¹ * ψ y, contDiff_const.mul hψc, fun y z h ↦ ?_,
    fun y ↦ mul_nonneg (inv_nonneg.2 hψpos.le) (hψ0 y), ?_, ?_, hψk.mul_left⟩
  · simp [ψ, h]
  · rw [integral_const_mul, inv_mul_cancel₀ hψpos.ne']
  · rw [Function.support_mul, Function.support_const (inv_ne_zero hψpos.ne'), univ_inter, hψs]

/-- A continuous function that does not vanish at `0` has nonzero integral against some smooth
radial function of compact support. -/
theorem exists_contDiff_radial_integral_smul_ne_zero (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {F : E → G}
    (hF : Continuous F) (h0 : F 0 ≠ 0) :
    ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ ρ.IsRadial ∧ HasCompactSupport ρ ∧ ∫ y, ρ y • F y ∂μ ≠ 0 := by
  have h0' : 0 < ‖F 0‖ := norm_pos_iff.2 h0
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.1 (hF.continuousAt (x := 0)) _ (half_pos h0')
  obtain ⟨ρ, hsm, hrad, hnn, hint, hsupp, hc⟩ := exists_contDiff_radial_mollifier μ hδ
  refine ⟨ρ, hsm, hrad, hc, fun hzero ↦ ?_⟩
  have hρ : Integrable ρ μ := hsm.continuous.integrable_of_hasCompactSupport hc
  have hρF : Integrable (fun y ↦ ρ y • F y) μ :=
    (hsm.continuous.smul hF).integrable_of_hasCompactSupport hc.smul_right
  -- The average of `F` with weight `ρ` is within `‖F 0‖ / 2` of `F 0`.
  have h1 : ‖∫ y, ρ y • (F y - F 0) ∂μ‖ ≤ ∫ y, ρ y * (‖F 0‖ / 2) ∂μ := by
    refine norm_integral_le_of_norm_le (hρ.mul_const _) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hnn y)]
    by_cases hy : ρ y = 0
    · simp [hy]
    have hyδ : y ∈ ball 0 δ := hsupp ▸ Function.mem_support.2 hy
    have := hFδ hyδ
    rw [dist_eq_norm] at this
    exact mul_le_mul_of_nonneg_left this.le (hnn y)
  simp only [smul_sub] at h1
  rw [integral_sub hρF (hρ.smul_const _)] at h1
  simp [hzero, integral_smul_const, integral_mul_const, hint] at h1
  linarith

end MeasureTheory.Measure
