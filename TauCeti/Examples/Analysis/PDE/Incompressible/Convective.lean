/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The convective form does not vanish on a diagonal without `div u = 0`

Let `E` be a finite-dimensional real inner product space of dimension `d`. For a divergence-free
field `u` the convective form satisfies `b(u, v, v) = ∫ ⟪(u · ∇) v, v⟫ = 0`
(`TauCeti.IsSolenoidalOn.integral_inner_apply_self_eq_zero`). In general
`b(u, v, v) = -½ ∫ (div u) ‖v‖²`
(`TauCeti.HasWeakDivergenceOn.integral_inner_apply_self`). This file evaluates the form for a
smooth cutoff `u(x) = χ(x) x` of the field `u(x) = x`, whose divergence is `d`. If `v` is supported
in the ball where `χ = 1`, then `b(u, v, v) = -(d / 2) ∫ ‖v‖²`
(`ContDiffBump.integral_inner_fderiv_smul_self`). This is nonzero unless `d = 0` or `v = 0`
(`TauCeti.exists_integral_inner_fderiv_apply_self_ne_zero`), so `div u = 0` is needed even for
smooth compactly supported fields.
-/

public section

open MeasureTheory Set Metric Module Filter Topology TopologicalSpace
open scoped ContDiff InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The convective form of the cut-off field `u(x) = χ(x) x`.** If the `C¹` field `v` is supported
in the ball where the bump function `χ` is `1`, then `∫ ⟪(u · ∇) v, v⟫ = -(d / 2) ∫ ‖v‖²`. -/
theorem ContDiffBump.integral_inner_fderiv_smul_self [CompleteSpace F]
    (χ : ContDiffBump (0 : E)) {v : E → F}
    (hv : ContDiff ℝ 1 v) (hsupp : Function.support v ⊆ ball 0 χ.rIn) :
    ∫ x, ⟪fderiv ℝ v x (χ x • x), v x⟫_ℝ ∂μ = -(finrank ℝ E / 2 * ∫ x, ‖v x‖ ^ 2 ∂μ) := by
  let u : E → E := fun x ↦ χ x • x
  have hu : ContDiff ℝ 1 u := χ.contDiff.smul contDiff_id
  have huc : HasCompactSupport u := χ.hasCompactSupport.smul_right
  have hvc : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 χ.rIn) (hsupp.trans ball_subset_closedBall)
  have hdiv := hu.contDiffOn.hasWeakDivergenceOn (μ := μ) (Ω := ⊤)
  have hg : MemLp (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ u x)) 2 μ := by
    simpa only [Function.comp_def, TauCeti.traceCLM_apply] using
      (TauCeti.traceCLM ℝ E).comp_memLp' <|
        (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (huc.fderiv (𝕜 := ℝ))
  have h := hdiv.integral_inner_apply_self hv.contDiffOn.hasWeakFDerivOn_fderiv
    (hu.continuous.memLp_of_hasCompactSupport huc)
    (hv.continuous.memLp_of_hasCompactSupport hvc)
    (hv.continuous.memLp_of_hasCompactSupport hvc)
    ((hv.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hvc.fderiv (𝕜 := ℝ))) hg
  -- On the support of `v` the field `u` is the identity near each point, with divergence `d`.
  have hcongr (x : E) : LinearMap.trace ℝ E (fderiv ℝ u x) * ‖v x‖ ^ 2 =
      finrank ℝ E * ‖v x‖ ^ 2 := by
    by_cases hx : v x = 0
    · simp [hx]
    · have hux : u =ᶠ[𝓝 x] id := by
        filter_upwards [isOpen_ball.mem_nhds (hsupp hx)] with y hy
        simp [u, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
      rw [hux.fderiv_eq, fderiv_id]
      simp
  simp only [hcongr, integral_const_mul] at h
  rw [h]
  ring

namespace TauCeti

/-- **`b(u, v, v) = 0` fails without `div u = 0`.** On a space of positive dimension there are
smooth compactly supported fields `u` and `v` with `∫ ⟪(u · ∇) v, v⟫ ≠ 0`. -/
theorem exists_integral_inner_fderiv_apply_self_ne_zero [Nontrivial E] [Nontrivial F]
    [CompleteSpace F] (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ (u : E → E) (v : E → F), ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ ContDiff ℝ ∞ v ∧
      HasCompactSupport v ∧ ∫ x, ⟪fderiv ℝ v x (u x), v x⟫_ℝ ∂μ ≠ 0 := by
  obtain ⟨e, he⟩ := exists_ne (0 : F)
  let χ : ContDiffBump (0 : E) := ⟨2, 3, two_pos, by norm_num⟩
  let ψ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hv : ContDiff ℝ ∞ fun x ↦ ψ x • e := ψ.contDiff.smul contDiff_const
  have hvc : HasCompactSupport fun x ↦ ψ x • e := ψ.hasCompactSupport.smul_right
  refine ⟨fun x ↦ χ x • x, fun x ↦ ψ x • e, χ.contDiff.smul contDiff_id,
    χ.hasCompactSupport.smul_right, hv, hvc, ?_⟩
  rw [χ.integral_inner_fderiv_smul_self (hv.of_le (by exact_mod_cast le_top))
    ((Function.support_smul_subset_left _ _).trans_eq ψ.support_eq)]
  have hpos : 0 < ∫ x, ‖ψ x • e‖ ^ 2 ∂μ := by
    refine (hv.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
      (hvc.norm.comp_left (g := (· ^ 2)) (by simp)) (fun x ↦ by positivity) ?_
    simp [ψ.eventuallyEq_one.eq_of_nhds, he]
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  exact neg_ne_zero.2 (by positivity)

end TauCeti
