/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.Maxwell.Coulomb
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Flux
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The charge of a smooth Coulomb background

Compare with the Newtonian kernel only outside the cutoff. Its normalization fixes the
sign and size of the flux. The actual electric field is smooth across the origin, so its
ordinary divergence is supported in a compact set and has the prescribed integral.
-/

public section

noncomputable section

open Filter Topology Metric MeasureTheory InnerProductSpace Laplacian
open scoped RealInnerProductSpace Gradient Real

namespace TauCeti.Maxwell

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable (b : ContDiffBump (0 : ℝ³)) (c : ℝ)

theorem potential_eventuallyEq_newtonianKernel {x : ℝ³} (hx : b.rOut < ‖x‖) :
    potential b c =ᶠ[𝓝 x] (4 * π * c) • newtonianKernel 3 := by
  filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds hx)] with y hy
  have hy' := b.rOut_pos.trans hy
  rw [potential_eq_of_le_norm b c hy.le, Pi.smul_apply, smul_eq_mul, newtonianKernel_three]
  field_simp

theorem trace_fderiv_electric_of_lt_norm {x : ℝ³} (hx : b.rOut < ‖x‖) :
    LinearMap.trace ℝ ℝ³ (fderiv ℝ (electric b c) x : ℝ³ →ₗ[ℝ] ℝ³) = 0 := by
  have hx' := norm_pos_iff.mp (b.rOut_pos.trans hx)
  have h := potential_eventuallyEq_newtonianKernel b c hx
  rw [electric_eq_gradient, ← laplacian_eq_trace_fderiv_gradient, laplacian_neg, Pi.neg_apply,
    (laplacian_congr_nhds h).eq_of_nhds, laplacian_smul _ (contDiffAt_newtonianKernel 3 hx'),
    laplacian_newtonianKernel 3 hx', smul_zero, neg_zero]

theorem hasCompactSupport_trace_fderiv_electric :
    HasCompactSupport (fun x ↦ LinearMap.trace ℝ ℝ³ (fderiv ℝ (electric b c) x : ℝ³ →ₗ[ℝ] ℝ³)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 b.rOut)
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h ↦ hx (trace_fderiv_electric_of_lt_norm b c h)

theorem integrable_trace_fderiv_electric :
    Integrable (fun x ↦ LinearMap.trace ℝ ℝ³ (fderiv ℝ (electric b c) x : ℝ³ →ₗ[ℝ] ℝ³)) := by
  apply Continuous.integrable_of_hasCompactSupport _ (hasCompactSupport_trace_fderiv_electric b c)
  exact continuous_trace.comp ((contDiff_electric b c).continuous_fderiv (by simp))

/-- Outward flux through any sphere enclosing the cutoff region. -/
theorem flux_electric {r : ℝ} (hr : b.rOut < r) :
    r ^ 2 * ∫ u : sphere (0 : ℝ³) 1, ⟪electric b c (r • (u : ℝ³)), u⟫ ∂volume.toSphere =
      4 * π * c := by
  have hr' := b.rOut_pos.trans hr
  have h := integral_fderiv_newtonianKernel_sub_sphere_normal 3 (by decide) (by decide)
    (a := 0) hr'
  norm_num [Real.rpow_two] at h
  have hE (u : sphere (0 : ℝ³) 1) :
      ⟪electric b c (r • (u : ℝ³)), u⟫ =
        -(4 * π * c) * fderiv ℝ (newtonianKernel 3) (r • (u : ℝ³)) u := by
    have hx : b.rOut < ‖r • (u : ℝ³)‖ := by
      rwa [norm_smul_of_nonneg hr'.le, norm_eq_of_mem_sphere u, mul_one]
    rw [electric_apply, (potential_eventuallyEq_newtonianKernel b c hx).gradient_eq,
      gradient_const_smul, inner_neg_left, real_inner_smul_left, inner_gradient_left]
    simp
  simp_rw [hE]
  rw [integral_const_mul, mul_left_comm, h, mul_neg_one, neg_neg]

theorem integral_trace_fderiv_electric :
    ∫ x, LinearMap.trace ℝ ℝ³ (fderiv ℝ (electric b c) x : ℝ³ →ₗ[ℝ] ℝ³) = 4 * π * c := by
  let r := b.rOut + 1
  have hr : b.rOut < r := lt_add_one _
  have h := setIntegral_ball_trace_fderiv (μ := volume) (0 : ℝ³) (b.rOut_pos.trans hr).le
    (V := electric b c) fun _ _ ↦ ((contDiff_electric b c).of_le (by simp)).contDiffAt
  simp only [finrank_euclideanSpace, Fintype.card_fin, zero_add] at h
  rw [← flux_electric b c hr, ← h]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
  exact trace_fderiv_electric_of_lt_norm b c (hr.trans_le
    (not_lt.mp (mt mem_ball_zero_iff.mpr hx)))

/-- Moving the centre leaves the flux unchanged as long as the sphere encloses the cutoff. -/
theorem flux_electric_of_add_lt {z : ℝ³} {r : ℝ} (hr : b.rOut + ‖z‖ < r) :
    r ^ 2 * ∫ u : sphere (0 : ℝ³) 1, ⟪electric b c (z + r • (u : ℝ³)), u⟫ ∂volume.toSphere =
      4 * π * c := by
  have hr' : 0 ≤ r := by linarith [b.rOut_pos, norm_nonneg z]
  have h := setIntegral_ball_trace_fderiv (μ := volume) z hr' (V := electric b c)
    fun _ _ ↦ ((contDiff_electric b c).of_le (by simp)).contDiffAt
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h
  rw [← h, ← integral_trace_fderiv_electric]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  apply trace_fderiv_electric_of_lt_norm
  have hx' := not_lt.mp (mt mem_ball.mpr hx)
  rw [dist_eq_norm] at hx'
  linarith [norm_sub_le x z]

end TauCeti.Maxwell
