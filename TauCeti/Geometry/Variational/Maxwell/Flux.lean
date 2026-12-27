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

In three dimensions the divergence of the reference electric field has compact support
and integral `4πc`. The outward flux through any sphere strictly enclosing the cutoff
ball is also `4πc`, including spheres whose centre is away from the origin.
-/

public section

noncomputable section

open Filter Topology Metric MeasureTheory InnerProductSpace Laplacian
open scoped RealInnerProductSpace Gradient Real

namespace TauCeti.Maxwell

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable (b : ContDiffBump (0 : ℝ³)) (c : ℝ)

theorem referencePotential_eventuallyEq_newtonianKernel {x : ℝ³} (hx : b.rOut < ‖x‖) :
    referencePotential b c =ᶠ[𝓝 x] (4 * π * c) • newtonianKernel 3 := by
  filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds hx)] with y hy
  have hy' := b.rOut_pos.trans hy
  rw [referencePotential_eq_of_le_norm b c hy.le, Pi.smul_apply, smul_eq_mul, newtonianKernel_three]
  field_simp

/-- The divergence of the reference electric field vanishes beyond the outer cutoff radius. -/
theorem trace_fderiv_referenceField_eq_zero_of_lt_norm {x : ℝ³} (hx : b.rOut < ‖x‖) :
    LinearMap.trace ℝ ℝ³ (fderiv ℝ (referenceField b c) x : ℝ³ →ₗ[ℝ] ℝ³) = 0 := by
  have hx' := norm_pos_iff.mp (b.rOut_pos.trans hx)
  have h := referencePotential_eventuallyEq_newtonianKernel b c hx
  rw [referenceField_eq_gradient, ← laplacian_eq_trace_fderiv_gradient, laplacian_neg, Pi.neg_apply,
    (laplacian_congr_nhds h).eq_of_nhds, laplacian_smul _ (contDiffAt_newtonianKernel 3 hx'),
    laplacian_newtonianKernel 3 hx', smul_zero, neg_zero]

/-- The divergence of the reference electric field has compact support. -/
theorem hasCompactSupport_trace_fderiv_referenceField :
    HasCompactSupport
      (fun x ↦ LinearMap.trace ℝ ℝ³ (fderiv ℝ (referenceField b c) x : ℝ³ →ₗ[ℝ] ℝ³)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 b.rOut)
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h ↦ hx (trace_fderiv_referenceField_eq_zero_of_lt_norm b c h)

theorem integrable_trace_fderiv_referenceField :
    Integrable (fun x ↦ LinearMap.trace ℝ ℝ³ (fderiv ℝ (referenceField b c) x : ℝ³ →ₗ[ℝ] ℝ³)) := by
  apply Continuous.integrable_of_hasCompactSupport _
    (hasCompactSupport_trace_fderiv_referenceField b c)
  exact continuous_trace.comp ((contDiff_referenceField b c).continuous_fderiv (by simp))

/-- The outward flux through the sphere centred at the origin of radius `r > b.rOut`
is `4πc`. For other centres see `flux_referenceField_of_add_lt`. -/
theorem flux_referenceField {r : ℝ} (hr : b.rOut < r) :
    r ^ 2 * ∫ u : sphere (0 : ℝ³) 1, ⟪referenceField b c (r • (u : ℝ³)), u⟫ ∂volume.toSphere =
      4 * π * c := by
  have hr' := b.rOut_pos.trans hr
  have h : r ^ 2 * ∫ u : sphere (0 : ℝ³) 1,
      fderiv ℝ (newtonianKernel 3) (r • (u : ℝ³)) u ∂volume.toSphere = -1 := by
    simpa only [sub_zero, zero_add, Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num,
      Real.rpow_two] using
      integral_fderiv_newtonianKernel_sub_sphere_normal 3 (by decide) (by decide)
        (a := 0) hr'
  have hE (u : sphere (0 : ℝ³) 1) :
      ⟪referenceField b c (r • (u : ℝ³)), u⟫ =
        -(4 * π * c) * fderiv ℝ (newtonianKernel 3) (r • (u : ℝ³)) u := by
    have hx : b.rOut < ‖r • (u : ℝ³)‖ := by
      rwa [norm_smul_of_nonneg hr'.le, norm_eq_of_mem_sphere u, mul_one]
    rw [referenceField_apply, (referencePotential_eventuallyEq_newtonianKernel b c hx).gradient_eq,
      gradient_const_smul, inner_neg_left, real_inner_smul_left, inner_gradient_left]
    simp
  simp_rw [hE]
  rw [integral_const_mul, mul_left_comm, h, mul_neg_one, neg_neg]

private theorem flux_referenceField_eq_integral_trace_fderiv {z : ℝ³} {r : ℝ}
    (hr : b.rOut + ‖z‖ < r) :
    r ^ 2 * ∫ u : sphere (0 : ℝ³) 1, ⟪referenceField b c (z + r • (u : ℝ³)), u⟫ ∂volume.toSphere =
      ∫ x, LinearMap.trace ℝ ℝ³ (fderiv ℝ (referenceField b c) x : ℝ³ →ₗ[ℝ] ℝ³) := by
  have hr' : 0 ≤ r := by linarith [b.rOut_pos, norm_nonneg z]
  have h := setIntegral_ball_trace_fderiv (μ := volume) z hr' (V := referenceField b c)
    fun _ _ ↦ ((contDiff_referenceField b c).of_le (by simp)).contDiffAt
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h
  rw [← h]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  apply trace_fderiv_referenceField_eq_zero_of_lt_norm
  have hx' := not_lt.mp (mt mem_ball.mpr hx)
  rw [dist_eq_norm] at hx'
  linarith [norm_sub_le x z]

/-- The integral of the divergence of the reference field is `4πc` for every cutoff. -/
theorem integral_trace_fderiv_referenceField :
    ∫ x, LinearMap.trace ℝ ℝ³ (fderiv ℝ (referenceField b c) x : ℝ³ →ₗ[ℝ] ℝ³) = 4 * π * c := by
  let r := b.rOut + 1
  have hr : b.rOut < r := lt_add_one _
  have h := flux_referenceField_eq_integral_trace_fderiv b c (z := 0) (r := r) (by simpa using hr)
  simp only [zero_add] at h
  exact h.symm.trans (flux_referenceField b c hr)

/-- The outward flux is `4πc` for any centre `z` and radius `r > b.rOut + ‖z‖`. -/
theorem flux_referenceField_of_add_lt {z : ℝ³} {r : ℝ} (hr : b.rOut + ‖z‖ < r) :
    r ^ 2 * ∫ u : sphere (0 : ℝ³) 1, ⟪referenceField b c (z + r • (u : ℝ³)), u⟫ ∂volume.toSphere =
      4 * π * c := by
  exact (flux_referenceField_eq_integral_trace_fderiv b c hr).trans
    (integral_trace_fderiv_referenceField b c)

end TauCeti.Maxwell
