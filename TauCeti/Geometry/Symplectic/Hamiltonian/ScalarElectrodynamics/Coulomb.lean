/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ScalarElectrodynamics.Gauss
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Tactic.FieldSimp

/-!
# Total charge for an electric field with a Coulomb tail

Let the electric momentum agree with `k x / ‖x‖³` outside some ball in
three-dimensional Euclidean space. Gauss law then forces the charge to
have compact support. For a globally `C¹` field the total charge is `4π k`.
The field inside the ball can be regular. No derivative of the singular
Coulomb field at the origin is used.
-/

public section

noncomputable section

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace Topology

namespace TauCeti.ScalarElectrodynamics

local notation "X" => EuclideanSpace ℝ (Fin 3)

variable {e R k : ℝ} {φ : X → ℂ} {p : X → StrongDual ℝ ℂ} {P : X → X}

/-- The Coulomb tail is divergence-free, so the charge is compactly supported. -/
theorem hasCompactSupport_charge_of_coulomb (hg : gauss e φ p P = 0)
    (ht : ∀ x, R < ‖x‖ → P x = k • (‖x‖ ^ (-3 : ℝ) • x)) :
    HasCompactSupport fun x ↦ e * charge (φ x) (momentum (p x)) := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 (max R 0)) ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  obtain ⟨hr, hpos⟩ := max_lt_iff.mp h
  have he : P =ᶠ[𝓝 x] k • (fun y : X ↦ ‖y‖ ^ (-3 : ℝ) • y) :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hr)).mono ht
  have hd := (hasFDerivAt_norm_rpow_smul_self_of_ne (-3) (norm_pos_iff.mp hpos)).const_smul k
  apply Function.mem_support.mp hx
  rw [(gauss_eq_zero_iff e φ p P).mp hg x, he.fderiv_eq, hd.fderiv,
    ContinuousLinearMap.toLinearMap_smul, map_smul, trace_rpow_smul_id_add_smulRight]
  norm_num

/-- **Coulomb normalization.** The field on the interior need only be regular
and satisfy Gauss law. Its total charge is fixed by the exterior coefficient. -/
theorem integral_charge_of_coulomb (hP : ContDiff ℝ 1 P) (hg : gauss e φ p P = 0)
    (ht : ∀ x, R < ‖x‖ → P x = k • (‖x‖ ^ (-3 : ℝ) • x)) :
    Integrable (fun x ↦ e * charge (φ x) (momentum (p x))) ∧
      (∫ x, e * charge (φ x) (momentum (p x))) = 4 * Real.pi * k := by
  have hc := hasCompactSupport_charge_of_coulomb hg ht
  have hi : Integrable (fun x ↦ e * charge (φ x) (momentum (p x))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hc
    simp_rw [(gauss_eq_zero_iff e φ p P).mp hg]
    exact continuous_trace.comp (hP.continuous_fderiv one_ne_zero)
  refine ⟨hi, tendsto_nhds_unique (tendsto_flux e φ p P hP hg hi 0) ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (max R 0)] with r hr
  obtain ⟨hrR, hr₀⟩ := max_lt_iff.mp hr
  have h (θ : sphere (0 : X) 1) : ⟪P (0 + r • (θ : X)), θ⟫ = k * (r ^ 3)⁻¹ * r := by
    have hn : ‖(θ : X)‖ = 1 := norm_eq_of_mem_sphere θ
    have hnr : ‖r • (θ : X)‖ = r := by rw [norm_smul_of_nonneg hr₀.le, hn, mul_one]
    rw [zero_add, ht _ (hnr.symm ▸ hrR), hnr, Real.rpow_neg hr₀.le]
    norm_num [real_inner_smul_left, real_inner_self_eq_norm_sq, hn, mul_assoc]
  simp_rw [h]
  rw [integral_const, Measure.toSphere_real_apply_univ, EuclideanSpace.volume_real_ball_fin_three
    0 zero_le_one]
  norm_num [smul_eq_mul]
  field_simp

end TauCeti.ScalarElectrodynamics
