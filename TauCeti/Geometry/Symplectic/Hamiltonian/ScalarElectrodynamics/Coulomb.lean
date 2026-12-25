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
import Mathlib.Tactic.Ring

/-!
# Total charge for an electric field with a Coulomb tail

In dimension `n`, let the electric momentum agree with `k x / ‖x‖ⁿ` outside a ball.
Gauss law forces the charge to have compact support. For a globally `C¹` field the
total charge is `k` times the surface area of the unit sphere, in particular `4π k`
in three dimensions. The proof differentiates the radial field only away from zero.
-/

public section

noncomputable section

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace Topology

namespace TauCeti.ScalarElectrodynamics

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι

variable {e R k : ℝ} {φ : EuclideanSpace ℝ ι → ℂ} {p : EuclideanSpace ℝ ι → StrongDual ℝ ℂ}
  {P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- The Coulomb tail is divergence-free, so the charge is compactly supported. -/
theorem hasCompactSupport_charge_of_coulomb (hg : gauss e φ p P = 0)
    (ht : ∀ x : X, R < ‖x‖ → P x = k • (‖x‖ ^ (-(Fintype.card ι : ℝ)) • x)) :
    HasCompactSupport fun x ↦ e * charge (φ x) (momentum (p x)) := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 (max R 0)) ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  obtain ⟨hr, hpos⟩ := max_lt_iff.mp h
  have he : P =ᶠ[𝓝 x] k • (fun y : X ↦ ‖y‖ ^ (-(Fintype.card ι : ℝ)) • y) :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hr)).mono ht
  have hd := (hasFDerivAt_norm_rpow_smul_self_of_ne (-(Fintype.card ι : ℝ))
    (norm_pos_iff.mp hpos)).const_smul k
  apply Function.mem_support.mp hx
  rw [(gauss_eq_zero_iff e φ p P).mp hg x, he.fderiv_eq, hd.fderiv,
    ContinuousLinearMap.toLinearMap_smul, map_smul, trace_rpow_smul_id_add_smulRight]
  simp

/-- **Coulomb normalization.** The field on the interior need only be regular
and satisfy Gauss law. Its total charge is fixed by the exterior coefficient. -/
theorem integral_charge_of_coulomb (hP : ContDiff ℝ 1 P) (hg : gauss e φ p P = 0)
    (ht : ∀ x : X, R < ‖x‖ → P x = k • (‖x‖ ^ (-(Fintype.card ι : ℝ)) • x)) :
    Integrable (fun x ↦ e * charge (φ x) (momentum (p x))) ∧
      (∫ x, e * charge (φ x) (momentum (p x))) =
        k * (Fintype.card ι : ℝ) * volume.real (ball (0 : X) 1) := by
  have hc := hasCompactSupport_charge_of_coulomb hg ht
  have hi : Integrable (fun x ↦ e * charge (φ x) (momentum (p x))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hc
    simp_rw [(gauss_eq_zero_iff e φ p P).mp hg]
    exact continuous_trace.comp (hP.continuous_fderiv one_ne_zero)
  refine ⟨hi, tendsto_nhds_unique (tendsto_flux e φ p P hP hg hi 0) ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (max R 0)] with r hr
  obtain ⟨hrR, hr₀⟩ := max_lt_iff.mp hr
  have h (θ : sphere (0 : X) 1) : ⟪P (0 + r • (θ : X)), θ⟫ =
      k * (r ^ Fintype.card ι)⁻¹ * r := by
    have hn : ‖(θ : X)‖ = 1 := norm_eq_of_mem_sphere θ
    have hnr : ‖r • (θ : X)‖ = r := by rw [norm_smul_of_nonneg hr₀.le, hn, mul_one]
    rw [zero_add, ht _ (hnr.symm ▸ hrR), hnr, Real.rpow_neg hr₀.le]
    simp [real_inner_smul_left, hn, mul_assoc]
  simp_rw [h]
  rw [integral_const, Measure.toSphere_real_apply_univ, finrank_euclideanSpace, smul_eq_mul]
  by_cases hn : Fintype.card ι = 0
  · simp [hn]
  have hp : r ^ (Fintype.card ι - 1) * r = r ^ Fintype.card ι := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  have hr' : r ^ Fintype.card ι ≠ 0 := pow_ne_zero _ hr₀.ne'
  calc
    _ = k * Fintype.card ι * volume.real (ball (0 : X) 1) *
        (r ^ Fintype.card ι * (r ^ Fintype.card ι)⁻¹) := by rw [mul_inv_cancel₀ hr', mul_one]
    _ = _ := by
      rw [← hp]
      ring

/-- In three dimensions the flux normalization is `4π k`. -/
theorem integral_charge_of_coulomb_fin_three
    {φ : EuclideanSpace ℝ (Fin 3) → ℂ} {p : EuclideanSpace ℝ (Fin 3) → StrongDual ℝ ℂ}
    {P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hP : ContDiff ℝ 1 P) (hg : gauss e φ p P = 0)
    (ht : ∀ x, R < ‖x‖ → P x = k • (‖x‖ ^ (-3 : ℝ) • x)) :
    Integrable (fun x ↦ e * charge (φ x) (momentum (p x))) ∧
      (∫ x, e * charge (φ x) (momentum (p x))) = 4 * Real.pi * k := by
  obtain ⟨hi, he⟩ := integral_charge_of_coulomb (R := R) (k := k) hP hg (by simpa using ht)
  refine ⟨hi, he.trans ?_⟩
  rw [EuclideanSpace.volume_real_ball_fin_three 0 zero_le_one]
  norm_num
  ring

end TauCeti.ScalarElectrodynamics
