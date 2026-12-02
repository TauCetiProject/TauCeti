/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.WeaklySingular.Basic
public import TauCeti.Analysis.Normed.Operator.QuadraticCorrection.BilinearFixedPoint
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Quadratic Volterra equations on unweighted continuous paths

For an operator kernel bounded by `C t^(-a)` with `0 < a < 1`, the quadratic integral operator
has norm bounded by a constant times `T^(1-a)` on continuous paths over `[0,T]`.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory Set

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {T a C K : ℝ} {S : ℝ → Y →L[ℝ] X} (B : X →L[ℝ] X →L[ℝ] Y)

private noncomputable def intervalPath (hT : 0 ≤ T) (w : C(Icc 0 T, X)) (t : ℝ) : X :=
  w (projIcc 0 T hT t)

omit [NormedSpace ℝ X] in
private theorem intervalPath_continuous (hT : 0 ≤ T) (w : C(Icc 0 T, X)) :
    Continuous (intervalPath hT w) := w.continuous.comp continuous_projIcc

private theorem continuousOn_weighted_bilinear_intervalPath (ha : a < 1) (hT : 0 ≤ T)
    (w z : C(Icc 0 T, X)) :
    ContinuousOn (fun s ↦ s ^ (1 - a) • B (intervalPath hT w s) (intervalPath hT z s))
      (Icc 0 T) := by
  have hcont := (B.continuous.comp (intervalPath_continuous hT w)).clm_apply
    (intervalPath_continuous hT z)
  exact (Real.continuous_rpow_const (by linarith : 0 ≤ 1 - a)).continuousOn.smul hcont.continuousOn

private theorem exists_unweighted_duhamel_bilin (ha₀ : 0 < a) (ha : a < 1) (hT : 0 ≤ T)
    (hS : ∀ y, ContinuousOn (S · y) (Ioi 0)) (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-a))
    (hK : 0 ≤ K) (hB : ∀ x y, ‖B x y‖ ≤ K * ‖x‖ * ‖y‖) :
    ∃ D : C(Icc 0 T, X) →L[ℝ] C(Icc 0 T, X) →L[ℝ] C(Icc 0 T, X),
      (∀ w z, ‖D w z‖ ≤ C * beta a (1 - a) * T ^ (1 - a) * K * ‖w‖ * ‖z‖) ∧
      ∀ w z (t : Icc 0 T), D w z t =
        ∫ s in 0..(t : ℝ), S (t - s) (B (intervalPath hT w s) (intervalPath hT z s)) := by
  have hzero : a + (1 - a) - 1 = 0 := by ring
  let F (w z : C(Icc 0 T, X)) s := B (intervalPath hT w s) (intervalPath hT z s)
  have hcont (w z : C(Icc 0 T, X)) : ContinuousOn
      (fun t ↦ ∫ s in 0..t, S (t - s) (F w z s)) (Icc 0 T) := by
    simpa only [hzero, Real.rpow_zero, one_smul] using continuousOn_rpow_smul_integral_clm_apply
      hS hSC (continuousOn_weighted_bilinear_intervalPath B ha hT w z) ha (by linarith)
      (by linarith)
  have hint (w z : C(Icc 0 T, X)) (t : Icc 0 T) :
      IntervalIntegrable (fun s ↦ S (t - s) (F w z s)) volume 0 t :=
    intervalIntegrable_clm_apply_of_norm_le_rpow hS hSC
      (continuousOn_weighted_bilinear_intervalPath B ha hT w z) ha (by linarith) t.property
  let I (w z : C(Icc 0 T, X)) : C(Icc 0 T, X) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.mp (hcont w z)⟩
  let D : C(Icc 0 T, X) →ₗ[ℝ] C(Icc 0 T, X) →ₗ[ℝ] C(Icc 0 T, X) :=
    LinearMap.mk₂ ℝ I
      (fun w v z ↦ ContinuousMap.ext fun t ↦ by
        simpa [I, F, intervalPath, map_add, add_apply] using
          intervalIntegral.integral_add (hint w z t) (hint v z t))
      (fun c w z ↦ ContinuousMap.ext fun t ↦ by
        simp [I, F, intervalPath, map_smul, smul_apply, intervalIntegral.integral_smul])
      (fun w z v ↦ ContinuousMap.ext fun t ↦ by
        simpa [I, F, intervalPath, map_add] using
          intervalIntegral.integral_add (hint w z t) (hint w v t))
      (fun c w z ↦ ContinuousMap.ext fun t ↦ by
        simp [I, F, intervalPath, map_smul, intervalIntegral.integral_smul])
  have hC := nonneg_of_norm_le_rpow hSC
  have hβ := (beta_pos ha₀ (sub_pos.mpr ha)).le
  have hD (w z : C(Icc 0 T, X)) : ‖D w z‖ ≤
      C * beta a (1 - a) * T ^ (1 - a) * K * ‖w‖ * ‖z‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    have hbound (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
        ‖s ^ (1 - a) • F w z s‖ ≤ T ^ (1 - a) * (K * ‖w‖ * ‖z‖) := by
      rw [norm_smul_of_nonneg (Real.rpow_nonneg hs.1 _)]
      exact mul_le_mul (Real.rpow_le_rpow hs.1 (hs.2.trans t.property.2) (by linarith))
        ((hB _ _).trans (by gcongr <;> apply ContinuousMap.norm_coe_le_norm))
        (norm_nonneg _) (Real.rpow_nonneg hT _)
    have h := norm_rpow_smul_integral_clm_apply_le_beta ha (by linarith : 1 - a < 1)
      hSC t.property.1 hbound
    change ‖∫ s in 0..(t : ℝ), S (t - s) (F w z s)‖ ≤ _
    simpa only [hzero, Real.rpow_zero, one_smul, sub_sub_cancel, mul_assoc] using h
  exact ⟨D.mkContinuous₂ _ hD, hD, fun _ _ _ ↦ rfl⟩

/-- A quadratic Volterra equation on continuous, unweighted paths with an integrably singular
kernel has a solution of norm at most twice the free term bound on every sufficiently short
interval. The time scale is explicit in the smallness condition. -/
theorem exists_continuousOn_eq_add_integral_clm_apply_bilin [CompleteSpace X]
    (ha₀ : 0 < a) (ha : a < 1) (hT : 0 ≤ T)
    (hS : ∀ y, ContinuousOn (S · y) (Ioi 0)) (hSC : ∀ t, 0 < t → ‖S t‖ ≤ C * t ^ (-a))
    (hK : 0 ≤ K) (hB : ∀ x y, ‖B x y‖ ≤ K * ‖x‖ * ‖y‖)
    {U : ℝ → X} {M : ℝ} (hU : ContinuousOn U (Icc 0 T))
    (hM : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ M)
    (hsmall : 4 * (C * beta a (1 - a) * T ^ (1 - a) * K) * M < 1) :
    ∃ u : ℝ → X, ContinuousOn u (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, ‖u t‖ ≤ 2 * M) ∧
      ∀ t ∈ Icc 0 T, u t = U t + ∫ s in 0..t, S (t - s) (B (u s) (u s)) := by
  obtain ⟨D, hD, hDt⟩ := exists_unweighted_duhamel_bilin B ha₀ ha hT hS hSC hK hB
  let v : C(Icc 0 T, X) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hU⟩
  have hM₀ := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hv : ‖v‖ ≤ M := (ContinuousMap.norm_le _ hM₀).2 fun t ↦ hM _ t.property
  have hC := nonneg_of_norm_le_rpow hSC
  have hβ := (beta_pos ha₀ (sub_pos.mpr ha)).le
  obtain ⟨w, hw, hwM, -⟩ := D.exists_add_apply_apply_eq (by positivity) hD (a := v)
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_lt hsmall)
  refine ⟨intervalPath hT w, (intervalPath_continuous hT w).continuousOn, fun t _ ↦
    (ContinuousMap.norm_coe_le_norm _ _).trans (hwM.trans (by gcongr)), fun t ht ↦ ?_⟩
  have heq := DFunLike.congr_fun hw ⟨t, ht⟩
  rw [ContinuousMap.add_apply, hDt] at heq
  simpa [intervalPath, projIcc_of_mem hT ht, v] using heq.symm

end TauCeti
