/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz

/-!
# Foundational estimates for the Coifman–Lions–Meyer–Semmes div–curl lemma

Dilated-profile support and gradient identities, integration by parts against a solenoidal vector
field on an open set, and the resulting ball-integral bounds underlying the
Coifman–Lions–Meyer–Semmes (1993) div–curl lemma
(J. Math. Pures Appl. (9) 72 (1993), 247–286).
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient RealInnerProductSpace

/-- Dilating a profile with `tsupport φ ⊆ ball 0 1` by `y ↦ φ (t⁻¹ • (x - y))` for `t > 0`
places its topological support inside `ball x t`. -/
theorem tsupport_dilate_subset {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Zero F]
    {φ : E → F} (hsupp : tsupport φ ⊆ ball 0 1) (x : E) {t : ℝ} (ht : 0 < t) :
    tsupport (fun y => φ (t⁻¹ • (x - y))) ⊆ ball x t := by
  have hpre : tsupport (fun y => φ (t⁻¹ • (x - y))) ⊆
      (fun y : E => t⁻¹ • (x - y)) ⁻¹' tsupport φ :=
    closure_minimal (fun y hy => subset_tsupport φ hy)
      ((isClosed_tsupport φ).preimage (continuous_const.smul (continuous_const.sub continuous_id)))
  intro y hy
  have hmem := hsupp (hpre hy)
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
    inv_mul_lt_iff₀ ht, mul_one] at hmem
  rwa [mem_ball, dist_comm, dist_eq_norm]

section Complete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient of the dilated and reflected profile `z ↦ φ (t⁻¹ • (x - z))`. No differentiability
hypothesis or positivity of `t` is needed. -/
theorem gradient_dilate (φ : E → ℝ) (x : E) (t : ℝ) (y : E) :
    ∇ (fun z => φ (t⁻¹ • (x - z))) y = (-t⁻¹) • ∇ φ (t⁻¹ • (x - y)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [gradient]
  · apply (InnerProductSpace.toDual ℝ E).injective
    simp only [toDual_gradient, map_smul]
    by_cases hφ : DifferentiableAt ℝ φ (t⁻¹ • (x - y))
    · have h1 : HasFDerivAt (fun z : E => t⁻¹ • (x - z))
          ((-t⁻¹) • ContinuousLinearMap.id ℝ E) y := by
        have hsub : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
          simpa using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
        simpa [neg_smul, smul_neg] using hsub.fun_const_smul t⁻¹
      change fderiv ℝ (φ ∘ fun z : E => t⁻¹ • (x - z)) y = _
      rw [(hφ.hasFDerivAt.comp y h1).fderiv]
      ext v; simp
    · have hnd : ¬ DifferentiableAt ℝ (fun z => φ (t⁻¹ • (x - z))) y := fun hd => hφ <| by
        have hy : x - t • (t⁻¹ • (x - y)) = y := by simp [smul_smul, ht]
        refine ((hy ▸ hd).comp (t⁻¹ • (x - y))
          ((differentiableAt_const x).sub (differentiableAt_id.const_smul t))).congr_of_eventuallyEq
          (.of_forall fun w => by simp [smul_smul, ht])
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hφ,
        smul_zero]

/-- Integration by parts on an open set `Ω` for a solenoidal vector field `V` paired with a `C¹`
potential `π` on `Ω` and a `C¹` compactly supported test function `ψ` with `tsupport ψ ⊆ Ω`,
subtracting any constant `c : ℝ`. -/
theorem integral_mul_inner_gradient_eq_neg_of_isSolenoidalOn [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) {Ω : Opens E} {V : E → E}
    (hVdiv : IsSolenoidalOn μ Ω V) {π ψ : E → ℝ} (hπ : ContDiffOn ℝ 1 π Ω)
    (hψ : ContDiff ℝ 1 ψ) (hψ_cs : HasCompactSupport ψ) (hψ_supp : tsupport ψ ⊆ Ω) (c : ℝ) :
    ∫ y, ψ y * ⟪V y, ∇ π y⟫ ∂μ = -∫ y, (π y - c) * ⟪V y, ∇ ψ y⟫ ∂μ := by
  by_cases hfd : FiniteDimensional ℝ E
  · have h := (hVdiv.hasWeakDivergenceOn_contDiffOn_smul
      (hπ.sub (contDiffOn_const (c := c)))).integral_inner_gradient_eq_neg_integral_mul_of_contDiff
      hψ hψ_cs hψ_supp
    have hgrad : ∀ y, ∇ (fun z => π z - c) y = ∇ π y := fun y => by
      simpa only [sub_eq_add_neg] using gradient_add_const (-c) (f := π) (x := y)
    simp only [hgrad, real_inner_smul_left] at h; simp_rw [real_inner_comm (V _)] at h; linarith
  · obtain rfl := (hψ_cs.eq_zero_or_finiteDimensional ℝ hψ.continuous).resolve_right hfd
    simp [gradient]

/-- Ball-integral estimate obtained by integrating a dilated `C¹` profile against `⟪V, ∇ π⟫` by
parts on an open set `Ω` containing `ball x t` for a solenoidal vector field `V`, subtracting
any constant `c : ℝ`. -/
theorem enorm_integral_dilate_inner_gradient_le [ProperSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) {Ω : Opens E} {V : E → E}
    (hVdiv : IsSolenoidalOn μ Ω V) {π : E → ℝ} (hπ : ContDiffOn ℝ 1 π Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball 0 1)
    {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) (x : E) {t : ℝ} (ht : 0 < t) (hball : ball x t ⊆ Ω)
    (c : ℝ) :
    ‖∫ y, φ (t⁻¹ • (x - y)) * ⟪V y, ∇ π y⟫ ∂μ‖ₑ ≤
      ENNReal.ofReal (t⁻¹ * M) * ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set φt : E → ℝ := fun y => φ (t⁻¹ • (x - y))
  have hφt_cd : ContDiff ℝ 1 φt := hφ.comp (contDiff_const.smul (contDiff_const.sub contDiff_id))
  have hφt_supp : tsupport φt ⊆ ball x t := tsupport_dilate_subset hsupp x ht
  have hφt_cs : HasCompactSupport φt := (isCompact_closedBall x t).of_isClosed_subset
    (isClosed_tsupport φt) (hφt_supp.trans ball_subset_closedBall)
  have hset_eq : ∫ y, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ =
      ∫ y in ball x t, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [gradient_of_notMem_tsupport (fun h => hy (hφt_supp h)), inner_zero_right, mul_zero]).symm
  rw [integral_mul_inner_gradient_eq_neg_of_isSolenoidalOn μ hVdiv hπ hφt_cd hφt_cs
    (hφt_supp.trans hball) c, eNorm_neg, hset_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 ht.le) hM0), norm_mul, Real.norm_eq_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hgrad : ‖∇ φt y‖ ≤ t⁻¹ * M := by
    rw [gradient_dilate, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 ht)]
    exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 ht.le)
  calc ‖π y - c‖ * |⟪V y, ∇ φt y⟫|
      ≤ ‖π y - c‖ * (‖V y‖ * (t⁻¹ * M)) := by
        gcongr; exact (abs_real_inner_le_norm _ _).trans (by gcongr)
    _ = t⁻¹ * M * (‖V y‖ * ‖π y - c‖) := by ring

end Complete

/-- Ball-integral estimate for the `L¹`-normalized dilated profile
`y ↦ (t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • (x - y))` paired with `⟪V, ∇ π⟫` on an open set `Ω`
containing `ball x t`. -/
theorem enorm_integral_inv_pow_finrank_dilate_inner_gradient_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) {Ω : Opens E} {V : E → E} (hVdiv : IsSolenoidalOn μ Ω V) {π : E → ℝ}
    (hπ : ContDiffOn ℝ 1 π Ω) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball 0 1)
    {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) (x : E) {t : ℝ} (ht : 0 < t) (hball : ball x t ⊆ Ω) (c : ℝ) :
    ‖∫ y, ((t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • (x - y))) * ⟪V y, ∇ π y⟫ ∂μ‖ₑ ≤
      ENNReal.ofReal ((t ^ (finrank ℝ E + 1))⁻¹ * M) *
        ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ := by
  have htn : 0 ≤ (t ^ finrank ℝ E)⁻¹ := inv_nonneg.2 (pow_nonneg ht.le _)
  simp_rw [mul_assoc]
  rw [integral_const_mul, ← smul_eq_mul, eNorm_smul, Real.eNorm_of_nonneg htn]
  refine (mul_le_mul_right (enorm_integral_dilate_inner_gradient_le μ hVdiv hπ hφ hsupp hM
    x ht hball c) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul htn, ← mul_assoc, ← mul_inv, ← pow_succ]

end TauCeti
