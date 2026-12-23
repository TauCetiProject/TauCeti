/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.Affine
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz

/-!
# Foundational estimates for the Coifman–Lions–Meyer–Semmes div–curl lemma

Ball-integral bounds, obtained by integrating by parts against a solenoidal vector field on an
open set (`TauCeti.IsSolenoidalOn.integral_mul_inner_gradient_eq_neg`), underlying the
Coifman–Lions–Meyer–Semmes (1993) div–curl lemma (J. Math. Pures Appl. (9) 72 (1993), 247–286).
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} {V : E → E}

/-- Ball-integral estimate obtained by integrating `y ↦ φ (t⁻¹ • (x - y))` at scale `t > 0`
against `⟪V, ∇ π⟫` by parts on an open set `Ω` containing `ball x t` for a solenoidal vector
field `V`, subtracting any constant `c : ℝ`. -/
theorem IsSolenoidalOn.enorm_integral_comp_inv_smul_sub_mul_inner_gradient_le [ProperSpace E]
    (hVdiv : IsSolenoidalOn μ Ω V) {π : E → ℝ} (hπ : ContDiffOn ℝ 1 π Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball 0 1)
    {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) (x : E) {t : ℝ} (ht : 0 < t) (hball : ball x t ⊆ Ω)
    (c : ℝ) :
    ‖∫ y, φ (t⁻¹ • (x - y)) * ⟪V y, ∇ π y⟫ ∂μ‖ₑ ≤
      ENNReal.ofReal (t⁻¹ * M) * ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ := by
  set φt : E → ℝ := fun y => φ (t⁻¹ • (x - y))
  have hφt_cd : ContDiff ℝ 1 φt := hφ.comp (contDiff_const.smul (contDiff_const.sub contDiff_id))
  have hφt_supp : tsupport φt ⊆ ball x t := fun y hy => by
    have hmem := hsupp (tsupport_comp_subset_preimage φ (f := fun z : E => t⁻¹ • (x - z))
      (continuous_const.smul (continuous_const.sub continuous_id)) hy)
    simpa only [mul_one] using mem_ball_comm.mp ((inv_smul_sub_mem_ball_zero_iff ht).mp hmem)
  have hφt_cs : HasCompactSupport φt := (isCompact_closedBall x t).of_isClosed_subset
    (isClosed_tsupport φt) (hφt_supp.trans ball_subset_closedBall)
  have hset_eq : ∫ y, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ =
      ∫ y in ball x t, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [gradient_of_notMem_tsupport (fun h => hy (hφt_supp h)), inner_zero_right, mul_zero]).symm
  rw [hVdiv.integral_mul_inner_gradient_eq_neg hπ hφt_cd hφt_cs (hφt_supp.trans hball) c,
    eNorm_neg, hset_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  have hgrad : ‖∇ φt y‖ ≤ t⁻¹ * M := by
    rw [gradient_comp_smul_sub_left, norm_neg, norm_smul, conj_trivial,
      Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 ht.le)
  have hg : ‖∇ φt y‖ₑ ≤ ENNReal.ofReal (t⁻¹ * M) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hgrad
  rw [eNorm_mul]
  grw [eNorm_inner_le_eNorm, hg]
  exact le_of_eq (by ac_rfl)

/-- Ball-integral estimate for the rescaled profile
`y ↦ (t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • (x - y))` at scale `t > 0` paired with `⟪V, ∇ π⟫` on an open
set `Ω` containing `ball x t`. The factor `(t ^ finrank ℝ E)⁻¹` is the standard `L¹` dilation
scaling for an additive Haar measure, but the estimate holds for an arbitrary measure `μ`. -/
theorem IsSolenoidalOn.enorm_integral_inv_pow_finrank_mul_comp_inv_smul_sub_le
    [FiniteDimensional ℝ E] (hVdiv : IsSolenoidalOn μ Ω V) {π : E → ℝ} (hπ : ContDiffOn ℝ 1 π Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball 0 1)
    {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) (x : E) {t : ℝ} (ht : 0 < t) (hball : ball x t ⊆ Ω)
    (c : ℝ) :
    ‖∫ y, ((t ^ finrank ℝ E)⁻¹ * φ (t⁻¹ • (x - y))) * ⟪V y, ∇ π y⟫ ∂μ‖ₑ ≤
      ENNReal.ofReal ((t ^ (finrank ℝ E + 1))⁻¹ * M) *
        ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ := by
  have htn : 0 ≤ (t ^ finrank ℝ E)⁻¹ := inv_nonneg.2 (pow_nonneg ht.le _)
  simp_rw [mul_assoc]
  rw [integral_const_mul, ← smul_eq_mul, eNorm_smul, Real.eNorm_of_nonneg htn]
  refine (mul_le_mul_right (hVdiv.enorm_integral_comp_inv_smul_sub_mul_inner_gradient_le hπ hφ
    hsupp hM x ht hball c) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul htn]
  congr 2
  rw [← mul_assoc, ← mul_inv, ← pow_succ]

end TauCeti
