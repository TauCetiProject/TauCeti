/-
Copyright (c) 2026 The Tau Ceti contributors, Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.TypeStar
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Global Hölder estimate for the planar Cauchy transform of `Lᵖ` data

For finite `p > 2`, compactly supported `Lᵖ` data give an integrable Cauchy integrand at
every evaluation point (`HasCompactSupport.integrable_sub_inv_smul_of_memLp`).
The difference of two values of the native Cauchy transform is bounded by the `Lᵖ` norm
times the distance to the power `1 - 2 / p`, with a constant depending only on `p`
(`TauCeti.exists_nonneg_norm_cauchyTransform_sub_le`). This inequality holds for all `Lᵖ` data
under Mathlib's integral convention. The two integrands can differ by an integrable function
even when each is nonintegrable, in which case both integrals are zero. A noncomplete codomain
also gives zero integrals under the native convention.

## References

* Li and Zhong, Lemma 11.2, as formalized in
  [Wu Xiaobin's quasiconformal analysis development](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch02/S11_IntegralOperators.lean#L821).
-/

public noncomputable section

open MeasureTheory Function
open scoped ENNReal

namespace TauCeti

private theorem conjExponent_lt_two {p : ℝ} (hp : 2 < p) : Real.conjExponent p < 2 := by
  rw [Real.conjExponent, div_lt_iff₀ (by linarith)]
  linarith

/-- The planar Cauchy integrand of compactly supported `Lᵖ` data is integrable at each pole
for every finite `p > 2`. -/
theorem _root_.HasCompactSupport.integrable_sub_inv_smul_of_memLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F}
    (hc : HasCompactSupport f) {p : ℝ} (hp : 2 < p)
    (hf : MemLp f (ENNReal.ofReal p) volume) (z : ℂ) :
    Integrable (fun x ↦ (z - x)⁻¹ • f x) volume := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  let : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hpq.ennrealOfReal
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  exact TauCeti.integrable_sub_inv_smul_of_memLp
    (ENNReal.ofReal_lt_ofNat.2 (conjExponent_lt_two hp)) hf ((subset_tsupport f).trans hR) z

/-- **Global Hölder estimate for the planar Cauchy transform.** For `p > 2` and `Lᵖ` data,
the Hölder exponent is `1 - 2 / p` under the native Bochner integral convention. The constant
depends only on `p`. Compact support gives separately the integrability of each Cauchy integrand
via `HasCompactSupport.integrable_sub_inv_smul_of_memLp`. -/
theorem exists_nonneg_norm_cauchyTransform_sub_le {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F},
      MemLp f (ENNReal.ofReal p) volume →
        ∀ z w : ℂ, ‖cauchyTransform f z - cauchyTransform f w‖ ≤
          C * lpNorm f (ENNReal.ofReal p) volume * ‖z - w‖ ^ (1 - 2 / p) := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  let : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) := hpq.symm.ennrealOfReal
  let K := lpNorm (fun x : ℂ ↦ (0 - x)⁻¹ - (1 - x)⁻¹) (ENNReal.ofReal q) volume
  have hC : 0 ≤ Real.pi⁻¹ * K := mul_nonneg (by positivity) lpNorm_nonneg
  refine ⟨Real.pi⁻¹ * K, hC, ?_⟩
  intro F _ _ f hf z w
  rcases eq_or_ne z w with rfl | hzw
  · simp only [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hC lpNorm_nonneg)
      (Real.rpow_nonneg (by positivity) _)
  have hmeas (a : ℂ) : AEStronglyMeasurable (fun x ↦ (a - x)⁻¹ • f x) volume :=
    ((measurable_const.sub measurable_id).inv.aestronglyMeasurable).smul hf.aestronglyMeasurable
  have hk := memLp_sub_inv_sub_inv hpq.symm.lt (conjExponent_lt_two hp) z w
  have hsub := TauCeti.MeasureTheory.enorm_integral_sub_integral_le_lintegral_enorm_sub
    (hmeas z) (hmeas w)
  simp only [← sub_smul] at hsub
  have hLp : eLpNorm (fun x : ℂ ↦ ((z - x)⁻¹ - (w - x)⁻¹) • f x) 1 volume ≤
      eLpNorm (fun x : ℂ ↦ (z - x)⁻¹ - (w - x)⁻¹) (ENNReal.ofReal q) volume *
      eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_smul_le_mul_eLpNorm hk.aestronglyMeasurable hf.aestronglyMeasurable
  have hbound := ENNReal.toReal_mono (ENNReal.mul_ne_top hk.eLpNorm_ne_top hf.eLpNorm_ne_top)
    (hsub.trans (lintegral_eNorm_le_eLpNorm_one.trans hLp))
  rw [toReal_eNorm, ENNReal.toReal_mul] at hbound
  have hexp : 2 / q - 1 = 1 - 2 / p := by
    have h := hpq.inv_add_inv_eq_inv
    simp only [inv_one] at h
    simp only [div_eq_mul_inv]
    linarith
  rw [cauchyTransform_apply, cauchyTransform_apply, ← smul_sub, norm_pi_inv_smul]
  refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr Real.pi_pos.le)).trans_eq ?_
  rw [eLpNorm_sub_inv_sub_inv hzw, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hpq.symm.nonneg, hexp, toReal_eLpNorm, toReal_eLpNorm]
  simp only [K]
  ring

end TauCeti
