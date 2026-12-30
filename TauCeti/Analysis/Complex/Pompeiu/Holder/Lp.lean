/-
Copyright (c) 2026 The Tau Ceti contributors, Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Basic.Real.ConjExponents
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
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

Since the exponent `1 - 2 / p` is less than one, the curves `z ↦ z + b + T g z` leave every bounded
set as `z → ∞`, uniformly for `g` in a bounded set of `Lᵖ` with `T g 0` bounded
(`TauCeti.exists_forall_lt_norm_add_cauchyTransform`).

Suppose that `‖h‖_p` is at most a multiple of `ρ^(2/p)`, which is the scaling of bounded data
supported in a disc of radius `ρ`, and that in addition `‖h‖₂` has a bound independent of `ρ`, which
does not follow from boundedness and the support condition. Then interpolation between the two norms
bounds `T h(z) - T h(w)` for `‖z - w‖ ≥ ρ` by a multiple of `‖z - w‖^(1/2)` which does not depend on
`ρ` (`TauCeti.exists_nonneg_norm_cauchyTransform_sub_le_rpow`).

## References

* Li and Zhong, Lemma 11.2, as formalized in
  [Wu Xiaobin's quasiconformal analysis development](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch02/S11_IntegralOperators.lean#L821).
-/

public noncomputable section

open MeasureTheory Function Filter
open scoped ENNReal

namespace TauCeti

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
  set K := lpNorm (fun x : ℂ ↦ (0 - x)⁻¹ - (1 - x)⁻¹) (ENNReal.ofReal q) volume with hK
  have hC : 0 ≤ Real.pi⁻¹ * K := by
    rw [hK]
    exact mul_nonneg (by positivity) lpNorm_nonneg
  refine ⟨Real.pi⁻¹ * K, hC, ?_⟩
  intro F _ _ f hf z w
  rcases eq_or_ne z w with rfl | hzw
  · simp only [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hC lpNorm_nonneg)
      (Real.rpow_nonneg (by positivity) _)
  have hmeas (a : ℂ) : AEStronglyMeasurable (fun x ↦ (a - x)⁻¹ • f x) volume :=
    ((measurable_const.sub measurable_id).inv.aestronglyMeasurable).smul hf.aestronglyMeasurable
  have hk := memLp_sub_inv_sub_inv hpq.symm.lt (Real.conjExponent_lt_two hp) z w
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
  rw [eLpNorm_sub_inv_sub_inv hzw]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpq.symm.nonneg, hexp,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), toReal_eLpNorm, ← hK]
  ring

/-- **Growth of the Cauchy transform from two norms.** Let `p > 2`. If `‖h‖₂ ≤ A` and
`‖h‖_p ≤ B ρ^(2/p)`, then `‖T h(z) - T h(w)‖ ≤ C (A B)^(1/2) ‖z - w‖^(1/2)` for `‖z - w‖ ≥ ρ`,
with a constant `C` depending only on `p`. The factor `ρ^(2/p)` is absorbed by interpolating half
way between the two norms. -/
theorem exists_nonneg_norm_cauchyTransform_sub_le_rpow {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {h : ℂ → F}
      {A B ρ : ℝ}, 0 < ρ → 0 ≤ A → 0 ≤ B → eLpNorm h 2 volume ≤ ENNReal.ofReal A →
      eLpNorm h (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (B * ρ ^ (2 / p)) →
      ∀ z w, ρ ≤ ‖z - w‖ → ‖cauchyTransform h z - cauchyTransform h w‖ ≤
        C * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) * ‖z - w‖ ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  -- The exponent half way between `2` and `p`.
  set s : ℝ := (1 / 4 + 1 / (2 * p))⁻¹ with hs
  have hsinv : s⁻¹ = 1 / 4 + 1 / (2 * p) := inv_inv _
  have hs2 : 2 < s := by
    have : 1 / (2 * p) < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    rw [hs, lt_inv_comm₀ two_pos (by positivity)]
    linarith
  have hθ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hexp : (ENNReal.ofReal s)⁻¹ = ENNReal.ofReal (1 - 1 / 2) * 2⁻¹ +
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal p)⁻¹ := by
    refine inv_eq_of_inv_toReal_eq (by simpa using two_pos.trans hs2) two_ne_zero
      (by simpa using hp0) hθ ?_
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofNat,
      hsinv]
    ring
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_norm_cauchyTransform_sub_le hs2
  refine ⟨C, hC0, fun {F _ _ h A B ρ} hρ hA hB hhA hhB z w hz ↦ ?_⟩
  have hle := eLpNorm_le_ofReal_rpow_mul_rpow hθ hexp hA (by positivity) hhA hhB
  have hhs : MemLp h (ENNReal.ofReal s) volume := (memLp_iff_eLpNorm_of_ne_zero
    (by simpa using two_pos.trans hs2)).2 (hle.trans_lt ENNReal.ofReal_lt_top)
  have hz0 : 0 < ‖z - w‖ := hρ.trans_le hz
  have hlp : lpNorm h (ENNReal.ofReal s) volume ≤
      A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * ‖z - w‖ ^ (1 / p) := by
    rw [← toReal_eLpNorm]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hle).trans ?_
    have hpow : (B * ρ ^ (2 / p)) ^ (1 / 2 : ℝ) = B ^ (1 / 2 : ℝ) * ρ ^ (1 / p) := by
      rw [Real.mul_rpow hB (by positivity), ← Real.rpow_mul hρ.le]
      congr 2
      ring
    rw [hpow, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc]
    gcongr
  have hsum : 1 / p + (1 - 2 / s) = 1 / 2 := by
    rw [div_eq_mul_inv 2 s, hsinv]
    ring
  calc _ ≤ C * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * ‖z - w‖ ^ (1 / p)) * ‖z - w‖ ^ (1 - 2 / s) :=
        (hC hhs z w).trans (by gcongr)
    _ = C * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) *
        (‖z - w‖ ^ (1 / p) * ‖z - w‖ ^ (1 - 2 / s)) := by ring
    _ = _ := by rw [← Real.rpow_add hz0, hsum]

/-- The curves `z + b + T g`, with `g` in a bounded set of `Lᵖ`, `p > 2`, and `T g 0` bounded, leave
every bounded set uniformly as `z → ∞`. -/
theorem exists_forall_lt_norm_add_cauchyTransform {p : ℝ} (hp : 2 < p) (b : ℂ) (M ρ : ℝ) :
    ∃ R : ℝ, ∀ g : ℂ → ℂ, ∀ hg : MemLp g (ENNReal.ofReal p) volume,
      ‖hg.toLp g‖ ≤ M → ‖cauchyTransform g 0‖ ≤ M → ∀ z, R ≤ ‖z‖ →
        ρ < ‖z + b + cauchyTransform g z‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_norm_cauchyTransform_sub_le hp
  have hp0 : 0 < 2 / p := by positivity
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((eventually_const_mul_rpow_le_rpow
    (by linarith : 1 - 2 / p < 1) (2 * (C * M))).and (eventually_gt_atTop (2 * (ρ + ‖b‖ + M))))
  refine ⟨R, fun g hg hgM hg0 z hz ↦ ?_⟩
  have h1 := hC hg z 0
  have h2 : lpNorm g (ENNReal.ofReal p) volume ≤ M := by
    rwa [← toReal_eLpNorm, ← Lp.norm_toLp g hg]
  have h3 : ‖cauchyTransform g z - cauchyTransform g 0‖ ≤ C * M * ‖z‖ ^ (1 - 2 / p) := by
    rw [sub_zero] at h1
    exact h1.trans (by gcongr)
  obtain ⟨h4, h5⟩ := hR ‖z‖ hz
  rw [Real.rpow_one, mul_assoc] at h4
  have h6 : ‖z‖ ≤ ‖z + b + cauchyTransform g z‖ + ‖b‖ + ‖cauchyTransform g 0‖ +
      ‖cauchyTransform g z - cauchyTransform g 0‖ := by
    calc ‖z‖ = ‖(z + b + cauchyTransform g z) - b - cauchyTransform g 0 -
          (cauchyTransform g z - cauchyTransform g 0)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by
          gcongr
          exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _))
  linarith

end TauCeti
