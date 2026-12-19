/-
Copyright (c) 2026 The Tau Ceti contributors, Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Complex.Pompeiu.KernelDifference
import TauCeti.MeasureTheory.Function.Holder

/-!
# Global Hölder estimate for the planar Cauchy transform of `Lᵖ` data

For finite `p > 2` the difference of two values of the Cauchy transform of compactly
supported `Lᵖ` data is bounded by the `Lᵖ` norm times the distance between the poles to the
power `1 - 2 / p`, with a constant depending only on `p`. The pointwise theory gives integrable
kernel-data products at both poles, so Hölder's inequality bounds the difference by the product
of the data norm and the global seminorm of the difference kernel. In a complete codomain
the transform uses those Bochner integrals. The statement follows the native transform
convention, which assigns zero to the integral in a noncomplete codomain.

## References

* Li and Zhong, Lemma 11.2, as formalized in
  [Wu Xiaobin's quasiconformal analysis development](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch02/S11_IntegralOperators.lean#L821).
-/

public noncomputable section

open MeasureTheory Function
open scoped ENNReal

namespace TauCeti


/-- **Global Hölder estimate for the planar Cauchy transform.** For `p > 2` and compactly
supported `Lᵖ` data, the Cauchy integrand is integrable at every evaluation point and the
Hölder exponent is `1 - 2 / p`. The constant depends only on `p` and is uniform over the
support and the two evaluation points. -/
theorem exists_nonneg_norm_cauchyTransform_sub_le {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F},
      MemLp f (ENNReal.ofReal p) volume → HasCompactSupport f →
        (∀ z : ℂ, Integrable (fun x ↦ (z - x)⁻¹ • f x) volume) ∧
        ∀ z w : ℂ, ‖cauchyTransform f z - cauchyTransform f w‖ ≤
          C * lpNorm f (ENNReal.ofReal p) volume * ‖z - w‖ ^ (1 - 2 / p) := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  have hq : q < 2 := by
    rw [hpq.conjugate_eq, div_lt_iff₀ (by linarith)]
    linarith
  let K := lpNorm (fun x : ℂ ↦ (0 - x)⁻¹ - (1 - x)⁻¹) (ENNReal.ofReal q) volume
  have hC : 0 ≤ Real.pi⁻¹ * K := mul_nonneg (by positivity) lpNorm_nonneg
  refine ⟨Real.pi⁻¹ * K, hC, ?_⟩
  intro F _ _ f hf hc
  let : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hpq.ennrealOfReal
  have hq' : ENNReal.ofReal q < 2 := by
    exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).2 hq
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hInt := integrable_sub_inv_smul_of_memLp hq' hf ((subset_tsupport f).trans hR)
  refine ⟨hInt, fun z w ↦ ?_⟩
  rcases eq_or_ne z w with rfl | hzw
  · simp only [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hC lpNorm_nonneg)
      (Real.rpow_nonneg (by positivity) _)
  have hexp : 2 / q - 1 = 1 - 2 / p := by
    have h := hpq.inv_add_inv_eq_inv
    simp only [inv_one] at h
    simp only [div_eq_mul_inv]
    linarith
  let : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) := hpq.symm.ennrealOfReal
  have hk := memLp_sub_inv_sub_inv hpq.symm.lt hq z w
  have hbound := ENNReal.toReal_mono (ENNReal.mul_ne_top hk.eLpNorm_ne_top hf.eLpNorm_ne_top)
    (enorm_integral_smul_le (p := ENNReal.ofReal q) (q := ENNReal.ofReal p))
  rw [toReal_eNorm, ENNReal.toReal_mul] at hbound
  rw [cauchyTransform_apply, cauchyTransform_apply, ← smul_sub, norm_pi_inv_smul,
    ← integral_sub (hInt z) (hInt w)]
  simp only [← sub_smul]
  refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr Real.pi_pos.le)).trans_eq ?_
  rw [eLpNorm_sub_inv_sub_inv hzw, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hpq.symm.nonneg, hexp, toReal_eLpNorm, toReal_eLpNorm]
  change Real.pi⁻¹ * (_ * K * _) = _
  ring

end TauCeti
