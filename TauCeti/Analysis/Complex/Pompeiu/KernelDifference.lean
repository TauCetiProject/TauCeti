/-
Copyright (c) 2026 The Tau Ceti contributors, Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.ComplexRotation

/-!
# The difference of two planar Cauchy kernels in `L^q`

The inverse-distance singularity at each pole is locally in `L^q` for `q < 2`. Subtracting
the kernels gives inverse-square decay at infinity, which is in `L^q` there for `1 < q`.
An affine change of variables reduces the seminorm to that of the difference with poles at
`0` and `1`.

## References

* Li and Zhong, §11.1, equations (11.5)–(11.6), as formalized in
  [Wu Xiaobin's quasiconformal analysis development](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch02/S11_IntegralOperators.lean#L605).
-/

public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

private theorem measurable_sub_inv_sub_inv (z w : ℂ) :
    Measurable (fun x : ℂ ↦ (z - x)⁻¹ - (w - x)⁻¹) := by
  fun_prop

private theorem integrableOn_norm_sub_inv_sub_inv_one_rpow_compl {q : ℝ} (hq : 1 < q) :
    IntegrableOn (fun x : ℂ ↦ ‖(0 - x)⁻¹ - (1 - x)⁻¹‖ ^ q) (closedBall 0 2)ᶜ := by
  have hpow : IntegrableOn (fun x : ℂ ↦ ‖x‖ ^ (-2 * q)) (closedBall 0 2)ᶜ :=
    (integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) (by norm_num)).2
      (by rw [Complex.finrank_real_complex]; push_cast; linarith)
  refine (hpow.const_mul (2 ^ q)).mono
    ((measurable_sub_inv_sub_inv 0 1).norm.pow_const q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall.compl] with x hx
  have hx₂ : 2 < ‖x‖ := lt_of_not_ge (mem_closedBall_zero_iff.not.1 hx)
  have hx₀ : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx₀
  have hx₁ : x ≠ 1 := by
    rintro rfl
    norm_num at hx₂
  have hhalf : ‖x‖ / 2 ≤ ‖1 - x‖ := by
    have h := norm_sub_le (1 : ℂ) (1 - x)
    rw [sub_sub_cancel, norm_one] at h
    linarith
  have hbound : ‖(0 - x)⁻¹ - (1 - x)⁻¹‖ ≤ 2 * (‖x‖ ^ (2 : ℕ))⁻¹ := by
    rw [inv_sub_inv (sub_ne_zero.mpr hx₀.symm) (sub_ne_zero.mpr hx₁.symm),
      show 1 - x - (0 - x) = (1 : ℂ) by ring, norm_div, norm_one, norm_mul,
      norm_sub_rev 0 x, sub_zero]
    have hpos : 0 < ‖1 - x‖ := by linarith
    rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hxpos hpos) (by positivity), pow_two]
    nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hhalf)]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine (Real.rpow_le_rpow (norm_nonneg _) hbound (by linarith)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul (by positivity)]
  norm_num

private theorem memLp_sub_inv_sub_inv_zero_one {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2) :
    MemLp (fun x : ℂ ↦ (0 - x)⁻¹ - (1 - x)⁻¹) (ENNReal.ofReal q) volume := by
  have hq : 0 < q := by linarith
  have hq₀ := (ENNReal.ofReal_pos.mpr hq).ne'
  have hq₂' : ENNReal.ofReal q < 2 := by
    exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).2 hq₂
  have hlocal (w : ℂ) :
      MemLp (fun x : ℂ ↦ (w - x)⁻¹) (ENNReal.ofReal q) (volume.restrict (closedBall 0 2)) := by
    have hk := (memLp_truncatedCauchyKernel hq₂' (‖w‖ + 2)).comp_measurePreserving
      (volume.measurePreserving_sub_left w)
    refine (memLp_congr_ae ?_).1 (hk.restrict (closedBall 0 2))
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall] with x hx
    change truncatedCauchyKernel (‖w‖ + 2) (w - x) = (w - x)⁻¹
    rw [truncatedCauchyKernel_def, indicator_of_mem]
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (norm_sub_le w x).trans (add_le_add le_rfl hx)
  have hnear := (integrable_norm_rpow_iff
    ((measurable_sub_inv_sub_inv 0 1).aestronglyMeasurable) hq₀ ENNReal.ofReal_ne_top).2
      ((hlocal 0).sub (hlocal 1))
  apply (integrable_norm_rpow_iff ((measurable_sub_inv_sub_inv 0 1).aestronglyMeasurable)
    hq₀ ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal hq.le]
  have hnear' : IntegrableOn (fun x : ℂ ↦ ‖(0 - x)⁻¹ - (1 - x)⁻¹‖ ^ q) (closedBall 0 2) := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal hq.le] using hnear
  exact integrableOn_univ.mp <| (union_compl_self (closedBall (0 : ℂ) 2)) ▸
    hnear'.union (integrableOn_norm_sub_inv_sub_inv_one_rpow_compl hq₁)

/-- The seminorm of the difference of two Cauchy kernels is that of the unit-separation
difference times the distance between the poles to the power `2 / q.toReal - 1`. -/
theorem eLpNorm_sub_inv_sub_inv {z w : ℂ} (hzw : z ≠ w) (q : ℝ≥0∞) :
    eLpNorm (fun x : ℂ ↦ (z - x)⁻¹ - (w - x)⁻¹) q volume =
      ENNReal.ofReal (‖z - w‖ ^ (2 / q.toReal - 1)) *
        eLpNorm (fun x : ℂ ↦ (0 - x)⁻¹ - (1 - x)⁻¹) q volume := by
  let a := w - z
  let r := ‖a‖
  let c : ℂ := a⁻¹ * (r : ℂ)
  let u : ℂ → ℂ := fun x ↦ (0 - x)⁻¹ - (1 - x)⁻¹
  let v : ℂ → ℂ := fun x ↦ c • u (c • x)
  have ha : a ≠ 0 := sub_ne_zero.mpr hzw.symm
  have hr : 0 < r := norm_pos_iff.2 ha
  have hc : ‖c‖ = 1 := by
    rw [show c = a⁻¹ * (r : ℂ) from rfl, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ hr.ne'
  have hcoef : r⁻¹ • c = a⁻¹ := by
    rw [Complex.real_smul, Complex.ofReal_inv]
    dsimp [c]
    rw [mul_comm a⁻¹ (r : ℂ), ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
  have hfun : (fun x : ℂ ↦ (z - x)⁻¹ - (w - x)⁻¹) =
      fun x : ℂ ↦ (1 * r ^ (-1 : ℝ)) • v (r⁻¹ • (x - z)) := by
    funext x
    have harg : c • (r⁻¹ • (x - z)) = a⁻¹ * (x - z) := by
      rw [smul_comm, ← smul_assoc, hcoef, smul_eq_mul]
    have hz : z - x = a * (0 - a⁻¹ * (x - z)) := by
      rw [mul_sub, mul_zero, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      ring
    have hw : w - x = a * (1 - a⁻¹ * (x - z)) := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      dsimp [a]
      ring
    rw [one_mul, Real.rpow_neg_one, show v (r⁻¹ • (x - z)) =
      c • u (c • (r⁻¹ • (x - z))) from rfl, harg, ← smul_assoc, hcoef, smul_eq_mul, mul_sub]
    simpa only [u, mul_inv] using congrArg₂ (fun b d : ℂ ↦ b⁻¹ - d⁻¹) hz hw
  have hu : AEStronglyMeasurable u (volume : Measure ℂ) :=
    (measurable_sub_inv_sub_inv 0 1).aestronglyMeasurable
  have hv : eLpNorm v q volume = eLpNorm u q volume := by
    change eLpNorm (c • (u ∘ fun x : ℂ ↦ c • x)) q volume = _
    rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving hu
      ((volume : Measure ℂ).measurePreserving_smul_of_norm_eq_one hc),
      ← ofReal_norm, hc, ENNReal.ofReal_one, one_mul]
  rw [hfun, Measure.eLpNorm_smul_comp_inv_smul_sub volume v zero_le_one hr (-1) z q, hv,
    one_mul, Complex.finrank_real_complex, Nat.cast_ofNat]
  have hrev : r = ‖z - w‖ := norm_sub_rev w z
  rw [hrev, add_comm (-1), ← sub_eq_add_neg]

/-- For `1 < q < 2`, the difference of any two planar Cauchy kernels is in `L^q`. -/
theorem memLp_sub_inv_sub_inv {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2) (z w : ℂ) :
    MemLp (fun x : ℂ ↦ (z - x)⁻¹ - (w - x)⁻¹) (ENNReal.ofReal q) volume := by
  rcases eq_or_ne z w with rfl | hzw
  · simpa only [sub_self, Pi.zero_def] using
      (MemLp.zero : MemLp (0 : ℂ → ℂ) (ENNReal.ofReal q) volume)
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (by linarith))]
  rw [eLpNorm_sub_inv_sub_inv hzw]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (memLp_sub_inv_sub_inv_zero_one hq₁ hq₂).eLpNorm_lt_top

end TauCeti
