/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Height
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The height function of a PSS plane

On the end of a PSS plane the cylindrical metric `ρ |dw|²`, with `ρ(w) = (1 + |w|²)⁻¹`
(`TauCeti.Floer.PSSPlane.cylindricalWeight`), is that of a half-cylinder, whose coordinate along the
axis is `log |w|` up to a constant factor. This file defines the smooth function

`τ(w) = log (1 + |w|²) / 2` (`TauCeti.Floer.PSSPlane.cylindricalHeight`)

on the whole plane, for which `ρ = e^{-2τ}`, and proves that it is a height function for the
cylindrical metric (`TauCeti.Floer.PSSPlane.isHeight_cylindricalHeight`):

* its gradient is at most `2 √ρ`, since `|w| / (1 + |w|²) ≤ √ρ`;
* `τ(w) ≤ r` gives `|w| ≤ e^r`, so its sublevel sets are compact;
* where `|τ - x| ≤ 1`, the weight is at most `e^{2 - 2x}` and `|w| ≤ e^{x + 1}`, so the area of this
  band is at most `π e⁴`, whatever `x` is.

With the bounded geometry of the weight
(`TauCeti.Floer.PSSPlane.hasBoundedGeometry_cylindricalWeight`) these are the hypotheses on the
metric under which the kernel, the cokernel and the index of a Cauchy–Riemann operator do not depend
on the exponent of the Sobolev space
(`TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_finrank_eq`).

## Main definitions

* `TauCeti.Floer.PSSPlane.cylindricalHeight`: the height `log (1 + |w|²) / 2`.

## Main results

* `TauCeti.Floer.PSSPlane.isHeight_cylindricalHeight`: it is a height function for the cylindrical
  metric of the plane.

## References

* R. Lockhart and R. McOwen, *Elliptic differential operators on noncompact manifolds*, Ann. Scuola
  Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), 409-447, on exponential weights along cylindrical ends.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti.Floer.PSSPlane

/-- The **cylindrical height** `τ(w) = log (1 + |w|²) / 2` of a PSS plane, in the real coordinates
`ℝ × ℝ ≃ ℂ`. On the end it is the coordinate along the axis of the cylinder, up to a factor and a
bounded error, and the cylindrical weight is `e^{-2τ}`. -/
def cylindricalHeight (z : ℝ × ℝ) : ℝ :=
  Real.log (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) / 2

/-- The definition of the cylindrical height. -/
theorem cylindricalHeight_apply (z : ℝ × ℝ) :
    cylindricalHeight z = Real.log (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) / 2 :=
  (rfl)

/-- `e^{2τ} = 1 + |w|²`. -/
theorem exp_two_mul_cylindricalHeight (z : ℝ × ℝ) :
    Real.exp (2 * cylindricalHeight z) = 1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2 := by
  rw [cylindricalHeight_apply, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by positivity)]

/-- The cylindrical weight is `e^{-2τ}`, for the cylindrical height `τ`. -/
theorem cylindricalWeight_eq_exp (z : ℝ × ℝ) :
    cylindricalWeight z = Real.exp (-(2 * cylindricalHeight z)) := by
  rw [Real.exp_neg, exp_two_mul_cylindricalHeight, cylindricalWeight_apply]

/-- The cylindrical height is smooth. -/
theorem contDiff_cylindricalHeight {n : WithTop ℕ∞} : ContDiff ℝ n cylindricalHeight := by
  have h : ContDiff ℝ n fun z : ℝ × ℝ ↦ 1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2 :=
    contDiff_const.add (Complex.equivRealProdCLM.symm.contDiff.norm_sq ℝ)
  rw [funext cylindricalHeight_apply]
  exact (h.log fun z ↦ by positivity).div_const 2

/-- **The cylindrical height has bounded gradient** in the cylindrical metric: `‖dτ‖ ≤ 2 √ρ`. -/
theorem norm_fderiv_cylindricalHeight_le (z : ℝ × ℝ) :
    ‖fderiv ℝ cylindricalHeight z‖ ≤ 2 * √(cylindricalWeight z) := by
  set w := Complex.equivRealProdCLM.symm z
  set r := √(1 + ‖w‖ ^ 2)
  have hr : 0 < r := by positivity
  have hr2 : r ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hw : ‖w‖ ≤ r := Real.le_sqrt_of_sq_le (by linarith)
  have hρ : √(cylindricalWeight z) = r⁻¹ := by rw [cylindricalWeight_apply, Real.sqrt_inv]
  have h := (((Complex.equivRealProdCLM.symm.hasFDerivAt (x := z)).norm_sq.const_add 1).log
    (by positivity)).mul_const (2 : ℝ)⁻¹
  have hτ : cylindricalHeight =
      fun z ↦ Real.log (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) * 2⁻¹ :=
    funext fun z ↦ by rw [cylindricalHeight_apply, div_eq_mul_inv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hd : fderiv ℝ cylindricalHeight z v =
      inner ℝ w (Complex.equivRealProdCLM.symm v) / r ^ 2 := by
    rw [hτ, h.fderiv, hr2]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearEquiv.coe_coe, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hv : |inner ℝ w (Complex.equivRealProdCLM.symm v)| ≤ r * (2 * ‖v‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hw (norm_equivRealProdCLM_symm_le_two_mul v) (norm_nonneg _) hr.le)
  rw [hd, hρ]
  calc _ = |inner ℝ w (Complex.equivRealProdCLM.symm v)| / r ^ 2 := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hr 2)]
    _ ≤ r * (2 * ‖v‖) / r ^ 2 := by gcongr
    _ = 2 * r⁻¹ * ‖v‖ := by field_simp

/-- The points of height at most `r` lie in the disc of radius `e^r`. -/
theorem norm_le_exp_of_cylindricalHeight_le {z : ℝ × ℝ} {r : ℝ} (h : cylindricalHeight z ≤ r) :
    ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp r := by
  refine le_of_sq_le_sq ?_ (Real.exp_pos r).le
  calc _ ≤ Real.exp (2 * cylindricalHeight z) := by rw [exp_two_mul_cylindricalHeight]; linarith
    _ ≤ Real.exp (2 * r) := by gcongr
    _ = Real.exp r ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num

/-- **The bands of the cylindrical height have bounded area** in the cylindrical metric: the area of
`{|τ - x| ≤ 1}` is at most `π e⁴`, for every `x`. -/
theorem areaMeasure_abs_cylindricalHeight_sub_le (x : ℝ) :
    ConformalSobolev.areaMeasure univ cylindricalWeight {z | |cylindricalHeight z - x| ≤ 1} ≤
      ENNReal.ofReal (Real.exp 4) * NNReal.pi := by
  have hc := (contDiff_cylindricalHeight (n := 0)).continuous
  rw [ConformalSobolev.areaMeasure_apply (isClosed_le (by fun_prop) continuous_const).measurableSet,
    inter_univ]
  have hb : ∀ z ∈ {z | |cylindricalHeight z - x| ≤ 1},
      ENNReal.ofReal (cylindricalWeight z) ≤ ENNReal.ofReal (Real.exp (2 - 2 * x)) := fun z hz ↦ by
    rw [cylindricalWeight_eq_exp]
    gcongr
    linarith [(abs_le.1 (mem_ofPred.1 hz)).1]
  have hs : {z | |cylindricalHeight z - x| ≤ 1} ⊆
      Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (x + 1)) := fun z hz ↦
    mem_closedBall_zero_iff.2 (norm_le_exp_of_cylindricalHeight_le
      (by linarith [(abs_le.1 (mem_ofPred.1 hz)).2]))
  calc _ ≤ ∫⁻ _ in {z | |cylindricalHeight z - x| ≤ 1}, ENNReal.ofReal (Real.exp (2 - 2 * x)) :=
        setLIntegral_mono measurable_const hb
    _ ≤ ENNReal.ofReal (Real.exp (2 - 2 * x)) *
        volume (Metric.closedBall (0 : ℂ) (Real.exp (x + 1))) := by
      rw [setLIntegral_const, ← Complex.measurePreserving_equivRealProdCLM_symm.measure_preimage
        measurableSet_closedBall.nullMeasurableSet]
      gcongr
    _ = _ := by
      rw [Complex.volume_closedBall, ← mul_assoc, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 3
      push_cast
      ring

/-- **The cylindrical height is a height function** for the cylindrical metric of a PSS plane: it is
`C¹` with bounded gradient, its sublevel sets are compact, and its bands of width `2` have bounded
area. -/
theorem isHeight_cylindricalHeight :
    ConformalSobolev.IsHeight univ cylindricalWeight cylindricalHeight where
  contDiffOn := contDiff_cylindricalHeight.contDiffOn
  exists_norm_fderiv_le := ⟨2, fun z _ ↦ norm_fderiv_cylindricalHeight_le z⟩
  isCompact_abs_le r := by
    have hc := (contDiff_cylindricalHeight (n := 0)).continuous
    exact (isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp r)).of_isClosed_subset
      (by simpa using isClosed_le hc.abs continuous_const) fun z hz ↦
        norm_le_exp_of_cylindricalHeight_le ((le_abs_self _).trans hz.2)
  exists_areaMeasure_le := ⟨ENNReal.ofReal (Real.exp 4) * NNReal.pi, by finiteness, fun x ↦ by
    simpa only [mem_univ, true_and] using areaMeasure_abs_cylindricalHeight_sub_le x⟩

end TauCeti.Floer.PSSPlane
