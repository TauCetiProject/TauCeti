/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Distributional differentiation of cumulative vector measures

The cumulative function `x ↦ ν (Iic x)` of a vector measure of finite variation has
measure-valued distributional derivative `ν`. We express this through integration by parts
against compactly supported continuously differentiable scalar functions. Atoms are included:
no continuity of the cumulative function or absolute continuity of `ν` is required.

The proof combines Mathlib's `VectorMeasure.integral_integral_smul_swap` with its
`HasCompactSupport.integral_Ioi_deriv_eq` fundamental theorem of calculus on a half-line.
This is the bridge between cumulative measures and weak derivatives for one-dimensional
functions of bounded variation.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 (functions of one variable).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.VectorMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Fubini on the triangular region `a < x < y ≤ b`: integrating the tail mass against
`k` equals integrating the interval primitive of `k` against a vector measure carried by `(a,b]`.
The vector measure may have atoms. -/
theorem integral_smul_apply_Ioi_eq_integral_intervalIntegral
    (ν : VectorMeasure ℝ E) [IsFiniteMeasure ν.variation] {a b : ℝ}
    {k : ℝ → ℝ} (hk : IntervalIntegrable k volume a b)
    (hν : ν.restrict (Ioc a b) = ν) :
    (∫ x in a..b, k x • ν (Ioi x)) = ∫ᵛ y, (∫ x in a..y, k x) ∂•ν := by
  by_cases hab : a ≤ b
  swap
  · have hzero : ν = 0 := by
      simpa [Ioc_eq_empty (not_lt.mpr (not_le.mp hab).le)] using hν.symm
    simp [hzero]
  by_cases hE : CompleteSpace E
  swap
  · rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_of_not_completeSpace hE,
      VectorMeasure.integral_of_not_completeSpace hE]
  let := hE
  let μ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have : IsFiniteMeasure μ.toSignedMeasure.variation := by
    rw [Measure.variation_toSignedMeasure]
    infer_instance
  have hkernel : Integrable (Function.uncurry fun x y : ℝ ↦ (Ioi x).indicator (fun _ ↦ k x) y)
      (μ.prod ν.variation) := by
    convert (hk.1.comp_fst ν.variation).indicator (measurableSet_lt measurable_fst measurable_snd)
      using 1
    ext ⟨x, y⟩
    simp [Function.uncurry, indicator]
  have hswap := VectorMeasure.integral_integral_smul_swap
    (μ := μ.toSignedMeasure) (ν := ν) (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (f := fun x y : ℝ ↦ (Ioi x).indicator (fun _ ↦ k x) y) (by simpa using hkernel)
  have hboth : ∫ x, k x • ν (Ioi x) ∂μ =
      ∫ᵛ y, (∫ x in a..y, k x) ∂•ν := by
    simp only [VectorMeasure.integral_indicator_const _ measurableSet_Ioi,
      ContinuousLinearMap.lsmul_apply, VectorMeasure.integral_toSignedMeasure] at hswap
    rw [hswap]
    have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
        ContinuousLinearMap.lsmul ℝ ℝ := by ext; simp
    rw [← hflip]
    apply VectorMeasure.integral_congr_ae
    have hvariation : ν.variation = ν.variation.restrict (Ioc a b) := by
      rw [← VectorMeasure.variation_restrict measurableSet_Ioc, hν]
    rw [hvariation]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [VectorMeasure.integral_toSignedMeasure]
    have hfun : (fun x ↦ (Ioi x).indicator (fun _ ↦ k x) y) = (Iio y).indicator k := by
      ext x
      simp [indicator]
    rw [hfun, MeasureTheory.integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    have hinter : Iio y ∩ Ioc a b = Ioo a y := by ext x; simp; grind
    rw [hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1.le]
  simpa only [intervalIntegral.integral_of_le hab] using hboth

/-- Integration by parts for the cumulative function of a vector measure of finite variation.
The measure may have atoms or a singular continuous part. -/
theorem integral_deriv_smul_apply_Iic_eq_neg_integral
    (ν : VectorMeasure ℝ E) [IsFiniteMeasure ν.variation] {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    ∫ x, deriv φ x • ν (Iic x) = -∫ᵛ x, φ x ∂•ν := by
  -- Restrict Lebesgue measure to the derivative's support to apply finite-measure Fubini.
  let K := tsupport (deriv φ)
  let μ := volume.restrict K
  have hK : IsCompact K := hcφ.deriv.isCompact
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have : IsFiniteMeasure μ.toSignedMeasure.variation := by
    rw [Measure.variation_toSignedMeasure]
    infer_instance
  have hdφ : Integrable (deriv φ) :=
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcφ.deriv
  have hkernel : Integrable (Function.uncurry fun x y : ℝ ↦
      (Iic x).indicator (fun _ ↦ deriv φ x) y) (μ.prod ν.variation) := by
    convert (hdφ.integrableOn.comp_fst ν.variation).indicator
      (measurableSet_le measurable_snd measurable_fst) using 1
    ext p
    simp [Function.uncurry, indicator]
  have hswap := VectorMeasure.integral_integral_smul_swap
    (μ := μ.toSignedMeasure) (ν := ν) (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E))
    (f := fun x y : ℝ ↦ (Iic x).indicator (fun _ ↦ deriv φ x) y)
    (by simpa using hkernel)
  have hscalar : ContinuousLinearMap.lsmul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    ext
    simp
  have hinner (y : ℝ) :
      ∫ᵛ x, (Iic x).indicator (fun _ ↦ deriv φ x) y ∂•μ.toSignedMeasure = -φ y := by
    rw [hscalar, VectorMeasure.integral_toSignedMeasure]
    have heq : (fun x ↦ (Iic x).indicator (fun _ ↦ deriv φ x) y) =
        (Ici y).indicator (deriv φ) := by
      ext x
      simp only [indicator, mem_Iic, mem_Ici]
    rw [heq]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]),
      MeasureTheory.integral_indicator measurableSet_Ici,
      integral_Ici_eq_integral_Ioi]
    exact hcφ.integral_Ioi_deriv_eq hφ y
  simp only [VectorMeasure.integral_toSignedMeasure, hinner,
    VectorMeasure.integral_fun_neg] at hswap
  simp only [VectorMeasure.integral_indicator_const _ measurableSet_Iic,
    ContinuousLinearMap.lsmul_apply] at hswap
  rw [← hswap]
  exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport hx]).symm

end MeasureTheory.VectorMeasure
