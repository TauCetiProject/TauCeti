/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PaleyWiener
import TauCeti.Analysis.Complex.HasPrimitives.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Horizontal averaging of entire functions

A normalized average of real translations preserves entire functions and their exponential type.
For a square-integrable real trace, it yields a bounded real trace and converges strongly in
`L²` as the interval shrinks.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set ContinuousLinearMap
open scoped Interval Topology Convolution

namespace TauCeti

/-- The normalized horizontal average over a real interval of length `r`. -/
def entireHorizontalAverage (r : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  r⁻¹ • ∫ s in (0 : ℝ)..r, F (z + s)

/-- The formula for a horizontal average. -/
theorem entireHorizontalAverage_def (r : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    entireHorizontalAverage r F z = r⁻¹ • ∫ s in (0 : ℝ)..r, F (z + s) :=
  (rfl)

/-- Horizontal averaging preserves entire functions. -/
theorem differentiable_entireHorizontalAverage {F : ℂ → ℂ} (hF : Differentiable ℂ F) (r : ℝ) :
    Differentiable ℂ (entireHorizontalAverage r F) := by
  let P : ℂ → ℂ := fun z ↦ ∫ s in (0 : ℝ)..1, z * F (s * z)
  have hd (z : ℂ) : HasDerivAt P (F z) z := hF.hasDerivAt_integral_mul_comp_mul z
  have hP : Differentiable ℂ P := fun z ↦ (hd z).differentiableAt
  have he (z : ℂ) : (∫ s in (0 : ℝ)..r, F (z + s)) = P (z + r) - P z := by
    have h (s : ℝ) : HasDerivAt (fun x : ℝ ↦ P (z + x)) (F (z + s)) s := by
      have h' := (hd (z + s)).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_add z)
      simpa only [Function.comp_def, id_eq, mul_one] using h'.comp_ofReal
    simpa only [ofReal_zero, add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ h x) ((hF.continuous.comp (by fun_prop)).intervalIntegrable 0 r)
  -- Expand the averaged function so that the primitive formula applies pointwise.
  change Differentiable ℂ (fun z ↦ entireHorizontalAverage r F z)
  simp only [entireHorizontalAverage_def, he, Complex.real_smul]
  exact ((hP.comp (differentiable_id.add_const (r : ℂ))).sub hP).const_mul _

/-- Horizontal averaging preserves a radial exponential growth bound, with a new constant. -/
theorem norm_entireHorizontalAverage_le_exp {F : ℂ → ℂ} {a B r : ℝ} (ha : 0 ≤ a)
    (hr : 0 < r) (h : ∀ z, ‖F z‖ ≤ B * Real.exp (a * ‖z‖)) (z : ℂ) :
    ‖entireHorizontalAverage r F z‖ ≤
      (B * Real.exp (a * r)) * Real.exp (a * ‖z‖) := by
  have hB : 0 ≤ B := (norm_nonneg (F 0)).trans (by simpa using h 0)
  have hpoint (s : ℝ) (hs : s ∈ uIoc 0 r) :
      ‖F (z + s)‖ ≤ B * Real.exp (a * (‖z‖ + r)) := by
    rw [uIoc_of_le hr.le] at hs
    have hnorm := norm_add_le z (s : ℂ)
    rw [Complex.norm_of_nonneg hs.1.le] at hnorm
    exact (h _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hnorm.trans (add_le_add_right hs.2 _)) ha)) hB)
  rw [entireHorizontalAverage_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const hpoint) (inv_nonneg.mpr hr.le)).trans_eq ?_
  rw [sub_zero, abs_of_pos hr, mul_comm _ r, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul,
    mul_add, Real.exp_add]
  ring

/-- A positive horizontal average of a square-integrable trace is uniformly bounded on
the real axis. -/
theorem norm_entireHorizontalAverage_ofReal_le {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : MemLp (fun x : ℝ ↦ F x) 2) (x : ℝ) :
    ‖entireHorizontalAverage r F x‖ ≤
      r⁻¹ * (√r * √(∫ u : ℝ, ‖F u‖ ^ 2)) := by
  let g : ℝ → ℂ := fun s ↦ F ((x + s : ℝ) : ℂ)
  have hp := measurePreserving_add_left (volume : Measure ℝ) x
  have hg : MemLp g 2 := hF.comp_measurePreserving hp
  have hgr : MemLp g 2 (volume.restrict (Ioc 0 r)) := hg.restrict _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioc 0 r))
    Real.HolderConjugate.two_two (f := fun s ↦ ‖g s‖) (g := fun _ ↦ (1 : ℝ))
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ zero_le_one)
    (by simpa using hgr.norm) (memLp_const _)
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
    Real.volume_real_Ioc_of_le hr.le, sub_zero] at hh
  have hcs : (∫ s in Ioc 0 r, ‖g s‖) ≤ √r * √(∫ s in Ioc 0 r, ‖g s‖ ^ 2) := by
    simpa [Real.sqrt_eq_rpow, mul_comm] using hh
  have hgi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hle : (∫ s in Ioc 0 r, ‖g s‖ ^ 2) ≤ ∫ u : ℝ, ‖F u‖ ^ 2 := by
    calc
      _ ≤ ∫ s : ℝ, ‖g s‖ ^ 2 := setIntegral_le_integral hgi (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ = _ := hp.integral_comp (Homeomorph.addLeft x).measurableEmbedding (fun u ↦ ‖F u‖ ^ 2)
  rw [entireHorizontalAverage_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    intervalIntegral.integral_of_le hr.le]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
  have he : (fun s : ℝ ↦ F ((x : ℂ) + s)) = g := by
    funext s
    simp only [g, ofReal_add]
  rw [he]
  exact (norm_integral_le_integral_norm _).trans
    (hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)))

private def horizontalKernel : ℝ → ℝ := (Ico (-1) 0).indicator fun _ ↦ 1

private theorem horizontalKernel_integrable : Integrable horizontalKernel :=
  (integrable_indicator_iff measurableSet_Ico).mpr <| integrableOn_const
      (measure_lt_top_of_subset Ico_subset_Icc_self isCompact_Icc.measure_lt_top.ne).ne

private theorem integral_horizontalKernel : (∫ x, horizontalKernel x) = 1 := by
  rw [horizontalKernel, integral_indicator measurableSet_Ico, integral_const,
    measureReal_restrict_apply_univ, Real.volume_real_Ico_of_le (by norm_num)]
  norm_num

/-- Convolution by dilations of the normalized interval kernel, as an operator on `L²`. -/
def entireHorizontalAverageLp (r : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  convolutionLp (by simp) (fun s ↦ (r ^ finrank ℝ ℝ)⁻¹ • horizontalKernel (r⁻¹ • s)) volume

private theorem horizontalKernel_dilate {r : ℝ} (hr : 0 < r) :
    (fun s ↦ (r ^ finrank ℝ ℝ)⁻¹ • horizontalKernel (r⁻¹ • s)) =
      (Ico (-r) 0).indicator fun _ ↦ r⁻¹ := by
  funext s
  have h : r⁻¹ * s ∈ Ico (-1) 0 ↔ s ∈ Ico (-r) 0 := by
    rw [mem_Ico, mem_Ico, inv_mul_eq_div, le_div_iff₀ hr, div_lt_iff₀ hr, neg_one_mul, zero_mul]
  simp only [horizontalKernel, finrank_self, pow_one, indicator_apply, smul_eq_mul, h]
  split_ifs <;> simp

/-- The averaging operator on `L²` is represented by the real trace of the horizontal average. -/
theorem entireHorizontalAverageLp_ae_eq {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : MemLp (fun x : ℝ ↦ F x) 2) :
    entireHorizontalAverageLp r (hF.toLp _) =ᵐ[volume]
      fun x : ℝ ↦ entireHorizontalAverage r F x := by
  have hk : Integrable ((Ico (-r) 0).indicator fun _ : ℝ ↦ r⁻¹) :=
    (integrable_indicator_iff measurableSet_Ico).mpr <| integrableOn_const
      (measure_lt_top_of_subset Ico_subset_Icc_self isCompact_Icc.measure_lt_top.ne).ne
  unfold entireHorizontalAverageLp
  rw [horizontalKernel_dilate hr]
  filter_upwards [convolutionLp_ae_eq_convolution (p := 2) (by simp) hk hF] with x hx
  rw [hx, convolution_def, entireHorizontalAverage_def, intervalIntegral.integral_of_le hr.le,
    ← integral_smul, ← integral_indicator measurableSet_Ioc]
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp measurableEmbedding_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun s ↦ ?_
  simp [lsmul_apply, indicator_apply, mem_Ico, mem_Ioc, and_comm, sub_neg_eq_add]

/-- The horizontal averages converge strongly in `L²` as the positive window shrinks. -/
theorem tendsto_entireHorizontalAverageLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun r ↦ entireHorizontalAverageLp r f) (𝓝[>] 0) (𝓝 f) := by
  have h := tendsto_convolutionLp_comp_inv_smul (p := 2) (by simp)
    horizontalKernel_integrable f
  rw [integral_horizontalKernel, one_smul] at h
  exact h

end TauCeti
