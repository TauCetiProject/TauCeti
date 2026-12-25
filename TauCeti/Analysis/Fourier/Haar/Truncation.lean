/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Petermichl
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Truncating the continuous Petermichl average

The difference between a finite continuous scale average of the Petermichl correlation and
an annular Hilbert kernel is the difference of two mass-preserving dilations of a single
integrable odd kernel. Convolution with the small-scale error tends to zero by cancellation;
convolution with the large-scale error tends to zero on Bochner `Lᵖ` for `1 < p < ∞`.
The two limits are independent. This separates the analytic cutoff errors from the
martingale estimates for the scale average.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (truncation errors in Petermichl's representation).
-/

public noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Convolution Topology

namespace TauCeti

private def petermichlPrimitive (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, petermichlCorrelation t

private theorem hasDerivAt_petermichlPrimitive (x : ℝ) :
    HasDerivAt petermichlPrimitive (petermichlCorrelation x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_petermichlCorrelation.intervalIntegrable 0 x)
    continuous_petermichlCorrelation.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_petermichlCorrelation.continuousAt

private theorem petermichlPrimitive_neg (x : ℝ) :
    petermichlPrimitive (-x) = petermichlPrimitive x := by
  have h := intervalIntegral.integral_comp_neg (f := petermichlCorrelation) (a := 0) (b := x)
  simp only [petermichlCorrelation_neg, intervalIntegral.integral_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm (a := 0) (b := -x)] at h
  exact neg_injective h.symm

private theorem petermichlPrimitive_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    petermichlPrimitive x = -1 / 8 := by
  have hz : (∫ t in (1 : ℝ)..x, petermichlCorrelation t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with t ht
    exact petermichlCorrelation_eq_zero_of_one_le (by
      rw [uIoc_of_le hx] at ht
      exact ht.1.le)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (continuous_petermichlCorrelation.intervalIntegrable (μ := volume) 0 1)
    (continuous_petermichlCorrelation.intervalIntegrable (μ := volume) 1 x)
  rw [integral_petermichlCorrelation_zero_one, hz, add_zero] at hadd
  exact hadd.symm

private theorem petermichlPrimitive_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    petermichlPrimitive x = -1 / 8 := by
  rcases le_or_gt 0 x with h | h
  · exact petermichlPrimitive_of_one_le (by simpa [abs_of_nonneg h] using hx)
  · rw [← petermichlPrimitive_neg]
    exact petermichlPrimitive_of_one_le (by simpa [abs_of_neg h] using hx)

/-- The compactly supported error in replacing a Petermichl scale cutoff by a sharp spatial
cutoff. Its value inside `(-1,1)` is the average `x⁻¹ ∫₀ˣ φ`, with value zero at `x = 0`. -/
def petermichlTruncationError (x : ℝ) : ℝ :=
  (Ioo (-1 : ℝ) 1).indicator (fun x ↦ (∫ t in (0 : ℝ)..x, petermichlCorrelation t) / x) x

/-- The error kernel is the primitive divided by the coordinate inside its support. -/
theorem petermichlTruncationError_apply (x : ℝ) :
    petermichlTruncationError x =
      if |x| < 1 then (∫ t in (0 : ℝ)..x, petermichlCorrelation t) / x else 0 := by
  simp only [petermichlTruncationError, indicator, mem_Ioo, abs_lt]

/-- The error kernel vanishes at the origin. -/
@[simp] theorem petermichlTruncationError_zero : petermichlTruncationError 0 = 0 := by
  simp [petermichlTruncationError_apply]

/-- The error kernel vanishes outside the open unit interval. -/
theorem petermichlTruncationError_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    petermichlTruncationError x = 0 := by
  simp [petermichlTruncationError_apply, not_lt.mpr hx]

/-- The error kernel is odd, including its values at the cutoff endpoints. -/
@[simp] theorem petermichlTruncationError_neg (x : ℝ) :
    petermichlTruncationError (-x) = -petermichlTruncationError x := by
  have h := petermichlPrimitive_neg x
  simp only [petermichlPrimitive] at h
  simp only [petermichlTruncationError_apply, abs_neg, h, div_neg]
  split_ifs <;> simp

/-- The error kernel is measurable. -/
@[fun_prop] theorem measurable_petermichlTruncationError : Measurable petermichlTruncationError :=
  (((continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_petermichlPrimitive x).continuousAt).measurable).div measurable_id).indicator
    measurableSet_Ioo

/-- The error kernel has compact support. -/
theorem hasCompactSupport_petermichlTruncationError : HasCompactSupport petermichlTruncationError :=
  HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)) fun x hx ↦
    petermichlTruncationError_eq_zero_of_one_le_abs (by
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl hx.le))

/-- The cutoff error is uniformly bounded by the maximum norm of the correlation. -/
theorem norm_petermichlTruncationError_le (x : ℝ) : ‖petermichlTruncationError x‖ ≤ 3 / 4 := by
  rw [petermichlTruncationError_apply]
  split_ifs
  · by_cases hx : x = 0
    · norm_num [hx]
    rw [norm_div, Real.norm_eq_abs]
    apply (div_le_iff₀ (abs_pos.mpr hx)).mpr
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 3 / 4) (fun t _ ↦ norm_petermichlCorrelation_le t)).trans_eq (by simp)
  · norm_num

/-- The cutoff error is an integrable scalar kernel. -/
theorem integrable_petermichlTruncationError : Integrable petermichlTruncationError := by
  apply memLp_one_iff_integrable.mp
  exact hasCompactSupport_petermichlTruncationError.memLp_of_bound
    measurable_petermichlTruncationError.aestronglyMeasurable (3 / 4)
    (.of_forall norm_petermichlTruncationError_le)

/-- The cutoff error has `L¹` norm at most `3/2`. -/
theorem integral_norm_petermichlTruncationError_le :
    (∫ x, ‖petermichlTruncationError x‖) ≤ 3 / 2 := by
  have h := integral_norm_le_of_forall_compl_eq_zero (mu := volume) (s := Icc (-1 : ℝ) 1)
    measure_Icc_lt_top (fun x _ ↦ norm_petermichlTruncationError_le x)
    (fun x hx ↦ petermichlTruncationError_eq_zero_of_one_le_abs (le_of_lt (by
      simpa only [mem_Icc, ← abs_le, not_le] using hx)))
  norm_num at h ⊢
  exact h

/-- The cutoff error kernel has integral zero. -/
@[simp] theorem integral_petermichlTruncationError : ∫ x, petermichlTruncationError x = 0 := by
  have h := integral_neg_eq_self petermichlTruncationError (volume : Measure ℝ)
  simp only [petermichlTruncationError_neg, integral_neg] at h
  linarith

private theorem petermichlPrimitive_eq (x : ℝ) :
    petermichlPrimitive x = x * petermichlTruncationError x -
      if 1 ≤ |x| then 1 / 8 else 0 := by
  by_cases hx : 1 ≤ |x|
  · rw [petermichlPrimitive_of_one_le_abs hx, petermichlTruncationError_eq_zero_of_one_le_abs hx]
    norm_num [hx]
  · rw [petermichlTruncationError_apply, ite_eq_left (lt_of_not_ge hx), ite_eq_right hx]
    by_cases hzero : x = 0
    · simp [hzero, petermichlPrimitive]
    · simp only [sub_zero, petermichlPrimitive]
      field_simp

/-- A finite continuous scale average is a sharp annular Hilbert kernel plus two dilated
integrable errors. The annulus uses the half-open convention `a ≤ |x| < b`. -/
theorem integral_dilate_petermichlCorrelation_eq_petermichlTruncationError_sub {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    (∫ t in a..b, petermichlCorrelation (x / t) / t ^ 2) =
      a⁻¹ * petermichlTruncationError (x / a) -
      b⁻¹ * petermichlTruncationError (x / b) -
      if a ≤ |x| ∧ |x| < b then 1 / (8 * x) else 0 := by
  have hb : 0 < b := ha.trans_le hab
  by_cases hx : x = 0
  · simp [hx]
  have hne (t : ℝ) (ht : t ∈ uIcc a b) : t ≠ 0 := by
    rw [uIcc_of_le hab] at ht
    exact ne_of_gt (ha.trans_le ht.1)
  have hi : IntervalIntegrable (fun t ↦ petermichlCorrelation (x / t) / t ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact (continuous_petermichlCorrelation.comp_continuousOn
      (continuousOn_const.div continuousOn_id hne)).div
      (continuousOn_id.pow 2) (fun t ht ↦ pow_ne_zero _ (hne t ht))
  have hderiv (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun t ↦ -(petermichlPrimitive (x / t) / x))
        (petermichlCorrelation (x / t) / t ^ 2) t := by
    convert (((hasDerivAt_petermichlPrimitive (x / t)).comp t
      ((hasDerivAt_const t x).div (hasDerivAt_id t) (hne t ht))).div_const x).neg using 1
    · rfl
    · field_simp
      ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
  rw [petermichlPrimitive_eq, petermichlPrimitive_eq] at h
  have hxa : 1 ≤ |x / a| ↔ a ≤ |x| := by rw [abs_div, abs_of_pos ha, le_div_iff₀ ha, one_mul]
  have hxb : 1 ≤ |x / b| ↔ b ≤ |x| := by rw [abs_div, abs_of_pos hb, le_div_iff₀ hb, one_mul]
  simp only [hxa, hxb] at h
  rw [h]
  by_cases hbx : b ≤ |x|
  · simp only [hbx, hab.trans hbx, not_lt.mpr hbx, and_false, ite_true, ite_false]
    field_simp
    ring
  · by_cases hax : a ≤ |x|
    · simp only [hbx, hax, lt_of_not_ge hbx, and_self, ite_true, ite_false]
      field_simp
      ring
    · simp only [hbx, hax, false_and, ite_false]
      field_simp
      ring

/-- As the cutoffs tend independently to zero and infinity, the continuous scale average
plus the annular Hilbert kernel eventually equals the difference of the two dilated errors. -/
theorem eventually_integral_dilate_petermichlCorrelation_add_eq :
    ∀ᶠ ab : ℝ × ℝ in (𝓝[>] 0) ×ˢ atTop,
      (fun y ↦ (∫ t in ab.1..ab.2, petermichlCorrelation (y / t) / t ^ 2) +
        if ab.1 ≤ |y| ∧ |y| < ab.2 then 1 / (8 * y) else 0) =
      (fun y ↦ ab.1⁻¹ * petermichlTruncationError (ab.1⁻¹ * y)) -
        (fun y ↦ ab.2⁻¹ * petermichlTruncationError (ab.2⁻¹ * y)) := by
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hs : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 :=
    hpos.and
      ((eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono inf_le_left)
  filter_upwards [hs.prod_mk (eventually_ge_atTop (1 : ℝ))] with ab hab
  have ha := hab.1.1
  have hab' : ab.1 ≤ ab.2 := hab.1.2.le.trans hab.2
  ext y
  rw [integral_dilate_petermichlCorrelation_eq_petermichlTruncationError_sub ha hab']
  simp only [Pi.sub_apply, div_eq_mul_inv, mul_comm y, sub_add_cancel]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞}

/-- The Bochner `Lᵖ` norm of the difference of the convolutions of `f` with the two dilated
cutoff error kernels tends to zero as the scales tend independently to zero from above and
infinity, for `1 < p < ∞`. -/
theorem tendsto_eLpNorm_convolution_petermichlTruncationError_sub (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → X} (hf : MemLp f p volume) :
    Tendsto (fun ab : ℝ × ℝ ↦ eLpNorm
      (((fun y ↦ ab.1⁻¹ * petermichlTruncationError (ab.1⁻¹ * y)) ⋆[lsmul ℝ ℝ] f) -
        ((fun y ↦ ab.2⁻¹ * petermichlTruncationError (ab.2⁻¹ * y)) ⋆[lsmul ℝ ℝ] f)) p volume)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hk := integrable_petermichlTruncationError
  have hs := tendsto_eLpNorm_convolution_comp_inv_smul_sub hp_top hk hf
  simp only [Module.finrank_self, pow_one, smul_eq_mul, integral_petermichlTruncationError,
    zero_smul, sub_zero] at hs
  have hl := hk.tendsto_eLpNorm_convolution_inv_pow_finrank_smul_comp_inv_smul_atTop hp hp_top hf
  simp only [Module.finrank_self, pow_one, smul_eq_mul] at hl
  have hsum := (hs.comp tendsto_fst).add (hl.comp tendsto_snd)
  simp only [zero_add] at hsum
  exact tendsto_nhds_bot_mono hsum (Eventually.of_forall fun _ ↦ eLpNorm_sub_le hp.le)

/-- Convolution with the difference between the continuous Petermichl scale average and
`-1/8` times the annular Hilbert kernel tends to zero in `Lᵖ` as the cutoffs tend independently
to zero and infinity. No UMD assumption on the Banach target is needed for these errors. -/
theorem tendsto_eLpNorm_convolution_integral_dilate_petermichlCorrelation_add
    (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → X} (hf : MemLp f p volume) :
    Tendsto (fun ab : ℝ × ℝ ↦ eLpNorm
      ((fun y ↦ (∫ t in ab.1..ab.2, petermichlCorrelation (y / t) / t ^ 2) +
        if ab.1 ≤ |y| ∧ |y| < ab.2 then 1 / (8 * y) else 0) ⋆[lsmul ℝ ℝ] f) p volume)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 0) := by
  apply (tendsto_eLpNorm_convolution_petermichlTruncationError_sub hp hp_top hf).congr'
  filter_upwards [eventually_integral_dilate_petermichlCorrelation_add_eq] with ab hk
  rw [hk]
  apply eLpNorm_congr_ae
  have hi (r : ℝ) : Integrable (fun y ↦ r⁻¹ * petermichlTruncationError (r⁻¹ * y)) := by
    simpa only [Module.finrank_self, pow_one, smul_eq_mul] using
      integrable_petermichlTruncationError.inv_pow_finrank_smul_comp_inv_smul r
  filter_upwards [(hi ab.1).ae_convolution_exists_of_memLp (L := lsmul ℝ ℝ) hf hp.le,
    (hi ab.2).ae_convolution_exists_of_memLp (L := lsmul ℝ ℝ) hf hp.le] with x h₁ h₂
  simp only [Pi.sub_apply, convolution_def, lsmul_apply, sub_smul]
  exact (integral_sub h₁ h₂).symm

end TauCeti
