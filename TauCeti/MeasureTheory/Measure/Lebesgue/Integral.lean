/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrals of functions of absolute value and translated interval indicators

The radial integral formula reduces the integral of a vector-valued function of `|x|`
to an integral over the positive half-line. The integral of the product of two translated
interval indicators gives the length of their overlap.

The area under the tent `u ↦ (w - c |u|)₊` is `w ^ 2 / c` (`TauCeti.lintegral_ofReal_sub_mul_abs`).
Integrating the overlaps of the intervals `[s - w, s]` and `[t - w, t]` against `ν × ν`, for a
measure `ν` on the line, gives the square of the `L²` norm of `t ↦ ν [t, t + w]`. By the
Cauchy–Schwarz inequality it bounds the length of the closed `w`-neighbourhood of a set carrying `ν`
from below (`TauCeti.sq_ofReal_mul_measure_univ_le_volume_cthickening_mul`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The integral over `ℝ` of `x ↦ f |x|` is twice the integral of `f` over `(0, ∞)`, for a
function `f` with values in any real normed space (Mathlib's `integral_comp_abs` is the
real-valued case). -/
theorem integral_comp_abs_eq_two_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} : ∫ x, f |x| = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), f x := by
  simpa only [Real.norm_eq_abs, Module.finrank_self, Real.volume_real_ball zero_le_one,
    mul_one, Nat.sub_self, pow_zero, one_smul] using
    integral_fun_norm_addHaar (volume : Measure ℝ) f

/-- The overlap of two intervals of length `a` with left end points `-x` and `-y`, written as an
integral of indicators, is `(a - |x - y|)₊`. -/
theorem integral_indicator_Icc_mul (a x y : ℝ) :
    ∫ s, (Icc 0 a).indicator 1 (s + x) * (Icc 0 a).indicator (1 : ℝ → ℝ) (s + y) =
      max (a - |x - y|) 0 := by
  have h : (fun s ↦ (Icc 0 a).indicator 1 (s + x) * (Icc 0 a).indicator (1 : ℝ → ℝ) (s + y)) =
      (Icc (max (-x) (-y)) (min (-x + a) (-y + a))).indicator 1 := by
    rw [← Icc_inter_Icc, inter_indicator_one]
    ext s
    simp [indicator_apply, neg_le_iff_add_nonneg, neg_add_eq_sub, le_sub_iff_add_le]
  rw [h, integral_indicator_one measurableSet_Icc, measureReal_def, volume_Icc_max_min_add_add,
    ENNReal.toReal_ofReal', neg_sub_neg, abs_sub_comm]

/-- The area under the tent `u ↦ (w - c |u|)₊` is `w ^ 2 / c`. -/
theorem lintegral_ofReal_sub_mul_abs {w c : ℝ} (hw : 0 ≤ w) (hc : 0 < c) :
    ∫⁻ u, ENNReal.ofReal (w - c * |u|) = ENNReal.ofReal (w ^ 2 / c) := by
  have hwc : 0 ≤ w / c := by positivity
  have hcont : Continuous fun u : ℝ => w - c * |u| := by fun_prop
  have hmem (u : ℝ) : u ∈ Icc (-(w / c)) (w / c) ↔ 0 ≤ w - c * |u| := by
    rw [mem_Icc, ← abs_le, le_div_iff₀ hc, sub_nonneg, mul_comm]
  -- the tent is supported on `[-w / c, w / c]`, and is nonnegative there
  have hsupp : (Function.support fun u => ENNReal.ofReal (w - c * |u|)) ⊆
      Icc (-(w / c)) (w / c) := fun u hu =>
    (hmem u).2 (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hu)).le
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (-(w / c)) (w / c))] fun u => w - c * |u| :=
    (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => (hmem u).1 hu)
  have hinterval : ∫⁻ u, ENNReal.ofReal (w - c * |u|) =
      ENNReal.ofReal (∫ u in (-(w / c))..(w / c), (w - c * |u|)) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc hnonneg,
      setLIntegral_eq_of_support_subset hsupp]
  -- its integrals over the two halves of that interval agree
  have hright : ∫ u in 0..(w / c), (w - c * |u|) = w ^ 2 / (2 * c) := by
    have habs : ∫ u in 0..(w / c), (w - c * |u|) = ∫ u in 0..(w / c), (w - c * u) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [uIcc_of_le hwc] at hu
        simp [abs_of_nonneg hu.1]
    rw [habs, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hleft : ∫ u in (-(w / c))..0, (w - c * |u|) = ∫ u in 0..(w / c), (w - c * |u|) := by
    simpa using (intervalIntegral.integral_comp_neg (fun u => w - c * |u|) (a := 0)
      (b := w / c)).symm
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-(w / c)) 0) (hcont.intervalIntegrable 0 (w / c))
  rw [hinterval, ← hadd, hleft, hright]
  congr 1
  field_simp
  norm_num

/-- If an s-finite measure `ν` on the line is carried by `J`, then smoothing `ν` at scale `w` and
the Cauchy–Schwarz inequality bound the length of the closed `w`-neighbourhood of `J` from below in
terms of the mass of `ν` and its correlation integral `∫∫ (w - |s - t|)₊ dν dν` at scale `w`. -/
theorem sq_ofReal_mul_measure_univ_le_volume_cthickening_mul (ν : Measure ℝ) [SFinite ν]
    {J : Set ℝ} (hJ : ν Jᶜ = 0) (w : ℝ) :
    (ENNReal.ofReal w * ν univ) ^ 2 ≤ volume (Metric.cthickening w J) *
      ∫⁻ p, ENNReal.ofReal (w - |p.1 - p.2|) ∂(ν.prod ν) := by
  set F : ℝ → ℝ → ℝ≥0∞ := fun t a => (Icc (a - w) a).indicator 1 t with hF
  have hFm : Measurable (Function.uncurry F) := by
    have hF' : Function.uncurry F =
        {q : ℝ × ℝ | q.2 - w ≤ q.1 ∧ q.1 ≤ q.2}.indicator 1 := by
      ext q
      simp only [hF, Function.uncurry_def, indicator_apply, mem_Icc, mem_ofPred_eq, Pi.one_apply]
    have hs : MeasurableSet {q : ℝ × ℝ | q.2 - w ≤ q.1 ∧ q.1 ≤ q.2} :=
      (measurableSet_le (measurable_snd.sub_const w) measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd)
    rw [hF']
    exact measurable_one.indicator hs
  have hFa (t : ℝ) : Measurable (F t) := hFm.of_uncurry_left
  -- the smoothed measure `∫⁻ a, F t a ∂ν = ν [t, t + w]` has total mass `w * ν univ`
  have h1 : ∫⁻ t, ∫⁻ a, F t a ∂ν = ENNReal.ofReal w * ν univ := by
    rw [lintegral_lintegral_swap hFm.aemeasurable]
    simp [hF, lintegral_indicator_one measurableSet_Icc]
  -- and is supported in the `w`-neighbourhood of `J`
  have h2 (t : ℝ) (ht : ∫⁻ a, F t a ∂ν ≠ 0) : t ∈ Metric.cthickening w J := by
    by_contra hmem
    refine ht (lintegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hJ] with a ha
    rw [hF]
    refine indicator_of_notMem (fun hta => hmem ?_) _
    refine Metric.mem_cthickening_of_dist_le t a w J (not_notMem.1 ha) ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hta.1, hta.2]
  -- its square is a double integral of overlaps
  have h3 : ∫⁻ t, (∫⁻ a, F t a ∂ν) ^ 2 =
      ∫⁻ p, ENNReal.ofReal (w - |p.1 - p.2|) ∂(ν.prod ν) := by
    have hprod (t : ℝ) : (∫⁻ a, F t a ∂ν) ^ 2 = ∫⁻ p, F t p.1 * F t p.2 ∂(ν.prod ν) := by
      rw [lintegral_prod_mul (hFa t).aemeasurable (hFa t).aemeasurable, sq]
    simp_rw [hprod]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun p => ?_
      have hoverlap : (fun t => F t p.1 * F t p.2) =
          (Icc (max (p.1 - w) (p.2 - w)) (min p.1 p.2)).indicator 1 := by
        ext t
        simp only [hF, ← Icc_inter_Icc, inter_indicator_one, Pi.mul_apply]
      have := volume_Icc_max_min_add_add (p.1 - w) (p.2 - w) w
      rw [sub_add_cancel, sub_add_cancel, sub_sub_sub_cancel_right] at this
      rw [hoverlap, lintegral_indicator_one measurableSet_Icc, this]
    · fun_prop
  rw [← h1, ← h3]
  exact sq_lintegral_le_mul_lintegral_sq_of_ae_support_subset (.of_forall h2) le_rfl

end TauCeti
