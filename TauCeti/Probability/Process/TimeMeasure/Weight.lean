/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.TimeMeasure
import TauCeti.MeasureTheory.Integral.Exp.NNReal
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.WithDensity.Restrict

/-!
# Weights on the half-line which absorb running integrals

An estimate `E t ≤ C t * ∫₀ᵗ g s ds` whose constant `C t` grows with the horizon `t` can be used on
all of `[0, ∞)` at once, after integration against a weight `w` with `∫ₛ^∞ C t w t dt ≤ w s`: by
Tonelli's theorem `∫₀^∞ w t E t dt ≤ ∫₀^∞ w s g s ds`. For constant `C` the weight `exp (-C t)`
will do. For a monotone rate `C`, a weight is a series of such exponentials, each cut off at an
integer time. This replaces the usual argument on one horizon after the other in the solution
theory of integral equations.

## Main results

* `TauCeti.Probability.exists_weight_lintegral_Ioi_le`: every monotone rate has a bounded weight,
  which is bounded below by a positive constant on every finite horizon.
* `TauCeti.Probability.lintegral_mul_lintegral_timeMeasure_le`: such a weight absorbs running
  integrals.
* `TauCeti.Probability.exists_timeMeasure_le_smul_withDensity`: time measure on a finite horizon is
  dominated by a multiple of a weighted measure whose weight is bounded below there.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- Let `C` be a monotone rate on the half-line. Then there is a measurable weight `w ≤ 2`, bounded
below by a positive constant on every finite horizon, such that `∫ₛ^∞ C t w t dt ≤ w s` for every
`s`. -/
theorem exists_weight_lintegral_Ioi_le {C : ℝ≥0 → ℝ≥0} (hC : Monotone C) :
    ∃ w : ℝ≥0 → ℝ≥0∞, Measurable w ∧ (∀ t, w t ≤ 2) ∧
      (∀ T, ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ t ≤ T, c ≤ w t) ∧
      ∀ s, ∫⁻ t in Ioi s, C t * w t ∂nnvolume ≤ w s := by
  let v (n : ℕ) (t : ℝ≥0) : ℝ≥0∞ :=
    (Iic (n : ℝ≥0)).indicator (fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(C n * t)))) t
  have hv (n : ℕ) : Measurable (v n) := Measurable.indicator (by fun_prop) measurableSet_Iic
  have hv1 (n : ℕ) (t : ℝ≥0) : v n t ≤ 1 := by
    refine indicator_apply_le' (fun _ ↦ ?_) fun _ ↦ zero_le
    exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  refine ⟨fun t ↦ ∑' n : ℕ, 2⁻¹ ^ n * v n t, by fun_prop, fun t ↦ ?_, fun T ↦ ?_, fun s ↦ ?_⟩
  · calc ∑' n : ℕ, 2⁻¹ ^ n * v n t ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n :=
        tsum_le_tsum fun n ↦ mul_le_of_le_one_right' (hv1 n t)
      _ = 2 := ENNReal.tsum_geometric_two
  · obtain ⟨n, hn⟩ := exists_nat_ge T
    refine ⟨2⁻¹ ^ n * ENNReal.ofReal (Real.exp (-(C n * T))), ?_, fun t ht ↦ ?_⟩
    · simp [Real.exp_pos]
    · refine le_trans ?_ (le_tsum _ n)
      have : t ∈ Iic (n : ℝ≥0) := ht.trans hn
      simp only [v, indicator_of_mem this]
      gcongr
  · have hCm : Measurable fun t ↦ (C t : ℝ≥0∞) := hC.measurable.coe_nnreal_ennreal
    have hm (n : ℕ) : Measurable fun t ↦ C t * (2⁻¹ ^ n * v n t) :=
      hCm.mul ((hv n).const_mul _)
    simp only [← ENNReal.tsum_mul_left]
    rw [lintegral_tsum fun n ↦ (hm n).aemeasurable]
    refine tsum_le_tsum fun n ↦ ?_
    calc ∫⁻ t in Ioi s, C t * (2⁻¹ ^ n * v n t) ∂nnvolume
        = 2⁻¹ ^ n * ∫⁻ t in Ioi s, C t * v n t ∂nnvolume := by
          rw [← lintegral_const_mul _ (show Measurable fun t ↦ (C t : ℝ≥0∞) * v n t from
            hCm.mul (hv n))]
          exact lintegral_congr fun t ↦ by ring
      _ ≤ 2⁻¹ ^ n * v n s := by
          gcongr
          by_cases hs : s ≤ n
          · have hvs : v n s = ENNReal.ofReal (Real.exp (-(C n * s))) := by
              simp only [v, indicator_of_mem (mem_Iic.2 hs)]
            rw [hvs]
            refine le_trans (lintegral_mono fun t ↦ ?_)
              (setLIntegral_Ioi_mul_exp_neg_mul_nnvolume_le (C n) s)
            by_cases ht : t ≤ n
            · simp only [v, indicator_of_mem (mem_Iic.2 ht)]
              gcongr
              exact hC ht
            · simp [v, indicator_of_notMem (mt mem_Iic.1 ht)]
          · refine le_of_eq_of_le (setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ ?_) zero_le
            have : t ∉ Iic (n : ℝ≥0) := fun h ↦ hs ((le_of_lt ht).trans h)
            simp [v, indicator_of_notMem this]

/-- Let `w` be a weight and `D` a rate such that `w * D` is almost everywhere measurable and
`∫ₛ^∞ D t w t dt ≤ w s` for almost every `s`. Then
`∫₀^∞ w t (D t ∫₀ᵗ g s ds) dt ≤ ∫₀^∞ w s g s ds` for every `g ≥ 0`, measurable or not. -/
theorem lintegral_mul_lintegral_timeMeasure_le {D w g : ℝ≥0 → ℝ≥0∞}
    (hwD : AEMeasurable (fun t ↦ w t * D t) nnvolume)
    (h : ∀ᵐ s ∂nnvolume, ∫⁻ t in Ioi s, D t * w t ∂nnvolume ≤ w s) :
    ∫⁻ t, w t * (D t * ∫⁻ s, g s ∂timeMeasure t) ∂nnvolume ≤ ∫⁻ s, w s * g s ∂nnvolume := by
  -- Replace `g` by a measurable minorant with the same integrals.
  wlog hg : Measurable g generalizing g
  · obtain ⟨g', hg', hle, heq⟩ := exists_measurable_le_forall_setLIntegral_eq nnvolume g
    simp only [timeMeasure_eq_nnvolume_restrict, heq] at this ⊢
    exact (this hg').trans (lintegral_mono fun s ↦ mul_le_mul_right (hle s) _)
  have hR : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.2 ∈ Ioc 0 p.1} := by
    simp only [mem_Ioc, ofPred_and]
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  simp only [timeMeasure_eq_nnvolume_restrict, ← mul_assoc]
  refine (lintegral_mul_setLIntegral_eq (R := fun t s ↦ s ∈ Ioc 0 t) hR hg.aemeasurable
    hwD).trans_le (lintegral_mono_ae (h.mono fun s hs ↦ mul_le_mul_left ?_ _))
  calc ∫⁻ t, {t | s ∈ Ioc 0 t}.indicator (fun t ↦ w t * D t) t ∂nnvolume
      ≤ ∫⁻ t in Ici s, D t * w t ∂nnvolume := by
        simp only [mul_comm (w _)]
        rw [← lintegral_indicator measurableSet_Ici]
        exact lintegral_mono (indicator_le_indicator_of_subset (fun t ht ↦ ht.2) fun _ ↦ zero_le)
    _ = ∫⁻ t in Ioi s, D t * w t ∂nnvolume := setLIntegral_congr Ioi_ae_eq_Ici.symm
    _ ≤ w s := hs

/-- If a weight `w` is at least `c ≠ 0` at almost every time in `(0, T]`, then time measure on
`(0, T]` is at most a finite multiple of the measure on the half-line with density `w`. -/
theorem exists_timeMeasure_le_smul_withDensity {w : ℝ≥0 → ℝ≥0∞} {T : ℝ≥0} {c : ℝ≥0∞}
    (hc : c ≠ 0) (hw : ∀ᵐ t ∂timeMeasure T, c ≤ w t) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ timeMeasure T ≤ C • nnvolume.withDensity w := by
  rw [timeMeasure_eq_nnvolume_restrict] at hw ⊢
  exact nnvolume.exists_restrict_le_smul_withDensity hc hw

end TauCeti.Probability
