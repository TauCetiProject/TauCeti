/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Primitives as averages of half-line indicators

Let `μ` be a measure on the line without point masses, for instance Lebesgue measure, and let `f` be
a function on the line that vanishes outside `[c, d]`. Its primitive from `c` averages the
indicators of the half-lines `(a, ∞)` with weight `f a`,

`∫ y in c..x, f y ∂μ = ∫ a in [c, d], 1_{x > a} • f a ∂μ`.

If `f` is also `μ`-integrable on `[c, d]`, its second primitive, with the outer integral relative to
Lebesgue measure, averages the ramps `max x a` in the same way,

`∫ x in b..w, ∫ y in c..x, f y ∂μ = ∫ a in [c, d], (max w a - max b a) • f a ∂μ`.

## Main declarations

* `TauCeti.intervalIntegral.integral_indicator_Ioi_const`: the integral of a constant restricted to
  `(c, ∞)` is the difference of the endpoints clipped below at `c`, times the constant.
* `TauCeti.intervalIntegral.integral_eq_setIntegral_indicator_Ioi_smul`: the first identity.
* `TauCeti.intervalIntegral.norm_integral_le_mul_measureReal_Icc`: for a locally finite measure, the
  primitive of a function bounded by `C` is bounded by `C` times the measure of `[c, d]`.
* `TauCeti.intervalIntegral.integral_integral_eq_setIntegral_max_sub_max_smul`: the second identity.
* `TauCeti.intervalIntegral.tendsto_integral_indicator_Ioi_smul`: averages of half-line indicators
  converge pointwise when their levels converge almost everywhere.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} {f : ℝ → E}
  {c d : ℝ}

/-- The interval integral of a constant on `(c, ∞)` is the oriented difference of the endpoints
clipped below at `c`, times that constant. -/
theorem integral_indicator_Ioi_const [CompleteSpace E] (a b c : ℝ) (z : E) :
    ∫ t in a..b, (Ioi c).indicator (fun _ ↦ z) t = (max b c - max a c) • z := by
  have h := integral_indicator_Iio_const (-b) (-a) (-c) z
  rw [← _root_.intervalIntegral.integral_comp_neg, min_neg_neg, min_neg_neg, neg_sub_neg] at h
  rw [← h]
  refine _root_.intervalIntegral.integral_congr fun t _ ↦ ?_
  by_cases ht : c < t <;> simp [ht]

/-- For a measure without point masses and a function `f` vanishing outside `[c, d]`, the primitive
of `f` from `c` averages the indicators of the half-lines above the levels `a` with weight `f a`. -/
theorem integral_eq_setIntegral_indicator_Ioi_smul [NullSingletonClass μ]
    (hz : ∀ x ∉ Icc c d, f x = 0) (x : ℝ) :
    ∫ y in c..x, f y ∂μ = ∫ a in Icc c d, (Ioi a).indicator (1 : ℝ → ℝ) x • f a ∂μ := by
  have hind : (fun a ↦ (Ioi a).indicator (1 : ℝ → ℝ) x • f a) = (Iio x).indicator f := by
    ext a
    by_cases ha : a < x <;> simp [ha]
  rw [hind, setIntegral_indicator measurableSet_Iio]
  rcases le_or_gt c x with hx | hx
  · rw [_root_.intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico
      (fun a ha ↦ ⟨ha.1.1, ha.2⟩) fun a ha ↦ hz a fun h ↦ ha.2 ⟨h, ha.1.2⟩
  · have hempty : Icc c d ∩ Iio x = ∅ :=
      eq_empty_of_forall_notMem fun a ha ↦ (ha.1.1.trans_lt ha.2).not_gt hx
    rw [hempty, setIntegral_empty, _root_.intervalIntegral.integral_of_ge hx.le,
      integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
    exact fun a ha ↦ hz a fun h ↦ ha.2.not_ge h.1

/-- For a locally finite measure, the primitive from `c` of a function bounded by `C` on `[c, d]`
and vanishing outside is bounded by `C` times the measure of `[c, d]`. -/
theorem norm_integral_le_mul_measureReal_Icc [IsLocallyFiniteMeasure μ] {C : ℝ}
    (hC : ∀ x ∈ Icc c d, ‖f x‖ ≤ C) (hz : ∀ x ∉ Icc c d, f x = 0) (x : ℝ) :
    ‖∫ y in c..x, f y ∂μ‖ ≤ C * μ.real (Icc c d) := by
  have hf : (Icc c d).indicator f = f := indicator_eq_self.2 (Function.support_subset_iff'.2 hz)
  rw [_root_.intervalIntegral.norm_intervalIntegral_eq, ← hf,
    setIntegral_indicator measurableSet_Icc]
  have hfin : μ (Icc c d) < ⊤ := isCompact_Icc.measure_lt_top
  refine (norm_setIntegral_le_of_norm_le_const ((measure_mono inter_subset_right).trans_lt hfin)
    fun a ha ↦ hC a ha.2).trans ?_
  rcases (Icc c d).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right hfin.ne)
      ((norm_nonneg _).trans (hC a ha))

/-- For a measure without point masses and a function `f` integrable on `[c, d]` and vanishing
outside, the second primitive of `f` averages the increments of the ramps `max x a` with weight
`f a`. -/
theorem integral_integral_eq_setIntegral_max_sub_max_smul [NullSingletonClass μ]
    (hf : IntegrableOn f (Icc c d) μ) (hz : ∀ x ∉ Icc c d, f x = 0) (b w : ℝ) :
    ∫ x in b..w, ∫ y in c..x, f y ∂μ = ∫ a in Icc c d, (max w a - max b a) • f a ∂μ := by
  by_cases hE : CompleteSpace E
  swap
  · simp [_root_.intervalIntegral, integral_of_not_completeSpace hE]
  simp only [integral_eq_setIntegral_indicator_Ioi_smul hz]
  -- The integrable function `f` is carried by a set on which the measure is `σ`-finite.
  have hfin := Integrable.aefinStronglyMeasurable hf
  have hS (φ : ℝ → ℝ) : ∫ a in Icc c d, φ a • f a ∂μ =
      ∫ a in hfin.sigmaFiniteSet, φ a • f a ∂μ.restrict (Icc c d) := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [(ae_restrict_iff' hfin.measurableSet.compl).1 hfin.ae_eq_zero_compl]
      with a ha has
    simp [ha has]
  simp only [hS]
  have hf' : Integrable f ((μ.restrict (Icc c d)).restrict hfin.sigmaFiniteSet) :=
    Integrable.restrict hf
  rw [intervalIntegral_integral_swap]
  · have h (a : ℝ) : ∫ x in b..w, (Ioi a).indicator (1 : ℝ → ℝ) x = max w a - max b a := by
      simpa using! integral_indicator_Ioi_const b w a (1 : ℝ)
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    dsimp only
    rw [_root_.intervalIntegral.integral_smul_const, h]
  · have hm : Measurable fun z : ℝ × ℝ ↦ (Ioi z.2).indicator (1 : ℝ → ℝ) z.1 :=
      measurable_const.indicator (s := {z : ℝ × ℝ | z.2 < z.1})
        (measurableSet_lt measurable_snd measurable_fst)
    have : IsFiniteMeasure (volume.restrict (uIoc b w)) := ⟨by simp [uIoc]⟩
    refine (hf'.comp_snd _).mono (hm.aestronglyMeasurable.smul
      (hf'.comp_snd _).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    by_cases h : z.2 < z.1 <;> simp [Function.uncurry, h]

/-- Let `μ` be a measure without point masses and let `f` be integrable. If the levels `φ i a`
converge to `a` for almost every `a`, then the averages, with weight `f a`, of the indicators of the
half-lines above `φ i a` converge pointwise to the average of the indicators of the half-lines above
`a`. -/
theorem tendsto_integral_indicator_Ioi_smul [NullSingletonClass μ] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (hf : Integrable f μ) {φ : ι → ℝ → ℝ}
    (hφm : ∀ᶠ i in l, AEMeasurable (φ i) μ)
    (hφ : ∀ᵐ a ∂μ, Tendsto (fun i ↦ φ i a) l (𝓝 a)) (x : ℝ) :
    Tendsto (fun i ↦ ∫ a, (Ioi (φ i a)).indicator (1 : ℝ → ℝ) x • f a ∂μ) l
      (𝓝 (∫ a, (Ioi a).indicator (1 : ℝ → ℝ) x • f a ∂μ)) := by
  have hind (a : ℝ) : (Ioi a).indicator (1 : ℝ → ℝ) x = (Iio x).indicator 1 a := by
    by_cases h : a < x <;> simp [h]
  simp only [hind]
  refine tendsto_integral_smul_of_tendsto_ae
    (c := fun i a ↦ (Iio x).indicator (1 : ℝ → ℝ) (φ i a)) (K := 1) hf
    (hφm.mono fun i hi ↦ ((measurable_one.indicator measurableSet_Iio).comp_aemeasurable
      hi).aestronglyMeasurable)
    (.of_forall fun i ↦ ae_of_all _ fun a ↦ by by_cases h : φ i a < x <;> simp [h]) ?_
  filter_upwards [hφ, Measure.ae_ne μ x] with a ha hax
  refine Tendsto.comp (ContinuousAt.tendsto ?_) ha
  exact continuous_one.continuousOn.continuousAt_indicator (by simpa using hax)

end TauCeti.intervalIntegral
