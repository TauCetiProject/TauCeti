/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace

/-!
# Essential boundary points on the line

On an open interval `(a, b) ⊆ ℝ` without points of the essential boundary `∂ᵉs` of a
null-measurable set `s`, the set is almost everywhere empty or almost everywhere full
(`TauCeti.Real.measure_inter_Ioo_eq_zero_or_measure_Ioo_sdiff_eq_zero`).

## Proof

Let `F y = ∫_a^y 1_s`. At a point of density zero, `|F (x + h) - F x| ≤ |s ∩ [x - |h|, x + |h|]|`
is `o(h)`, so `F' x = 0`; at a point of density one the same argument for the complement gives
`F' x = 1`. So the derivative of `F` takes only the values `0` and `1` on `(a, b)`, and by the mean
value theorem so does the slope `|s ∩ (a, b]| / (b - a)`.

## Main results

* `TauCeti.Real.essentialBoundary_Ioo`, `TauCeti.Real.essentialBoundary_Ioo_union_Ioo`: the
  essential boundary of one bounded open interval, or of two separated ones, is the set of
  endpoints.
* `TauCeti.Real.hasDerivAt_integral_indicator_of_hasDensityAt_zero` and
  `TauCeti.Real.hasDerivAt_integral_indicator_of_hasDensityAt_one`: the primitive of `1_s` is
  differentiable at points of density zero and one, with derivative the density.
* `TauCeti.Real.measure_inter_Ioo_eq_zero_or_measure_Ioo_sdiff_eq_zero`: on an interval without
  essential boundary points a null-measurable set is null or conull.
* `TauCeti.Real.ball_subset_essentialInterior_or_essentialExterior`: a ball without essential
  boundary points lies in the essential interior or in the essential exterior.
* `TauCeti.Real.exists_ae_mem_iff_of_forall_mem_ball`: if at most the centre of a ball is an
  essential boundary point, then on the ball the set is almost everywhere `∅`, everything, or a
  half-line ending at the centre.
* `TauCeti.Real.exists_hasDensityAt_of_forall_mem_ball`: consequently the set has density `0`,
  `1/2` or `1` at the centre.
-/

public section

open Filter Set MeasureTheory Metric Asymptotics
open scoped Topology ENNReal Interval RealInnerProductSpace

namespace TauCeti.Real

variable {s : Set ℝ} {x : ℝ}

/-- The essential boundary of a nonempty bounded open interval consists of its endpoints. -/
@[simp]
theorem essentialBoundary_Ioo {a b : ℝ} (hab : a < b) :
    essentialBoundary volume (Ioo a b) = {a, b} := by
  have hn : (interior (Ioo a b)).Nonempty := by
    rw [interior_Ioo]
    exact nonempty_Ioo.2 hab
  rw [(convex_Ioo a b).essentialBoundary_eq_frontier hn, frontier_Ioo hab]

/-- The essential boundary of the union of two separated nonempty bounded open intervals
consists of their four endpoints. -/
@[simp]
theorem essentialBoundary_Ioo_union_Ioo {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    essentialBoundary volume (Ioo a b ∪ Ioo c d) = {a, b, c, d} := by
  -- Near an endpoint of one interval the other one is empty.
  have h₁ : ∀ x ≤ b, Ioo c d =ᶠ[𝓝 x] (∅ : Set ℝ) := fun x hx => by
    refine eventuallyEqSet_empty.mpr ?_
    filter_upwards [Iio_mem_nhds (hx.trans_lt hbc)] with y hy hy'
    exact lt_asymm (mem_Iio.mp hy) (mem_Ioo.mp hy').1
  have h₂ : ∀ x ≥ c, Ioo a b =ᶠ[𝓝 x] (∅ : Set ℝ) := fun x hx => by
    refine eventuallyEqSet_empty.mpr ?_
    filter_upwards [Ioi_mem_nhds (hbc.trans_le hx)] with y hy hy'
    exact lt_asymm (mem_Ioi.mp hy) (mem_Ioo.mp hy').2
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · have := essentialBoundary_union_subset hx
    rw [essentialBoundary_Ioo hab, essentialBoundary_Ioo hcd] at this
    simp only [mem_union, mem_insert_iff, mem_singleton_iff] at this ⊢
    tauto
  · simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases le_or_gt x b with hxb | hbx
    · rw [mem_essentialBoundary_congr_of_eventuallyEq ((EventuallyEqSet.rfl.union
        (h₁ x hxb)).trans (union_empty _).eventuallyEqSet), essentialBoundary_Ioo hab]
      rcases hx with rfl | rfl | rfl | rfl <;> simp <;> linarith
    · have hcx : c ≤ x := by rcases hx with rfl | rfl | rfl | rfl <;> linarith
      rw [union_comm, mem_essentialBoundary_congr_of_eventuallyEq ((EventuallyEqSet.rfl.union
        (h₂ x hcx)).trans (union_empty _).eventuallyEqSet), essentialBoundary_Ioo hcd]
      rcases hx with rfl | rfl | rfl | rfl <;> simp <;> linarith

/-- `TauCeti.Real.hasDerivAt_integral_indicator_of_hasDensityAt_zero` for a measurable set. -/
private theorem hasDerivAt_integral_indicator_of_hasDensityAt_zero_aux (hs : MeasurableSet s)
    (a : ℝ)
    (h : HasDensityAt volume s x 0) :
    HasDerivAt (fun y => ∫ t in a..y, s.indicator (1 : ℝ → ℝ) t) 0 x := by
  have hint := intervalIntegrable_indicator_one (μ := volume) hs.nullMeasurableSet
  rw [hasDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  -- The proportion of `s` in small closed balls around `x` is below `c / 2`.
  have hev := (hasDensityAt_iff.1 h).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hc)))
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  rw [smul_zero, sub_zero, intervalIntegral.integral_interval_sub_left (hint a (x + h))
    (hint a x)]
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have hr : 0 < |h| := abs_pos.2 h0
  have hlt := hδP (y := |h|) (by simpa using hh) hr
  have hB : volume (closedBall x |h|) = ENNReal.ofReal (2 * |h|) := by
    rw [Real.volume_closedBall]
  -- So `|s ∩ B(x, |h|)| < c |h|`.
  have hm : volume (s ∩ closedBall x |h|) ≤ ENNReal.ofReal (c * |h|) := by
    rw [hB, ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)] at hlt
    exact hlt.le.trans_eq (by ring_nf)
  have hsub : Ι x (x + h) ⊆ closedBall x |h| := by
    refine (uIoc_subset_uIcc.trans (uIcc_subset_Icc ?_ ?_)).trans Real.closedBall_eq_Icc.ge
    · constructor <;> linarith [abs_nonneg h]
    · constructor <;> linarith [neg_abs_le h, le_abs_self h]
  simp only [intervalIntegral.norm_integral_eq_norm_integral_uIoc, integral_indicator_one hs,
    measureReal_restrict_apply hs, Real.norm_of_nonneg measureReal_nonneg]
  calc volume.real (s ∩ Ι x (x + h)) ≤ volume.real (s ∩ closedBall x |h|) :=
        measureReal_mono (inter_subset_inter_right _ hsub)
          (measure_ne_top_of_subset inter_subset_right
            (by simp [Real.volume_closedBall, ENNReal.mul_eq_top]))
    _ ≤ c * |h| := ENNReal.toReal_le_of_le_ofReal (by positivity) hm

/-- **The primitive of `1_s` at a point of density zero.** If a null-measurable set `s` has
density zero at `x`, then `y ↦ ∫_a^y 1_s` has derivative `0` at `x`. -/
theorem hasDerivAt_integral_indicator_of_hasDensityAt_zero (hs : NullMeasurableSet s) (a : ℝ)
    (h : HasDensityAt volume s x 0) :
    HasDerivAt (fun y => ∫ t in a..y, s.indicator (1 : ℝ → ℝ) t) 0 x := by
  obtain ⟨t, -, ht, hts⟩ := hs.exists_measurable_superset_ae_eq
  simp_rw [intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_set (f := (1 : ℝ → ℝ)) hts.symm))]
  exact hasDerivAt_integral_indicator_of_hasDensityAt_zero_aux ht a (h.congr_ae hts.symm)

/-- **The primitive of `1_s` at a point of density one.** If a null-measurable set `s` has
density one at `x`, then `y ↦ ∫_a^y 1_s` has derivative `1` at `x`. -/
theorem hasDerivAt_integral_indicator_of_hasDensityAt_one (hs : NullMeasurableSet s) (a : ℝ)
    (h : HasDensityAt volume s x 1) :
    HasDerivAt (fun y => ∫ t in a..y, s.indicator (1 : ℝ → ℝ) t) 1 x := by
  have h0 : HasDensityAt volume sᶜ x 0 :=
    (hasDensityAt_compl_zero_iff hs
      (Metric.eventually_measure_closedBall_ne_zero_ne_top volume x)).2 h
  have hc := hasDerivAt_integral_indicator_of_hasDensityAt_zero hs.compl a h0
  -- `1_s = 1 - 1_{sᶜ}`, so the primitive of `1_s` is `y - a` minus that of `1_{sᶜ}`.
  have hfun : (fun y => ∫ t in a..y, s.indicator (1 : ℝ → ℝ) t) =
      fun y => (y - a) - ∫ t in a..y, sᶜ.indicator (1 : ℝ → ℝ) t := by
    funext y
    have hsum : ∀ t, s.indicator (1 : ℝ → ℝ) t = 1 - sᶜ.indicator 1 t := fun t => by
      by_cases ht : t ∈ s <;> simp [ht]
    simp_rw [hsum]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_indicator_one hs.compl a y)]
    simp
  rw [hfun]
  have h2 : HasDerivAt (fun y => (y - a) - ∫ t in a..y, sᶜ.indicator (1 : ℝ → ℝ) t) (1 - 0) x :=
    ((hasDerivAt_id' x).sub_const a).sub hc
  rwa [sub_zero] at h2

/-- **A set without essential boundary points in an interval is null or conull there.** If no
point of `(a, b)` lies in the essential boundary of a null-measurable set `s ⊆ ℝ`, then
`s ∩ (a, b)` or `(a, b) \ s` is Lebesgue-null. -/
theorem measure_inter_Ioo_eq_zero_or_measure_Ioo_sdiff_eq_zero (hs : NullMeasurableSet s)
    {a b : ℝ} (h : ∀ y ∈ Ioo a b, y ∉ essentialBoundary volume s) :
    volume (s ∩ Ioo a b) = 0 ∨ volume (Ioo a b \ s) = 0 := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  classical
  let F := fun y => ∫ t in a..y, s.indicator (1 : ℝ → ℝ) t
  let g := fun y => if HasDensityAt volume s y 1 then (1 : ℝ) else 0
  have hderiv : ∀ y ∈ Ioo a b, HasDerivAt F (g y) y := by
    intro y hy
    have hy' := h y hy
    simp only [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior, not_and,
      not_not] at hy'
    by_cases h1 : HasDensityAt volume s y 1
    · simpa [g, h1] using hasDerivAt_integral_indicator_of_hasDensityAt_one hs a h1
    · simpa [g, h1] using hasDerivAt_integral_indicator_of_hasDensityAt_zero hs a (hy' h1)
  have hcont : ContinuousOn F (Icc a b) :=
    (intervalIntegral.continuous_primitive (intervalIntegrable_indicator_one hs) a).continuousOn
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope F g hab hcont hderiv
  have hFb : F b = volume.real (s ∩ Ioc a b) :=
    intervalIntegral.integral_indicator_one hs hab.le
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hfin : volume (s ∩ Ioc a b) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_right (by simp)
  rw [hFb, hFa, sub_zero] at hc
  by_cases h1 : HasDensityAt volume s c 1
  · -- The slope is one, so `s` fills `(a, b]`.
    simp only [g, h1, ↓reduceIte] at hc
    have hreal : volume.real (s ∩ Ioc a b) = b - a := by
      field_simp at hc
      linarith
    have hsdiff : volume (Ioc a b \ s) = volume (Ioc a b) - volume (s ∩ Ioc a b) := by
      rw [← sdiff_inter_self_eq_sdiff,
        measure_sdiff inter_subset_right (hs.inter measurableSet_Ioc.nullMeasurableSet) hfin]
    right
    refine measure_mono_null (sdiff_subset_sdiff_left Ioo_subset_Ioc_self) ?_
    simp [hsdiff, Real.volume_Ioc, ← ofReal_measureReal hfin, hreal]
  · -- The slope is zero, so `s` misses `(a, b]` up to a null set.
    simp only [g, h1, ↓reduceIte] at hc
    have hreal : volume.real (s ∩ Ioc a b) = 0 := by
      rcases div_eq_zero_iff.1 hc.symm with h' | h'
      · exact h'
      · exact absurd h' hba
    left
    refine measure_mono_null (inter_subset_inter_right _ Ioo_subset_Ioc_self) ?_
    rwa [measureReal_eq_zero_iff hfin] at hreal

/-- **A ball without essential boundary points.** If no point of `B(x, ε)` lies in the essential
boundary of a null-measurable `s ⊆ ℝ`, the ball lies in the essential interior or in the essential
exterior of `s`. -/
theorem ball_subset_essentialInterior_or_essentialExterior (hs : NullMeasurableSet s) {ε : ℝ}
    (h : ∀ y ∈ ball x ε, y ∉ essentialBoundary volume s) :
    ball x ε ⊆ essentialInterior volume s ∨ ball x ε ⊆ essentialExterior volume s := by
  rw [Real.ball_eq_Ioo] at h ⊢
  rcases measure_inter_Ioo_eq_zero_or_measure_Ioo_sdiff_eq_zero hs h with h0 | h0
  · exact Or.inr (subset_essentialExterior_of_measure_inter_eq_zero isOpen_Ioo h0)
  · exact Or.inl (subset_essentialInterior_of_measure_sdiff_eq_zero isOpen_Ioo h0)

/-- **At most the centre on the essential boundary.** If no point of `B(x, ε)` other than `x` lies
in the essential boundary of a null-measurable set `s ⊆ ℝ`, then away from `x` the set `s` agrees
almost everywhere on the ball with `∅`, the half-line `(x, ∞)`, the half-line `(-∞, x)` or `ℝ`. -/
theorem exists_ae_mem_iff_of_forall_mem_ball (hs : NullMeasurableSet s) {ε : ℝ}
    (h : ∀ y ∈ ball x ε, y ∈ essentialBoundary volume s → y = x) :
    ∃ t ∈ ({∅, Ioi x, Iio x, univ} : Set (Set ℝ)),
      ∀ᵐ y ∂(volume : Measure ℝ), y ∈ ball x ε → y ≠ x → (y ∈ s ↔ y ∈ t) := by
  have hball : ∀ {y}, y ∈ ball x ε ↔ x - ε < y ∧ y < x + ε := by
    intro y; rw [Real.ball_eq_Ioo, mem_Ioo]
  have hL := measure_inter_Ioo_eq_zero_or_measure_Ioo_sdiff_eq_zero hs
    (a := x - ε) (b := x) fun y hy hyb =>
      hy.2.ne (h y (hball.2 ⟨hy.1, by linarith [hy.1, hy.2]⟩) hyb)
  have hR := measure_inter_Ioo_eq_zero_or_measure_Ioo_sdiff_eq_zero hs
    (a := x) (b := x + ε) fun y hy hyb =>
      hy.1.ne' (h y (hball.2 ⟨by linarith [hy.1, hy.2], hy.2⟩) hyb)
  simp only [measure_eq_zero_iff_ae_notMem, mem_inter_iff, Set.mem_sdiff, mem_Ioo, not_and,
    not_not] at hL hR
  rcases hL with hL | hL <;> rcases hR with hR | hR
  · refine ⟨∅, by simp, ?_⟩
    filter_upwards [hL, hR] with y hL hR hyB hyx
    refine iff_of_false (fun hys => ?_) (notMem_empty y)
    rcases hyx.lt_or_gt with hlt | hgt
    · exact hL hys (hball.1 hyB).1 hlt
    · exact hR hys hgt (hball.1 hyB).2
  · refine ⟨Ioi x, by simp, ?_⟩
    filter_upwards [hL, hR] with y hL hR hyB hyx
    rcases hyx.lt_or_gt with hlt | hgt
    · exact iff_of_false (fun hys => hL hys (hball.1 hyB).1 hlt) (by simpa using hlt.le)
    · exact iff_of_true (hR ⟨hgt, (hball.1 hyB).2⟩) hgt
  · refine ⟨Iio x, by simp, ?_⟩
    filter_upwards [hL, hR] with y hL hR hyB hyx
    rcases hyx.lt_or_gt with hlt | hgt
    · exact iff_of_true (hL ⟨(hball.1 hyB).1, hlt⟩) hlt
    · exact iff_of_false (fun hys => hR hys hgt (hball.1 hyB).2) (by simpa using hgt.le)
  · refine ⟨univ, by simp, ?_⟩
    filter_upwards [hL, hR] with y hL hR hyB hyx
    simp only [mem_univ, iff_true]
    rcases hyx.lt_or_gt with hlt | hgt
    · exact hL ⟨(hball.1 hyB).1, hlt⟩
    · exact hR ⟨hgt, (hball.1 hyB).2⟩

/-- **Densities at an isolated essential boundary point.** If no point of `B(x, ε)` other than `x`
lies in the essential boundary of a null-measurable set `s ⊆ ℝ`, then `s` has density `0`, `1/2` or
`1` at `x`: on the ball, `s` is almost everywhere `∅`, everything, or a half-line ending at `x`
(`TauCeti.Real.exists_ae_mem_iff_of_forall_mem_ball`), and a half-line has density `1/2` at its
endpoint (`TauCeti.hasDensityAt_setOf_inner_lt`). -/
theorem exists_hasDensityAt_of_forall_mem_ball (hs : NullMeasurableSet s) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ y ∈ ball x ε, y ∈ essentialBoundary volume s → y = x) :
    ∃ d : ℝ≥0∞, (d = 0 ∨ d = 1 / 2 ∨ d = 1) ∧ HasDensityAt volume s x d := by
  obtain ⟨t, ht, hst⟩ := exists_ae_mem_iff_of_forall_mem_ball hs h
  -- `s` has the densities at `x` of the set `t` it agrees with almost everywhere on the ball
  have key {d : ℝ≥0∞} (hd : HasDensityAt volume t x d) : HasDensityAt volume s x d := by
    have hloc (u : Set ℝ) : (u ∩ ball x ε : Set ℝ) =ᶠ[𝓝 x] u := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [ball_mem_nhds x hε] with y hy
      simp [hy]
    have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := by
      simpa using (measure_eq_zero_iff_ae_notMem.1 (measure_singleton x))
    refine ((hd.congr_of_eventuallyEq (hloc t).symm).congr_ae ?_).congr_of_eventuallyEq (hloc s)
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hst, hne] with y hy hyx
    exact and_congr_left fun hyB => (hy hyB hyx).symm
  simp only [mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl, key (by simp [hasDensityAt_iff])⟩
  · refine ⟨1 / 2, Or.inr (Or.inl rfl), key ?_⟩
    have hI : {y : ℝ | ⟪y, -1⟫ < -x} = Ioi x := by ext y; simp
    have h := hasDensityAt_setOf_inner_lt (μ := volume) (ν := (-1 : ℝ)) (by norm_num)
      (x := x) (c := -x) (by simp)
    rwa [hI] at h
  · refine ⟨1 / 2, Or.inr (Or.inl rfl), key ?_⟩
    have hI : {y : ℝ | ⟪y, 1⟫ < x} = Iio x := by ext y; simp
    have h := hasDensityAt_setOf_inner_lt (μ := volume) (ν := (1 : ℝ)) one_ne_zero
      (x := x) (c := x) (by simp)
    rwa [hI] at h
  · exact ⟨1, Or.inr (Or.inr rfl), key (hasDensityAt_one_of_measure_compl_eq_zero
      (Metric.eventually_measure_closedBall_ne_zero_ne_top volume x) (by simp))⟩

end TauCeti.Real
