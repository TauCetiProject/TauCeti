/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Topology.ShrinkingCompactNhds
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Convergence of averages along sets

If the complements of sets `B i` have measures tending to zero along a filter, the averages of an
integrable function over the sets `B i` tend to its average over the whole space. On a probability
space the limit is the integral, so this is how the means and second moments under conditional
measures `μ[|B i]` converge, as when a law is truncated to growing balls.

Along an increasing sequence of sets `V n` covering a set `s` of finite measure, the measures of
the pieces `s ∩ V n` converge to that of `s`, and so do the averages of an integrable function, as
used when an inequality proved on each set of an exhaustion is passed to the whole domain.

Continuity at a point also makes the average norm of the deviation over shrinking balls tend to
zero, for any measure. For an extended nonnegative function, upper semicontinuity at a point bounds
the upper limit of the averages over sets shrinking to the point by the value there, for any
measure, and lower semicontinuity bounds the lower limit from below by the value, for a measure
that is positive and finite on these sets. The Bochner averages of a function with values in a
Banach space over sets shrinking to a point where it is continuous converge to its value there.

Let `f` be integrable near a point `x` for some measure. If the average norm of `f - v` over the
balls shrinking to `x` tends to zero, then so does that of `g ∘ f - g v` for a Lipschitz map `g`.

Two further statements about shrinking balls with a fixed centre `x` hold for any measure and any
function. An open ball is exhausted by the closed balls of smaller radius, so if the averages over
closed balls converge as the radius tends to zero, then the averages over open balls converge to the
same limit. Small balls about `x` lie in any given neighbourhood of `x`, so restricting the measure
to a neighbourhood does not change the convergence of the averages.

## Main results

* `ContinuousAt.tendsto_setLAverage_shrinkingCompactNhds` gives convergence of averages
  of an extended nonnegative function over shrinking compact neighborhoods. The limit
  can be infinite.
* `ContinuousAt.tendsto_setAverage` and `ContinuousAt.tendsto_setAverage_shrinkingCompactNhds`:
  their counterparts for the Bochner averages of a function with values in a Banach space, over
  arbitrary sets of positive measure shrinking to the point and over shrinking compact
  neighborhoods.

* `ContinuousAt.tendsto_setAverage_ball_norm_sub`: continuity implies vanishing average deviation
  over shrinking balls.
* `LipschitzWith.tendsto_setAverage_ball_norm_sub`: Lipschitz maps preserve the Lebesgue points,
  along centred balls, of a function that is integrable near the point.
* `TauCeti.tendsto_setAverage_ball_of_tendsto_setAverage_closedBall`: convergence of averages over
  shrinking closed balls implies convergence over shrinking open balls, for any measure.
* `TauCeti.tendsto_setAverage_ball_restrict_iff_of_mem_nhds`: averages over shrinking balls converge
  for the restriction of a measure to a neighbourhood of the centre if and only if they do for the
  measure itself.
* `LowerSemicontinuousAt.le_liminf_setLAverage`, `UpperSemicontinuousAt.limsup_setLAverage_le`,
  `ContinuousAt.tendsto_setLAverage`: semicontinuity bounds and convergence for the averages of an
  extended nonnegative function over arbitrary sets shrinking to a point. The upper bound holds for
  every measure; the other two need the sets to have eventually positive and finite measure.
* `LowerSemicontinuousAt.le_liminf_setLAverage_ball`, `ContinuousAt.tendsto_setLAverage_ball`: the
  lower bound and the convergence for balls shrinking to a point `x`, for a measure whose support
  contains `x` and which is finite on some neighborhood of `x`. These conditions hold at every
  point for a locally finite measure positive on nonempty open sets.
* `UpperSemicontinuousAt.limsup_setLAverage_ball_le`: the upper bound for shrinking balls, for
  every measure.
* `TauCeti.tendsto_setAverage_of_tendsto_measure_compl`: averages over sets whose complements
  have measures tending to zero converge to the average over the whole space. Neither finiteness
  of the measure nor measurability of the sets is needed.
* `TauCeti.tendsto_measureReal_inter_of_monotone`, `TauCeti.tendsto_setAverage_inter_of_monotone`:
  along an increasing sequence of sets covering `s`, the measures of and averages over the pieces
  of `s` converge to those over `s`.
-/

public section

namespace TauCeti

open MeasureTheory Filter
open scoped ENNReal Topology

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : X → F}

/-- If the complements of sets `B i` have measures tending to zero along a filter, then the
averages of an integrable function over the sets `B i` tend to its average over the whole space.
If the measure is infinite, both sides are eventually `0` by the convention for averages. -/
theorem tendsto_setAverage_of_tendsto_measure_compl {ι : Type*} {l : Filter ι} {B : ι → Set X}
    (hcompl : Tendsto (fun i ↦ μ (B i)ᶜ) l (𝓝 0)) (hf : Integrable f μ) :
    Tendsto (fun i ↦ ⨍ x in B i, f x ∂μ) l (𝓝 (⨍ x, f x ∂μ)) := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · -- Eventually `μ (B i)ᶜ < ∞`, so `B i` has infinite measure like the whole space.
    have htop : μ Set.univ = ∞ := not_isFiniteMeasure_iff.1 hfin
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcompl.eventually_lt_const zero_lt_one] with i hi
    have hBi : μ (B i) = ∞ := by
      have h := measure_univ_le_add_compl (μ := μ) (B i)
      rw [htop, top_le_iff, ENNReal.add_eq_top] at h
      exact h.resolve_right (hi.trans ENNReal.one_lt_top).ne
    simp [average_eq, measureReal_def, htop, hBi]
  rcases eq_zero_or_neZero μ with rfl | _
  · simpa using tendsto_const_nhds
  -- Averages over `B i` are averages over its measurable hull, whose complement is smaller.
  have hcompl' : Tendsto (fun i ↦ μ (toMeasurable μ (B i))ᶜ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcompl (fun _ ↦ zero_le)
      fun i ↦ measure_mono (Set.compl_subset_compl.2 (subset_toMeasurable μ (B i)))
  -- The integrals over the hulls and their masses converge to their whole-space values.
  have hint : Tendsto (fun i ↦ ∫ x in toMeasurable μ (B i), f x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
    have h := (hf.tendsto_setIntegral_nhds_zero hcompl').const_sub (∫ x, f x ∂μ)
    simpa only [setIntegral_compl (measurableSet_toMeasurable μ _) hf, sub_sub_cancel,
      sub_zero] using h
  have hmass : Tendsto (fun i ↦ μ.real (toMeasurable μ (B i))) l (𝓝 (μ.real Set.univ)) := by
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hcompl').const_sub
      (μ.real Set.univ)
    simpa only [Function.comp_def, ENNReal.toReal_zero, sub_zero, ← measureReal_def,
      measureReal_compl (measurableSet_toMeasurable μ _), sub_sub_cancel] using h
  rw [average_eq (μ := μ)]
  refine ((hmass.inv₀ measureReal_univ_pos.ne').smul hint).congr fun i ↦ ?_
  rw [setAverage_eq, measureReal_def, measureReal_def, measure_toMeasurable,
    Measure.restrict_toMeasurable (measure_ne_top μ _)]

section Exhaustion

variable {s : Set X} {V : ℕ → Set X}

/-- Along an increasing sequence of sets `V n` whose union contains `s`, the measures of the
pieces `s ∩ V n` converge to the measure of `s`, if it is finite. -/
theorem tendsto_measureReal_inter_of_monotone (hV : Monotone V) (hsV : s ⊆ ⋃ n, V n)
    (hs : μ s ≠ ⊤) : Tendsto (fun n ↦ μ.real (s ∩ V n)) atTop (𝓝 (μ.real s)) := by
  have hunion : ⋃ n, s ∩ V n = s := by rw [← Set.inter_iUnion, Set.inter_eq_left.2 hsV]
  refine (ENNReal.tendsto_toReal hs).comp ?_
  simpa [hunion, Function.comp_def] using
    tendsto_measure_iUnion_atTop (μ := μ) fun m n hmn ↦ Set.inter_subset_inter_right s (hV hmn)

/-- Along an increasing sequence of sets `V n` whose union contains `s`, the averages of a
function integrable on `s` over the pieces `s ∩ V n` converge to its average over `s`, if `s` has
finite measure. -/
theorem tendsto_setAverage_inter_of_monotone (hV : Monotone V) (hsV : s ⊆ ⋃ n, V n)
    (hm : ∀ n, NullMeasurableSet (s ∩ V n) μ) (hs : μ s ≠ ⊤) (hf : IntegrableOn f s μ) :
    Tendsto (fun n ↦ ⨍ x in s ∩ V n, f x ∂μ) atTop (𝓝 (⨍ x in s, f x ∂μ)) := by
  rcases eq_or_ne (μ s) 0 with hs0 | hs0
  · simp [setAverage_eq, measureReal_def, hs0, measure_mono_null Set.inter_subset_left hs0]
  have hunion : ⋃ n, s ∩ V n = s := by rw [← Set.inter_iUnion, Set.inter_eq_left.2 hsV]
  simp only [setAverage_eq]
  refine ((tendsto_measureReal_inter_of_monotone hV hsV hs).inv₀
    (ENNReal.toReal_pos hs0 hs).ne').smul ?_
  simpa [hunion] using tendsto_setIntegral_of_monotone₀ hm
    (fun m n hmn ↦ Set.inter_subset_inter_right s (hV hmn)) (by rwa [hunion])

end Exhaustion

section Ball

open Metric

variable [PseudoMetricSpace X] {x : X}

/-- **From closed to open balls.** If the averages of `f` over the closed balls of radius `r` about
`x` tend to `v` as `r → 0⁺`, then so do the averages over the open balls. Neither integrability of
`f` nor finiteness of the measure is needed, and spheres may have positive measure. -/
theorem tendsto_setAverage_ball_of_tendsto_setAverage_closedBall [OpensMeasurableSpace X] {v : F}
    (h : Tendsto (fun r ↦ ⨍ y in closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun r ↦ ⨍ y in ball x r, f y ∂μ) (𝓝[>] 0) (𝓝 v) := by
  by_cases hfin : ∃ R > 0, μ (ball x R) ≠ ∞ ∧ IntegrableOn f (ball x R) μ
  swap
  · -- All averages vanish, because each ball has infinite measure or `f` is not integrable on it.
    have hzero {r : ℝ} (hr : 0 < r) {t : Set X} (ht : ball x r ⊆ t) : ⨍ y in t, f y ∂μ = 0 := by
      rw [setAverage_eq]
      by_cases hμt : μ t = ∞
      · simp [measureReal_def, hμt]
      · rw [integral_undef fun hft ↦ hfin
          ⟨r, hr, measure_ne_top_of_subset ht hμt, IntegrableOn.mono_set hft ht⟩, smul_zero]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hzero hr ball_subset_closedBall, hzero hr subset_rfl]
  obtain ⟨R, hR, hμR, hfR⟩ := hfin
  -- The average over `ball x r` is a limit of averages over closed balls of smaller radius, so it
  -- lies in each closed neighbourhood `V` of `v` that contains those averages.
  rw [(closed_nhds_basis v).tendsto_right_iff]
  rintro V ⟨hV, hVc⟩
  obtain ⟨δ, hδ, hδV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h hV)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hR)] with r hr
  have hrR : ball x r ⊆ ball x R := ball_subset_ball (hr.2.le.trans (min_le_right _ _))
  obtain ⟨u, hu, hur, hulim⟩ := exists_seq_strictMono_tendsto' hr.1
  have hcov : ball x r ⊆ ⋃ n, closedBall x (u n) := fun y hy ↦ by
    obtain ⟨n, hn⟩ := (hulim.eventually_const_lt (mem_ball.1 hy)).exists
    exact Set.mem_iUnion.2 ⟨n, mem_closedBall.2 hn.le⟩
  refine hVc.mem_of_tendsto (tendsto_setAverage_inter_of_monotone
    (fun m n hmn ↦ closedBall_subset_closedBall (hu.monotone hmn)) hcov
    (fun n ↦ (measurableSet_ball.inter measurableSet_closedBall).nullMeasurableSet)
    (measure_ne_top_of_subset hrR hμR) (hfR.mono_set hrR)) (.of_forall fun n ↦ ?_)
  rw [Set.inter_eq_right.2 (closedBall_subset_ball (hur n).2)]
  exact hδV ⟨(hur n).1, (hur n).2.trans (hr.2.trans_le (min_le_left _ _))⟩

/-- **Averages over small balls are local.** For a neighbourhood `s` of `x`, the averages over the
balls `B(x, r)` with respect to the restriction of `μ` to `s` have a given limit as `r → 0⁺` if and
only if those with respect to `μ` do. In particular, an interior point of `s` is a Lebesgue point of
a function for the restricted measure if and only if it is one for `μ`. -/
theorem tendsto_setAverage_ball_restrict_iff_of_mem_nhds {s : Set X} (hs : s ∈ 𝓝 x)
    {l : Filter F} :
    Tendsto (fun r ↦ ⨍ y in ball x r, f y ∂μ.restrict s) (𝓝[>] 0) l ↔
      Tendsto (fun r ↦ ⨍ y in ball x r, f y ∂μ) (𝓝[>] 0) l := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hs
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  rw [Measure.restrict_restrict_of_subset ((ball_subset_ball hr.2.le).trans hsub)]

end Ball

end TauCeti

open MeasureTheory Filter
open scoped Topology

/-- At a point of continuity, the average norm of the deviation over shrinking balls tends to
zero. No measurability or finiteness assumption on the measure is needed: the average is zero
when the ball has zero or infinite measure, or the integrand is not integrable. -/
theorem ContinuousAt.tendsto_setAverage_ball_norm_sub {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [NormedAddCommGroup F] {f : E → F} {x : E}
    (hf : ContinuousAt f x) (μ : Measure E) :
    Tendsto (fun r ↦ ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hf (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  rw [dist_zero_right]
  refine (TauCeti.norm_setAverage_le_of_norm_le_const (half_pos hε).le ?_).trans_lt
    (half_lt_self hε)
  intro y hy
  simpa only [norm_norm, dist_eq_norm] using
    (hcont ((Metric.mem_ball.mp hy).trans hr.2)).le

/-- **Lipschitz images of Lebesgue points.** Let `f` be integrable near `x`, and suppose the average
norm of `f - v` over `B(x, r)` tends to zero as `r → 0⁺`. Then for a Lipschitz map `g` the same
holds for `g ∘ f` and the value `g v`. The measure need not be finite near `x`, since averages over
balls of infinite measure are zero. -/
theorem LipschitzWith.tendsto_setAverage_ball_norm_sub {X F G : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [NormedAddCommGroup F] [SeminormedAddCommGroup G] {μ : Measure X}
    {f : X → F} {x : X} {v : F} {g : F → G} {K : NNReal} (hg : LipschitzWith K g)
    (hf : IntegrableAtFilter f (𝓝 x) μ)
    (hx : Tendsto (fun r ↦ ⨍ y in Metric.ball x r, ‖f y - v‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r ↦ ⨍ y in Metric.ball x r, ‖g (f y) - g v‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ average_nonneg fun _ ↦ norm_nonneg _) ?_
    (by simpa using hx.const_mul (K : ℝ))
  filter_upwards [((TauCeti.tendsto_ball_smallSets x).mono_left nhdsWithin_le_nhds).eventually
    hf.eventually] with r hfr
  by_cases hμr : μ (Metric.ball x r) = ⊤
  · simp [setAverage_eq, measureReal_def, hμr]
  have hsub : IntegrableOn (fun y ↦ f y - v) (Metric.ball x r) μ :=
    hfr.sub (integrableOn_const hμr)
  simp only [setAverage_eq, smul_eq_mul]
  rw [mul_left_comm, ← integral_const_mul (K : ℝ)]
  exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (hsub.norm.const_mul _) (.of_forall fun y ↦ hg.norm_sub_le _ _))
    (inv_nonneg.2 measureReal_nonneg)

section SmallSets

open Set
open scoped ENNReal

variable {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {f : E → ℝ≥0∞} {x : E} {ν : Measure E} {l : Filter ι} {s : ι → Set E}

/-- At a point `x` of lower semicontinuity, the value of an extended nonnegative function is at most
the lower limit of its means over sets shrinking to `x`, for a measure that is eventually positive
and finite on these sets. The sets need be neither measurable nor neighborhoods of `x`. -/
theorem LowerSemicontinuousAt.le_liminf_setLAverage (hf : LowerSemicontinuousAt f x)
    (hs : Tendsto s l (𝓝 x).smallSets) (h0 : ∀ᶠ i in l, ν (s i) ≠ 0)
    (hfin : ∀ᶠ i in l, ν (s i) ≠ ∞) :
    f x ≤ liminf (fun i ↦ ⨍⁻ y in s i, f y ∂ν) l := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_liminf_of_le (by isBoundedDefault) ?_
  obtain ⟨U, hUc, hU, hxU⟩ := eventually_nhds_iff.1 (hf c hc)
  filter_upwards [hs.eventually (eventually_smallSets_subset.2 (hU.mem_nhds hxU)), h0, hfin]
    with i hi hi0 hifin
  rw [← setLAverage_const hi0 hifin c]
  exact laverage_mono_ae (ae_restrict_of_ae_restrict_of_subset hi
    ((ae_restrict_mem hU.measurableSet).mono fun y hy ↦ (hUc y hy).le))

omit [OpensMeasurableSpace E] in
/-- At a point `x` of upper semicontinuity, the upper limit of the means of an extended nonnegative
function over sets shrinking to `x` is at most its value. No assumption on the measure is needed:
the average is at most the supremum of the function over the set, also when the set has zero or
infinite measure. -/
theorem UpperSemicontinuousAt.limsup_setLAverage_le (hf : UpperSemicontinuousAt f x)
    (hs : Tendsto s l (𝓝 x).smallSets) :
    limsup (fun i ↦ ⨍⁻ y in s i, f y ∂ν) l ≤ f x := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ limsup_le_of_le (by isBoundedDefault) ?_
  obtain ⟨U, hUc, hU, hxU⟩ := eventually_nhds_iff.1 (hf c hc)
  filter_upwards [hs.eventually (eventually_smallSets_subset.2 (hU.mem_nhds hxU))] with i hi
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun y hy ↦ (hUc y (hi hy)).le

/-- At a point `x` of continuity of an extended nonnegative function, its means over sets shrinking
to `x` tend to its value, which may be infinite, for a measure that is eventually positive and
finite on these sets. -/
theorem ContinuousAt.tendsto_setLAverage (hf : ContinuousAt f x)
    (hs : Tendsto s l (𝓝 x).smallSets) (h0 : ∀ᶠ i in l, ν (s i) ≠ 0)
    (hfin : ∀ᶠ i in l, ν (s i) ≠ ∞) :
    Tendsto (fun i ↦ ⨍⁻ y in s i, f y ∂ν) l (𝓝 (f x)) :=
  tendsto_of_le_liminf_of_limsup_le (hf.lowerSemicontinuousAt.le_liminf_setLAverage hs h0 hfin)
    (hf.upperSemicontinuousAt.limsup_setLAverage_le hs)

/-- The mean of a function continuous at `x` converges to its value on arbitrary
shrinking compact neighborhoods. This also holds at an infinite value. -/
theorem ContinuousAt.tendsto_setLAverage_shrinkingCompactNhds (hf : ContinuousAt f x)
    (m : Measure E) [m.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts m] :
    Tendsto (fun s ↦ ⨍⁻ y in s, f y ∂m) (TauCeti.shrinkingCompactNhds x) (𝓝 (f x)) :=
  hf.tendsto_setLAverage
    (tendsto_smallSets_iff.2 fun U hU ↦
      TauCeti.eventually_shrinkingCompactNhds.2 ⟨U, hU, fun _ hs _ _ ↦ hs⟩)
    (TauCeti.eventually_shrinkingCompactNhds.2
      ⟨univ, univ_mem, fun _ _ _ hn ↦ (m.measure_pos_of_mem_nhds hn).ne'⟩)
    (TauCeti.eventually_shrinkingCompactNhds.2
      ⟨univ, univ_mem, fun _ _ hk _ ↦ hk.measure_lt_top.ne⟩)

end SmallSets

section SmallSetsBochner

open Set

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : X → E} {x : X}

/-- At a point `x` of continuity, the averages of a function with values in a Banach space over sets
shrinking to `x` tend to its value, for a measure that is finite on some neighborhood of `x` and
eventually positive on these sets. The function is assumed almost everywhere strongly measurable on
some neighborhood of `x`; the sets need be neither measurable nor neighborhoods of `x`. This is the
counterpart for the Bochner integral of `ContinuousAt.tendsto_setLAverage`. -/
theorem ContinuousAt.tendsto_setAverage {ι : Type*} {ν : Measure X} {l : Filter ι} {s : ι → Set X}
    (hf : ContinuousAt f x) (hfm : StronglyMeasurableAtFilter f (𝓝 x) ν)
    (hν : ν.FiniteAtFilter (𝓝 x)) (hs : Tendsto s l (𝓝 x).smallSets)
    (h0 : ∀ᶠ i in l, ν (s i) ≠ 0) :
    Tendsto (fun i ↦ ⨍ y in s i, f y ∂ν) l (𝓝 (f x)) := by
  have hpos : ∀ᶠ i in l, ν.real (s i) ≠ 0 := by
    filter_upwards [h0, hs.eventually hν.eventually] with i hi hfin
    exact ENNReal.toReal_ne_zero.2 ⟨hi, hfin.ne⟩
  rw [← tendsto_sub_nhds_zero_iff]
  refine ((hf.tendsto.mono_left inf_le_left).integral_sub_linear_isLittleO_ae hfm hν
    hs).tendsto_inv_smul_nhds_zero.congr' ?_
  filter_upwards [hpos] with i hi
  rw [setAverage_eq, smul_sub, inv_smul_smul₀ hi]

/-- At a point `x` of continuity, the averages of a function with values in a Banach space over
compact neighborhoods of `x` shrinking to `x`, of arbitrary shape, tend to its value. The function
is assumed almost everywhere strongly measurable on some neighborhood of `x`. -/
theorem ContinuousAt.tendsto_setAverage_shrinkingCompactNhds (hf : ContinuousAt f x)
    {m : Measure X} [m.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts m]
    (hfm : StronglyMeasurableAtFilter f (𝓝 x) m) :
    Tendsto (fun s ↦ ⨍ y in s, f y ∂m) (TauCeti.shrinkingCompactNhds x) (𝓝 (f x)) := by
  by_cases hx : ∃ K, IsCompact K ∧ K ∈ 𝓝 x
  · obtain ⟨K, hK, hKx⟩ := hx
    exact hf.tendsto_setAverage hfm ⟨K, hKx, hK.measure_lt_top⟩
      (tendsto_smallSets_iff.2 fun U hU ↦
        TauCeti.eventually_shrinkingCompactNhds.2 ⟨U, hU, fun _ hs _ _ ↦ hs⟩)
      (TauCeti.eventually_shrinkingCompactNhds.2
        ⟨univ, univ_mem, fun _ _ _ hn ↦ (m.measure_pos_of_mem_nhds hn).ne'⟩)
  · -- Without compact neighborhoods of `x` the filter is trivial.
    exact fun _ _ ↦ TauCeti.eventually_shrinkingCompactNhds.2
      ⟨univ, univ_mem, fun s _ hs hn ↦ (hx ⟨s, hs, hn⟩).elim⟩

end SmallSetsBochner

section Ball

open scoped ENNReal

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {f : E → ℝ≥0∞} {x : E}

/-- At a point `x` of lower semicontinuity, the value of an extended nonnegative function is at most
the lower limit of its means over balls shrinking to `x`, for a measure `ν` whose support contains
`x` and which is finite on some neighborhood of `x`. -/
theorem LowerSemicontinuousAt.le_liminf_setLAverage_ball (hf : LowerSemicontinuousAt f x)
    {ν : Measure E} (hx : x ∈ ν.support) (hν : ν.FiniteAtFilter (𝓝 x)) :
    f x ≤ liminf (fun r ↦ ⨍⁻ y in Metric.ball x r, f y ∂ν) (𝓝[>] 0) :=
  have hs := (TauCeti.tendsto_ball_smallSets x).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  hf.le_liminf_setLAverage hs
    (eventually_mem_nhdsWithin.mono fun _ hr ↦
      (Measure.mem_support_iff_forall x |>.1 hx _ (Metric.ball_mem_nhds x hr)).ne')
    ((hs.eventually hν.eventually).mono fun _ hr ↦ hr.ne)

omit [OpensMeasurableSpace E] in
/-- At a point of upper semicontinuity, the averages of an extended nonnegative function over
shrinking balls are at most its value in the limit. No measurability or finiteness assumption is
needed: the average is at most the supremum of the function over the ball, also when the ball has
zero or infinite measure. -/
theorem UpperSemicontinuousAt.limsup_setLAverage_ball_le (hf : UpperSemicontinuousAt f x)
    (μ : Measure E) :
    limsup (fun r ↦ ⨍⁻ y in Metric.ball x r, f y ∂μ) (𝓝[>] 0) ≤ f x :=
  hf.limsup_setLAverage_le ((TauCeti.tendsto_ball_smallSets x).mono_left nhdsWithin_le_nhds)

/-- At a point `x` of continuity of an extended nonnegative function, its means over balls shrinking
to `x` tend to its value, which may be infinite, for a measure `ν` whose support contains `x` and
which is finite on some neighborhood of `x`. -/
theorem ContinuousAt.tendsto_setLAverage_ball (hf : ContinuousAt f x) {ν : Measure E}
    (hx : x ∈ ν.support) (hν : ν.FiniteAtFilter (𝓝 x)) :
    Tendsto (fun r ↦ ⨍⁻ y in Metric.ball x r, f y ∂ν) (𝓝[>] 0) (𝓝 (f x)) :=
  tendsto_of_le_liminf_of_limsup_le (hf.lowerSemicontinuousAt.le_liminf_setLAverage_ball hx hν)
    (hf.upperSemicontinuousAt.limsup_setLAverage_ball_le ν)

end Ball
