/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Topology.ShrinkingCompactNhds
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Interval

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
zero, for any measure, and upper semicontinuity at a point bounds the limit superior of the averages
of an extended nonnegative function over shrinking balls by its value there.

On a linear order with a first-countable order topology whose open sets are measurable, let `h` be
integrable on an interval `(a, t]` of finite measure, with `a < t`. If `{t}` has positive mass, then
the averages of `h` over the intervals `(s, t]` converge to its average over `{t}` as `s` increases
to `t`. If `h` has values in a Banach space, this average is `h t`. If moreover the order topology
is second countable, then for a σ-finite measure and almost every `t`, if `t` has an immediate
predecessor `p`, then `(p, t] = {t}` and the average of `h` over `(p, t]` is `h t`, with no
integrability assumption.

## Main results

* `ContinuousAt.tendsto_setLAverage_shrinkingCompactNhds` gives convergence of averages
  of an extended nonnegative function over shrinking compact neighborhoods. The limit
  can be infinite.

* `ContinuousAt.tendsto_setAverage_ball_norm_sub`: continuity implies vanishing average deviation
  over shrinking balls.
* `UpperSemicontinuousAt.limsup_setLAverage_ball_le`: upper semicontinuity bounds the averages of
  an extended nonnegative function over shrinking balls by its value in the limit.
* `TauCeti.tendsto_setAverage_of_tendsto_measure_compl`: averages over sets whose complements
  have measures tending to zero converge to the average over the whole space. Neither finiteness
  of the measure nor measurability of the sets is needed.
* `TauCeti.tendsto_measureReal_inter_of_monotone`, `TauCeti.tendsto_setAverage_inter_of_monotone`:
  along an increasing sequence of sets covering `s`, the measures of and averages over the pieces
  of `s` converge to those over `s`.
* `MeasureTheory.IntegrableOn.tendsto_setAverage_Ioc_nhdsLT`: on a linear order with a
  first-countable order topology, convergence of the averages over `(s, t]` to the average over
  `{t}`, for a function integrable on some `(a, t]` of finite measure, with `a < t`, and `{t}` of
  positive mass.
* `MeasureTheory.ae_setAverage_Ioc_eq_of_covBy`: for a σ-finite measure on a linear order with a
  second-countable order topology, the average over `(p, t]` of a function with values in a Banach
  space is the value at `t`, for almost every `t` with an immediate predecessor `p`.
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

end TauCeti

namespace MeasureTheory

open Filter Set
open scoped ENNReal Topology

variable {R E : Type*} [MeasurableSpace R] {μ : Measure R} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h : R → E} {a t : R}

variable [LinearOrder R] [TopologicalSpace R] [OrderTopology R]

/-- **Averages over `(s, t]` at an atom.** On a linear order with a first-countable order topology
whose open sets are measurable, let `h` be integrable on an interval `(a, t]` of finite measure,
with `a < t`. If `t` is an atom, then the averages of `h` over `(s, t]` converge to its average over
`{t}` as `s` increases to `t`. If `h` has values in a Banach space, the limit is `h t`, by
`MeasureTheory.setAverage_singleton`. -/
theorem IntegrableOn.tendsto_setAverage_Ioc_nhdsLT [OpensMeasurableSpace R]
    [FirstCountableTopology R] (hh : IntegrableOn h (Ioc a t) μ) (hat : a < t)
    (hfin : μ (Ioc a t) ≠ ∞) (h0 : μ {t} ≠ 0) :
    Tendsto (fun s ↦ ⨍ u in Ioc s t, h u ∂μ) (𝓝[<] t) (𝓝 (⨍ u in {t}, h u ∂μ)) := by
  have htop : μ {t} ≠ ∞ :=
    measure_ne_top_of_subset (singleton_subset_iff.2 (right_mem_Ioc.2 hat)) hfin
  simp only [setAverage_eq]
  refine Tendsto.smul (Tendsto.inv₀ ?_ ((measureReal_ne_zero_iff htop).2 h0)) ?_
  · exact (ENNReal.tendsto_toReal htop).comp (tendsto_measure_Ioc_nhdsLT ⟨a, hat, hfin⟩)
  · have hlim := (hh.mono_set Ioo_subset_Ioc_self).tendsto_integral_Ioc_nhdsLT.const_sub
      (∫ u in Ioc a t, h u ∂μ)
    have hsplit := setIntegral_union (f := h) (μ := μ) (s := Ioo a t) (t := {t})
      (by simp) (measurableSet_singleton t) (hh.mono_set Ioo_subset_Ioc_self)
      (hh.mono_set (by simpa using hat))
    rw [Ioo_union_right hat] at hsplit
    rw [hsplit, add_sub_cancel_left, ← hsplit] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs
    rw [sub_eq_iff_eq_add', setIntegral_Ioc_add_setIntegral_Ioc hs.1.le hs.2.le hh]

/-- **Averages over the gaps of a linear order.** Let `μ` be a σ-finite measure on a linear order
with a second-countable order topology, and let `h` have values in a complete space. For almost
every point `t`, if `t` has an immediate predecessor `p`, then the average of `h` over
`(p, t] = {t}` is `h t`. Only the singletons need to be measurable. -/
theorem ae_setAverage_Ioc_eq_of_covBy [SecondCountableTopology R] [MeasurableSingletonClass R]
    [SigmaFinite μ] [CompleteSpace E] (h : R → E) :
    ∀ᵐ t ∂μ, ∀ p, p ⋖ t → ⨍ u in Ioc p t, h u ∂μ = h t := by
  have hnull : μ ({t | 𝓝[<] t = ⊥} ∩ {t | μ {t} = 0}) = 0 :=
    (measure_null_iff_singleton (countable_setOfPred_isolated_left.mono inter_subset_left)).2
      fun t ht ↦ ht.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht p hp
  rw [hp.Ioc_eq, setAverage_singleton h (fun h0 ↦ ht ⟨hp.nhdsLT, h0⟩) measure_singleton_lt_top.ne]

end MeasureTheory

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

/-- At a point of upper semicontinuity, the averages of an extended nonnegative function over
shrinking balls are at most its value in the limit. No measurability or finiteness assumption is
needed: the average is at most the supremum of the function over the ball, also when the ball has
zero or infinite measure. -/
theorem UpperSemicontinuousAt.limsup_setLAverage_ball_le {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {f : E → ENNReal} {x : E}
    (hf : UpperSemicontinuousAt f x) (μ : Measure E) :
    limsup (fun r ↦ ⨍⁻ y in Metric.ball x r, f y ∂μ) (𝓝[>] 0) ≤ f x := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ limsup_le_of_le ?_ ?_
  · isBoundedDefault
  obtain ⟨δ, hδ, hδc⟩ := Metric.eventually_nhds_iff_ball.1 (hf c hc)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  calc ⨍⁻ y in Metric.ball x r, f y ∂μ ≤ ⨍⁻ _ in Metric.ball x r, c ∂μ :=
        laverage_mono_ae ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
          fun y hy ↦ (hδc y (Metric.ball_subset_ball hr.2.le hy)).le)
    _ ≤ c := by
        rw [setLAverage_eq, setLIntegral_const]
        exact ENNReal.div_le_of_le_mul le_rfl

open Filter Set Topology TauCeti MeasureTheory
open scoped ENNReal

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [T2Space E] {f : E → ℝ≥0∞} {x : E}

/-- The mean of a function continuous at `x` converges to its value on arbitrary
shrinking compact neighborhoods. This also holds at an infinite value. -/
theorem ContinuousAt.tendsto_setLAverage_shrinkingCompactNhds (hf : ContinuousAt f x)
    (m : Measure E) [m.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts m] :
    Tendsto (fun s ↦ ⨍⁻ y in s, f y ∂m) (shrinkingCompactNhds x) (𝓝 (f x)) := by
  have bound {a b : ℝ≥0∞} (h : ∀ᶠ y in 𝓝 x, f y ∈ Icc a b) :
      ∀ᶠ s in shrinkingCompactNhds x, (⨍⁻ y in s, f y ∂m) ∈ Icc a b := by
    refine eventually_shrinkingCompactNhds.mpr ⟨_, h, fun s hs hk hn ↦ ?_⟩
    have : IsFiniteMeasure (m.restrict s) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
    have : NeZero (m.restrict s) :=
      ⟨Measure.restrict_eq_zero.not.mpr (m.measure_pos_of_mem_nhds hn).ne'⟩
    exact laverage_mem_Icc ((ae_restrict_mem hk.measurableSet).mono fun _ hy ↦ hs hy)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c, hbc, hc⟩ := exists_between hb
    exact (bound (a := c) (b := ⊤) ((hf.eventually (eventually_gt_nhds hc)).mono
      fun _ hy ↦ ⟨hy.le, le_top⟩)).mono fun _ hs ↦ hbc.trans_le hs.1
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    exact (bound (a := 0) (b := c) ((hf.eventually (eventually_lt_nhds hc)).mono
      fun _ hy ↦ ⟨bot_le, hy.le⟩)).mono fun _ hs ↦ hs.2.trans_lt hcb
