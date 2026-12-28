/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.Measure.Stieltjes.InverseClock
import TauCeti.Probability.Process.HittingTime.InverseClock

/-!
# Differentiation from the left for Stieltjes measures

Let `f` be a Stieltjes function on a time axis with a least element, and let `h` be locally
integrable for the Stieltjes measure `df`. For `df`-almost every time `t`, the averages of `h` over
the intervals `(s, t]` converge to `h t` as `s` increases to `t`. The intervals lie on one side of
`t` and `df` need not be doubling, so this is not an instance of the differentiation theorem for a
Vitali family given by balls.

The time axis may have gaps. If `p` is the immediate predecessor of `t` then no times increase
strictly to `t`, and the statement is replaced by its discrete form: the average over
`(p, t] = {t}` is `h t`.

The proof has two parts. At an atom of `df` the averages converge by continuity of measures. The
other times are reached through the inverse `T x = inf {t | x < f t}` of the clock `f`, which maps
Lebesgue measure to `df`: there the average of `h` over `(s, t]` is a difference quotient of the
primitive of `h ∘ T` between `f s` and `f t`, and Lebesgue's differentiation theorem on the real
line applies.

## Main results

* `StieltjesFunction.ae_tendsto_setAverage_Ioc_nhdsLT`: convergence of the averages over `(s, t]`.
* `StieltjesFunction.ae_setAverage_Ioc_eq_of_covBy`: the discrete form at a time with an immediate
  predecessor.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter 0, §4, for the inverse of an increasing right-continuous function.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace StieltjesFunction

variable {R : Type*} [ConditionallyCompleteLinearOrder R] [OrderBot R] [TopologicalSpace R]
  [OrderTopology R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [OrderBot R] in
/-- The atoms of a Stieltjes measure are countable. -/
private theorem countable_setOfPred_toMeasure_singleton_ne_zero (f : StieltjesFunction R) :
    {t | f.toMeasure {t} ≠ 0}.Countable := by
  simpa only [pos_iff_ne_zero] using Measure.countable_meas_pos_of_disjoint_iUnion
    (μ := f.toMeasure) (fun t : R ↦ measurableSet_singleton t)
    fun _ _ h ↦ disjoint_singleton.2 h

/-- Away from the atoms, `f` is a left inverse of its inverse clock: `f (T x) = x`. -/
private theorem apply_untopA_hittingAfter_Ioi (f : StieltjesFunction R) {x : ℝ} (hx : f ⊥ ≤ x)
    (htop : hittingAfter f (Ioi x) ⊥ ≠ ⊤)
    (h0 : f.toMeasure {(hittingAfter f (Ioi x) ⊥).untopA} = 0) :
    f (hittingAfter f (Ioi x) ⊥).untopA = x := by
  set t := (hittingAfter f (Ioi x) ⊥).untopA with ht
  have hc := isRightContinuous_iff_continuousWithinAt_Ici.2 f.right_continuous
  have hle : hittingAfter f (Ioi x) ⊥ ≤ t := (WithTop.untopA_le_iff htop).1 le_rfl
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (f.mono.le_apply_of_hittingAfter_Ioi_le hc hle)
  -- All levels in `(x, f t)` have the same inverse `t`, so `{t}` has positive measure.
  have hm := f.measurable_untopA_hittingAfter_Ioi
  rw [← f.map_hittingAfter_Ioi, Measure.map_apply hm (measurableSet_singleton t),
    Measure.restrict_apply (hm (measurableSet_singleton t))] at h0
  refine (ENNReal.ofReal_pos.2 (sub_pos.2 hlt)).ne' (Real.volume_Ioo ▸ measure_mono_null ?_ h0)
  rintro y ⟨hxy, hyt⟩
  have hyt' : hittingAfter f (Ioi y) ⊥ ≤ t := hittingAfter_le_of_mem bot_le hyt
  have hytop := ne_top_of_le_ne_top WithTop.coe_ne_top hyt'
  refine ⟨le_antisymm ((WithTop.untopA_le_iff hytop).2 hyt') ?_, hx.trans hxy.le, hytop⟩
  exact WithTop.untopA_mono hytop (monotone_hittingAfter_Ioi f ⊥ hxy.le)

/-- A property that holds for Lebesgue-almost every level holds at the level `f t`, with inverse
`T (f t) = t`, for `df`-almost every time `t` that is not an atom. -/
private theorem ae_of_ae_level (f : StieltjesFunction R) {p : ℝ → Prop} (hp : ∀ᵐ x, p x) :
    ∀ᵐ t ∂f.toMeasure, f.toMeasure {t} = 0 → p (f t) ∧
      (hittingAfter f (Ioi (f t)) ⊥).untopA = t ∧ hittingAfter f (Ioi (f t)) ⊥ ≠ ⊤ := by
  have hm := f.measurable_untopA_hittingAfter_Ioi
  obtain ⟨N, hpN, hN, hN0⟩ := exists_measurable_superset_of_null hp
  have hf : Measurable f := f.mono.measurable
  have hS : MeasurableSet {t | f.toMeasure {t} = 0 → f t ∈ Nᶜ ∧
      (hittingAfter f (Ioi (f t)) ⊥).untopA = t ∧ hittingAfter f (Ioi (f t)) ⊥ ≠ ⊤} := by
    have h1 : MeasurableSet {t | f.toMeasure {t} ≠ 0} :=
      f.countable_setOfPred_toMeasure_singleton_ne_zero.measurableSet
    have h2 : MeasurableSet {t | (hittingAfter f (Ioi (f t)) ⊥).untopA = t} :=
      measurableSet_eq_fun (hm.comp hf) measurable_id
    have h3 : MeasurableSet {t | hittingAfter f (Ioi (f t)) ⊥ ≠ ⊤} :=
      (((monotone_hittingAfter_Ioi f ⊥).measurable.comp hf) (measurableSet_singleton ⊤)).compl
    convert h1.union ((hf hN.compl).inter (h2.inter h3)) using 1
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, imp_iff_not_or, ne_eq]
  suffices h : ∀ᵐ t ∂f.toMeasure, f.toMeasure {t} = 0 → f t ∈ Nᶜ ∧
      (hittingAfter f (Ioi (f t)) ⊥).untopA = t ∧ hittingAfter f (Ioi (f t)) ⊥ ≠ ⊤ by
    filter_upwards [h] with t ht h0
    exact ⟨not_not.1 fun hn ↦ (ht h0).1 (hpN hn), (ht h0).2⟩
  rw [← f.map_hittingAfter_Ioi, ae_map_iff hm.aemeasurable (by rwa [f.map_hittingAfter_Ioi]),
    f.map_hittingAfter_Ioi]
  have hSm : MeasurableSet {s | f ⊥ ≤ s ∧ hittingAfter f (Ioi s) ⊥ ≠ ⊤} :=
    measurableSet_Ici.inter
      ((monotone_hittingAfter_Ioi f ⊥).measurable (measurableSet_singleton ⊤)).compl
  filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hN0)]
    with x hx hxN h0
  rw [f.apply_untopA_hittingAfter_Ioi hx.1 hx.2 h0]
  exact ⟨hxN, rfl, hx.2⟩

omit [OrderBot R] in
/-- At a time which is neither an atom of `df` nor preceded immediately by another time, `f` is
continuous from the left. -/
private theorem tendsto_nhdsLT_of_toMeasure_singleton_eq_zero (f : StieltjesFunction R) {t : R}
    (ht : ∀ p, ¬ p ⋖ t) (h0 : f.toMeasure {t} = 0) : Tendsto f (𝓝[<] t) (𝓝 (f t)) := by
  rw [f.toMeasure_singleton_of_forall_not_covBy ht, ENNReal.ofReal_eq_zero, sub_nonpos] at h0
  exact (f.mono.leftLim_le le_rfl).antisymm h0 ▸ f.mono.tendsto_leftLim t

/-- Differentiation from the left at the atoms of `df`: the averages over `(s, t]` converge to the
average over `{t}`. -/
private theorem tendsto_setAverage_Ioc_of_toMeasure_singleton_ne_zero (f : StieltjesFunction R)
    {h : R → E} {t : R} (hh : IntegrableOn h (Ioc ⊥ t) f.toMeasure)
    (h0 : f.toMeasure {t} ≠ 0) :
    Tendsto (fun s ↦ ⨍ u in Ioc s t, h u ∂f.toMeasure) (𝓝[<] t)
      (𝓝 (⨍ u in {t}, h u ∂f.toMeasure)) := by
  obtain rfl | ht := eq_or_ne t ⊥
  · simp
  have hbt : ⊥ < t := bot_lt_iff_ne_bot.2 ht
  simp only [setAverage_eq]
  refine Tendsto.smul (Tendsto.inv₀ ?_ ?_) ?_
  · exact (ENNReal.tendsto_toReal (measure_singleton_lt_top.ne)).comp
      (tendsto_measure_Ioc_nhdsLT ⟨⊥, hbt, by simp⟩)
  · exact (measureReal_ne_zero_iff measure_singleton_lt_top.ne).2 h0
  · have hlim := (hh.mono_set Ioo_subset_Ioc_self).tendsto_integral_Ioc_nhdsLT.const_sub
      (∫ u in Ioc ⊥ t, h u ∂f.toMeasure)
    have hsplit := setIntegral_union (f := h) (μ := f.toMeasure) (s := Ioo ⊥ t) (t := {t})
      (by simp) (measurableSet_singleton t) (hh.mono_set Ioo_subset_Ioc_self)
      (hh.mono_set (by simpa using hbt))
    rw [Ioo_union_right hbt] at hsplit
    rw [hsplit, add_sub_cancel_left, ← hsplit] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    rw [sub_eq_iff_eq_add', ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hh.mono_set (Ioc_subset_Ioc_right hs.le)) (hh.mono_set (Ioc_subset_Ioc_left bot_le)),
      Ioc_union_Ioc_eq_Ioc bot_le hs.le]

/-- The averages over `(s, t]` are difference quotients of a primitive of `h ∘ T` between the levels
`f s` and `f t`. Here `H` is `h ∘ T` on the levels that `f` exceeds. -/
private theorem setAverage_Ioc_eq_slope (f : StieltjesFunction R) {h : R → E}
    (hh : AEStronglyMeasurable h f.toMeasure) {H : ℝ → E}
    (hH : ∀ a b, IntervalIntegrable H volume a b)
    (hHh : ∀ x, f ⊥ ≤ x → hittingAfter f (Ioi x) ⊥ ≠ ⊤ → H x = h (hittingAfter f (Ioi x) ⊥).untopA)
    {s t : R} (hst : s ≤ t) :
    ⨍ u in Ioc s t, h u ∂f.toMeasure = slope (fun x ↦ ∫ y in (0 : ℝ)..x, H y) (f t) (f s) := by
  have hcongr : ∫ x in Ioo (f s) (f t), h (hittingAfter f (Ioi x) ⊥).untopA =
      ∫ x in Ioo (f s) (f t), H x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ (hHh x ?_ ?_).symm
    · exact (f.mono bot_le).trans hx.1.le
    · exact ne_top_of_le_ne_top WithTop.coe_ne_top (hittingAfter_le_of_mem bot_le hx.2)
  rw [setAverage_eq, f.setIntegral_Ioc_toMeasure_eq_setIntegral_hittingAfter_Ioi hh,
    integral_Ioc_eq_integral_Ioo, hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (f.mono hst), slope_comm, slope_def_module,
    intervalIntegral.integral_interval_sub_left (hH _ _) (hH _ _), measureReal_def,
    f.toMeasure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 (f.mono hst))]

variable [CompleteSpace E]

/-- Differentiation from the left for a globally integrable function. -/
private theorem ae_tendsto_setAverage_Ioc_nhdsLT_of_integrable (f : StieltjesFunction R) {h : R → E}
    (hh : Integrable h f.toMeasure) :
    ∀ᵐ t ∂f.toMeasure,
      Tendsto (fun s ↦ ⨍ u in Ioc s t, h u ∂f.toMeasure) (𝓝[<] t) (𝓝 (h t)) := by
  have hm := f.measurable_untopA_hittingAfter_Ioi
  set S : Set ℝ := {s | f ⊥ ≤ s ∧ hittingAfter f (Ioi s) ⊥ ≠ ⊤} with hS
  have hSm : MeasurableSet S := measurableSet_Ici.inter
    ((monotone_hittingAfter_Ioi f ⊥).measurable (measurableSet_singleton ⊤)).compl
  set H : ℝ → E := S.indicator fun x ↦ h (hittingAfter f (Ioi x) ⊥).untopA
  have hH : Integrable H := by
    rw [← f.map_hittingAfter_Ioi] at hh
    exact (integrable_indicator_iff hSm).2 ((integrable_map_measure hh.1 hm.aemeasurable).1 hh)
  have hHh (x : ℝ) (h1 : f ⊥ ≤ x) (h2 : hittingAfter f (Ioi x) ⊥ ≠ ⊤) :
      H x = h (hittingAfter f (Ioi x) ⊥).untopA := indicator_of_mem (show x ∈ S from ⟨h1, h2⟩) _
  -- Outside countably many levels, `f` takes its value only once.
  have hC : ∀ᵐ x, ¬ ∃ s t, s ∈ univ ∧ t ∈ univ ∧ s < t ∧ f s = x ∧ f t = x :=
    measure_eq_zero_iff_ae_notMem.1
      ((f.mono.monotoneOn univ).countable_setOfPred_two_preimages.measure_zero volume)
  have hD := LocallyIntegrable.ae_hasDerivAt_integral hH.locallyIntegrable
  filter_upwards [f.ae_of_ae_level (hD.and hC)] with t ht
  by_cases h0 : f.toMeasure {t} = 0
  · obtain ⟨⟨hd, hinj⟩, hT, htop⟩ := ht h0
    by_cases hp : ∃ p, p ⋖ t
    · obtain ⟨p, hp⟩ := hp
      simp [hp.nhdsLT]
    have hlt {s : R} (hs : s < t) : f s < f t :=
      (f.mono hs.le).lt_of_ne fun he ↦ hinj ⟨s, t, mem_univ _, mem_univ _, hs, he, rfl⟩
    have hlim : Tendsto f (𝓝[<] t) (𝓝[≠] f t) := tendsto_nhdsWithin_iff.2
      ⟨f.tendsto_nhdsLT_of_toMeasure_singleton_eq_zero (not_exists.1 hp) h0,
        eventually_mem_nhdsWithin.mono fun s hs ↦ (hlt hs).ne⟩
    rw [hHh _ (f.mono bot_le) htop, hT] at hd
    refine ((hasDerivAt_iff_tendsto_slope.1 (hd 0)).comp hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (f.setAverage_Ioc_eq_slope hh.1 (fun a b ↦ hH.intervalIntegrable) hHh (le_of_lt hs)).symm
  · convert f.tendsto_setAverage_Ioc_of_toMeasure_singleton_ne_zero hh.integrableOn h0
    rw [setAverage_eq, integral_singleton, smul_smul, inv_mul_cancel₀
      ((measureReal_ne_zero_iff measure_singleton_lt_top.ne).2 h0), one_smul]

/-- **Differentiation from the left for Stieltjes measures.** If `h` is locally integrable for the
Stieltjes measure of `f`, then for almost every time `t` the averages of `h` over the intervals
`(s, t]` converge to `h t` as `s` increases to `t`. At a time without earlier times arbitrarily
close to it the statement is void; see `StieltjesFunction.ae_setAverage_Ioc_eq_of_covBy`. -/
theorem ae_tendsto_setAverage_Ioc_nhdsLT (f : StieltjesFunction R) {h : R → E}
    (hh : LocallyIntegrable h f.toMeasure) :
    ∀ᵐ t ∂f.toMeasure,
      Tendsto (fun s ↦ ⨍ u in Ioc s t, h u ∂f.toMeasure) (𝓝[<] t) (𝓝 (h t)) := by
  obtain ⟨b, -, hb⟩ := exists_seq_monotone_tendsto_atTop_atTop R
  have key (n : ℕ) := f.ae_tendsto_setAverage_Ioc_nhdsLT_of_integrable
    ((integrable_indicator_iff measurableSet_Icc).2
      (hh.integrableOn_isCompact (isCompact_Icc (a := ⊥) (b := b n))))
  filter_upwards [ae_all_iff.2 key] with t ht
  obtain ⟨n, hn⟩ := (hb.eventually_ge_atTop t).exists
  have h1 : (Icc ⊥ (b n)).indicator h t = h t := indicator_of_mem (by exact ⟨bot_le, hn⟩) _
  refine h1 ▸ (ht n).congr fun s ↦ ?_
  simp only [setAverage_eq]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
    indicator_of_mem (by exact ⟨bot_le, hu.2.trans hn⟩) _

omit [OrderBot R] in
/-- **Differentiation from the left at the gaps of the time axis.** For almost every time `t` of a
Stieltjes measure, if `t` has an immediate predecessor `p`, then the average of `h` over
`(p, t] = {t}` is `h t`. -/
theorem ae_setAverage_Ioc_eq_of_covBy (f : StieltjesFunction R) (h : R → E) :
    ∀ᵐ t ∂f.toMeasure, ∀ p, p ⋖ t → ⨍ u in Ioc p t, h u ∂f.toMeasure = h t := by
  have hnull : f.toMeasure ({t | 𝓝[<] t = ⊥} ∩ {t | f.toMeasure {t} = 0}) = 0 :=
    (measure_null_iff_singleton (countable_setOfPred_isolated_left.mono inter_subset_left)).2
      fun t ht ↦ ht.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht p hp
  have h0 : f.toMeasure {t} ≠ 0 := fun h0 ↦ ht ⟨hp.nhdsLT, h0⟩
  rw [hp.Ioc_eq, setAverage_eq, integral_singleton, smul_smul, inv_mul_cancel₀
    ((measureReal_ne_zero_iff measure_singleton_lt_top.ne).2 h0), one_smul]

end StieltjesFunction
