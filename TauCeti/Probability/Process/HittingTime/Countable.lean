/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Process.HittingTime
import TauCeti.Topology.Order.LeftRight

/-!
# Countable descriptions of open-set and level hits

For any right-continuous path on a conditionally complete linear order with closed rays, the
first hit of an open set from any starting time `a` can be computed using any dense family of
sampling times containing the times `t` isolated on the right, that is, those with `𝓝[>] t = ⊥`.
If the time axis has the order topology, these are the greatest element if there is one and the
times which have a successor, so that every dense family qualifies on a densely ordered axis
without greatest element. When moreover the time axis is second-countable, a countable such family
exists, making open-set hitting times ambient-measurable for everywhere right-continuous processes
and almost-everywhere measurable under almost-sure right-continuity.

For a continuous path on a conditionally complete linear order with the order topology, the first
hit of a closed upper level from any starting time is the supremum of the first strict hits of
levels approaching it from below. Strict hits being hits of open sets, this makes closed level hits
of real processes on a second-countable order with a least element ambient-measurable when all the
paths are continuous, and almost-everywhere measurable when almost all of them are.

This distinction matters on raw filtrations: almost-sure continuity alone does not make a
literal pathwise hitting time a stopping time. The measurable representative supplied here is
suitable for probability estimates comparing sampled hits with continuous-path level hits; no
stopping-time property is asserted for it. Lower closed-level hitting times also converge to
the limiting closed-level hit, including when that hit is infinite. For a continuous path on any
conditionally complete linear order with the order topology, first entrance from an arbitrary
starting time into an open set is computed along any dense subset of future times, whether or not it
contains the times isolated on the right.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Chapter 1, §§2 and 5.
-/

public section

open MeasureTheory Set Filter Topology

namespace MeasureTheory

/-- The native hitting time is the infimum, in the extended time order, of all actual hits.
The empty set of hits has infimum infinity. -/
theorem hittingAfter_eq_iInf {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι]
    (X : ι → Ω → E) (s : Set E) (a : ι) (ω : Ω) :
    Function.hittingAfter (X · ω) s a = ⨅ t, ⨅ (_ : a ≤ t ∧ X t ω ∈ s), (t : WithTop ι) := by
  classical
  simp only [Function.hittingAfter_def]
  split_ifs with h
  · rw [WithTop.coe_sInf (s := {t | a ≤ t ∧ X t ω ∈ s}) ⟨h.choose, h.choose_spec⟩]
    simp only [mem_ofPred_eq]
  · symm
    exact iInf_eq_top.2 fun t ↦ iInf_eq_top.2 fun ht ↦ (h ⟨t, ht⟩).elim

end MeasureTheory

namespace IsRightContinuous

open scoped Classical in
/-- Hits of an open set from a starting time `a` by a right-continuous path `f` on a conditionally
complete linear order with closed rays can be computed from any dense family of sampling times
containing the times `t` isolated on the right, that is, those with `𝓝[>] t = ⊥`. This condition
cannot be dropped: right-continuity at such a time `t`, for instance a greatest element, is vacuous,
and a hit occurring only at `t` would be missed. On a densely ordered time axis without greatest
element and with the order topology, no time is isolated on the right and every dense family
satisfies it. -/
theorem hittingAfter_eq_iInf_of_isOpen {ι E κ : Type*} [ConditionallyCompleteLinearOrder ι]
    [TopologicalSpace ι] [ClosedIicTopology ι] [ClosedIciTopology ι] [TopologicalSpace E]
    {f : ι → E} (hf : IsRightContinuous f) {U : Set E} (hU : IsOpen U) {d : κ → ι}
    (hd : DenseRange d) (hiso : ∀ t, 𝓝[>] t = ⊥ → t ∈ range d) (a : ι) :
    Function.hittingAfter f U a = ⨅ k, if a ≤ d k ∧ f (d k) ∈ U then (d k : WithTop ι) else ⊤ := by
  have : Nonempty ι := ⟨a⟩
  have : Nonempty κ := hd.nonempty
  refine (ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun k ↦ ?_) fun b hb ↦ ?_).symm
  · split_ifs with hk
    · exact Function.hittingAfter_le_of_mem hk.1 hk.2
    · exact le_top
  · cases b with
    | top =>
      obtain ⟨t, hat, htU⟩ : ∃ t, a ≤ t ∧ f t ∈ U := by
        by_contra h
        exact hb.ne_top (Function.hittingAfter_eq_top_iff.mpr (by simpa using h))
      obtain ⟨_, ⟨k, rfl⟩, hk, hUk⟩ :=
        Dense.exists_mem_Ici_apply_mem hd (hiso t) (hf t) (hU.mem_nhds htU)
      exact ⟨k, by simp [hat.trans hk, hUk]⟩
    | coe v =>
      obtain ⟨t, ht, htU⟩ := Function.hittingAfter_lt_iff.1 hb
      obtain ⟨_, ⟨k, rfl⟩, hk, hUk⟩ :=
        Dense.exists_mem_Ico_apply_mem hd (hiso t) ht.2 (hf t) (hU.mem_nhds htU)
      exact ⟨k, by simp [ht.1.trans hk.1, hUk, hk.2]⟩

end IsRightContinuous

open scoped Classical in
/-- Hits of an open set from starting time `a` by a continuous path can be computed from any
dense family of sampling times in `Set.Ici a`, without assuming `[DenselyOrdered ι]`. -/
theorem Continuous.hittingAfter_eq_iInf_Ici_of_isOpen {ι Ω E κ : Type*}
    [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [TopologicalSpace E] {Y : ι → Ω → E} {ω : Ω} (hf : Continuous (Y · ω)) {U : Set E}
    (hU : IsOpen U) {a : ι} {d : κ → Ici a} (hd : DenseRange d) :
    Function.hittingAfter (Y · ω) U a =
      ⨅ k, if Y (d k) ω ∈ U then ((d k : ι) : WithTop ι) else ⊤ := by
  classical
  obtain ⟨k₀, _⟩ := hd.exists_mem_open isOpen_univ ⟨⟨a, le_rfl⟩, trivial⟩
  have : Nonempty κ := ⟨k₀⟩
  have hbdd : BddBelow (range fun k ↦ if Y (d k) ω ∈ U then ((d k : ι) : WithTop ι) else ⊤) :=
    ⟨(a : WithTop ι), by rintro _ ⟨k, rfl⟩; dsimp only; split_ifs <;>
      [exact WithTop.coe_le_coe.mpr (d k).property; exact le_top]⟩
  refine le_antisymm (le_ciInf fun k ↦ ?_) (le_of_forall_gt fun b hb ↦ ?_)
  · split_ifs with hk <;> [exact Function.hittingAfter_le_of_mem (d k).property hk; exact le_top]
  · cases b with
    | top =>
      obtain ⟨t, hta, htU⟩ : ∃ t ≥ a, Y t ω ∈ U := by
        by_contra! hno; exact hb.ne_top (Function.hittingAfter_eq_top_iff.mpr hno)
      obtain ⟨k, hk : Y (d k) ω ∈ U⟩ :=
        hd.exists_mem_open (hU.preimage (hf.comp continuous_subtypeVal)) ⟨⟨t, hta⟩, htU⟩
      exact (ciInf_le hbdd k).trans_lt (by simp only [ite_eq_left hk, WithTop.coe_lt_top])
    | coe c =>
      obtain ⟨t, ⟨hta, htc⟩, htU⟩ := Function.hittingAfter_lt_iff.mp hb
      obtain ⟨k, hkc : (d k : ι) < c, hkU : Y (d k) ω ∈ U⟩ := hd.exists_mem_open
        ((isOpen_Iio.preimage continuous_subtypeVal).inter
          (hU.preimage (hf.comp continuous_subtypeVal))) ⟨⟨t, hta⟩, htc, htU⟩
      exact (ciInf_le hbdd k).trans_lt (by simp only [ite_eq_left hkU, WithTop.coe_lt_coe, hkc])

open scoped Classical in
/-- Hits of an open set from `⊥` by a continuous path can be computed from any dense family of
sampling times, without assuming `[DenselyOrdered ι]`. -/
theorem Continuous.hittingAfter_eq_iInf_of_isOpen {ι Ω E κ : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [TopologicalSpace E] {X : ι → Ω → E} {ω : Ω} (hf : Continuous (X · ω)) {U : Set E}
    (hU : IsOpen U) {d : κ → ι} (hd : DenseRange d) :
    Function.hittingAfter (X · ω) U ⊥ = ⨅ k, if X (d k) ω ∈ U then (d k : WithTop ι) else ⊤ := by
  let toIci (s : ι) : Ici (⊥ : ι) := ⟨s, bot_le⟩
  have hsurj : Function.Surjective toIci := fun t ↦ ⟨t.val, Subtype.ext rfl⟩
  exact hf.hittingAfter_eq_iInf_Ici_of_isOpen hU
    (hsurj.denseRange.comp hd (continuous_id.subtype_mk _))

namespace Continuous

variable {ι β κ : Type*} [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
  {f : ι → β} {a : ι} {c : β} {l : Filter κ} {θ : κ → β}

/-- If a continuous path has not hit the closed upper level `c` by time `t`, then it has not hit
the levels sufficiently close to `c` by time `t` either. The index may have gaps and a greatest
element. -/
theorem eventually_lt_hittingAfter_Ici (hf : Continuous f) (hθ : Tendsto θ l (𝓝 c)) {t : ι}
    (ht : (t : WithTop ι) < Function.hittingAfter f (Ici c) a) :
    ∀ᶠ n in l, (t : WithTop ι) < Function.hittingAfter f (Ici (θ n)) a := by
  rcases lt_or_ge t a with hta | hat
  · exact .of_forall fun n ↦
      (WithTop.coe_lt_coe.2 hta).trans_le (Function.start_le_hittingAfter _ _ _)
  · obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hat) hf.continuousOn
    have huc : f u < c := not_le.1 <| Function.notMem_of_lt_hittingAfter hu.1
      ((WithTop.coe_le_coe.2 hu.2).trans_lt ht)
    filter_upwards [hθ.eventually (eventually_gt_nhds huc)] with n hn
    refine lt_of_not_ge fun h ↦ ?_
    obtain ⟨v, hv, hvn⟩ := (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
      (X := fun t (_ : Unit) ↦ f t) (ω := ()) hf.isRightContinuous).1 h
    exact (hn.trans_le hvn).not_ge (hmax hv)

/-- Closed upper-level hits are limits of hits of levels approaching from below. No
monotonicity of the levels and no finiteness of the limiting hitting time are required. -/
theorem tendsto_hittingAfter_Ici (hf : Continuous f) (hθc : ∀ n, θ n ≤ c)
    (hθ : Tendsto θ l (𝓝 c)) :
    Tendsto (fun n ↦ Function.hittingAfter f (Ici (θ n)) a) l
      (𝓝 (Function.hittingAfter f (Ici c) a)) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ .of_forall fun n ↦
    (Function.hittingAfter_set_antitone f a (Ici_subset_Ici.2 (hθc n))).trans_lt hb⟩
  lift b to ι using hb.ne_top
  exact hf.eventually_lt_hittingAfter_Ici hθ hb

/-- A closed upper-level hit of a continuous path is the supremum of its strict hits of levels
approaching from below. -/
theorem hittingAfter_Ici_eq_iSup {ι : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] {f : ι → β} {a : ι} [l.NeBot] (hf : Continuous f)
    (hθc : ∀ n, θ n < c) (hθ : Tendsto θ l (𝓝 c)) :
    Function.hittingAfter f (Ici c) a = ⨆ n, Function.hittingAfter f (Ioi (θ n)) a := by
  refine le_antisymm (le_of_tendsto (hf.tendsto_hittingAfter_Ici (fun n ↦ (hθc n).le) hθ) ?_)
    (iSup_le fun n ↦ Function.hittingAfter_set_antitone f a fun x hx ↦ (hθc n).trans_le hx)
  exact .of_forall fun n ↦ (Function.hittingAfter_set_antitone f a Ioi_subset_Ici_self).trans
    (le_iSup (fun j ↦ Function.hittingAfter f (Ioi (θ j)) a) n)

end Continuous

namespace TauCeti.Probability

section Open

open scoped Classical in
/-- The sampled entrance time at a fixed time `s`, equal to `s` if `a ≤ s` and the value lies in the
measurable set `U` and to `⊤` otherwise, is a measurable function of the value. -/
private theorem measurable_ite_le_and_mem {ι E : Type*} [LinearOrder ι]
    [MeasurableSpace (WithTop ι)] [MeasurableSpace E] {U : Set E} (hU : MeasurableSet U) (a s : ι) :
    Measurable fun x : E ↦ if a ≤ s ∧ x ∈ U then (s : WithTop ι) else ⊤ :=
  .ite ((MeasurableSet.const _).inter hU) measurable_const measurable_const

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω}
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {X : ι → Ω → E}

/-- For any open target `U` and starting time `a`, there is an ambient-measurable representative
which agrees with the native hitting time `Function.hittingAfter (X · ω) U a` on every
right-continuous path. -/
theorem exists_measurable_eq_hittingAfter_of_isOpen (hX : ∀ t, Measurable (X t))
    {U : Set E} (hU : IsOpen U) (a : ι) :
    ∃ τ : Ω → WithTop ι, Measurable τ ∧
      ∀ ω, IsRightContinuous (fun t ↦ X t ω) → τ ω = Function.hittingAfter (X · ω) U a := by
  classical
  obtain ⟨D, hDc, hD, hiso⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  have : Countable D := hDc.to_subtype
  let d : D → ι := Subtype.val
  refine ⟨fun ω ↦ ⨅ k, if a ≤ d k ∧ X (d k) ω ∈ U then (d k : WithTop ι) else ⊤,
    .iInf fun k ↦ (measurable_ite_le_and_mem hU.measurableSet a (d k)).comp (hX (d k)),
    fun ω hω ↦ (hω.hittingAfter_eq_iInf_of_isOpen hU hD.denseRange_subtypeVal
      (by simpa only [d, Subtype.range_coe] using hiso) a).symm⟩

/-- Open-set hits of an everywhere right-continuous process with measurable evaluations are
ambient-measurable. -/
theorem measurable_hittingAfter_of_isOpen_of_isRightContinuous (hX : ∀ t, Measurable (X t))
    (hrc : ∀ ω, IsRightContinuous (fun t ↦ X t ω)) {U : Set E} (hU : IsOpen U) (a : ι) :
    Measurable (fun ω ↦ Function.hittingAfter (X · ω) U a) := by
  obtain ⟨τ, hτ, heq⟩ := exists_measurable_eq_hittingAfter_of_isOpen hX hU a
  have h : τ = fun ω ↦ Function.hittingAfter (X · ω) U a := funext fun ω ↦ heq ω (hrc ω)
  rwa [h] at hτ

/-- Open-set hits of a process with almost everywhere measurable evaluations and almost-surely
right-continuous paths are almost-everywhere measurable, even on an incomplete ambient space. -/
theorem aemeasurable_hittingAfter_of_isOpen_of_isRightContinuous {P : Measure Ω}
    (hX : ∀ t, AEMeasurable (X t) P) (hrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ X t ω))
    {U : Set E} (hU : IsOpen U) (a : ι) :
    AEMeasurable (fun ω ↦ Function.hittingAfter (X · ω) U a) P := by
  classical
  obtain ⟨D, hDc, hD, hiso⟩ := TopologicalSpace.exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  have : Countable D := hDc.to_subtype
  refine (AEMeasurable.iInf fun k : D ↦
    (measurable_ite_le_and_mem hU.measurableSet a (k : ι)).comp_aemeasurable (hX k)).congr ?_
  filter_upwards [hrc] with ω hω
  exact (hω.hittingAfter_eq_iInf_of_isOpen hU hD.denseRange_subtypeVal
    (by simpa only [Subtype.range_coe] using hiso) a).symm

end Open

section Level

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {X : ι → Ω → ℝ}

/-- There is an ambient-measurable representative of a closed level hit which agrees with the
native hitting time on every continuous path. No measure or filtration is needed. -/
theorem exists_measurable_eq_hittingAfter_Ici (hX : ∀ t, Measurable (X t)) (c : ℝ) (a : ι) :
    ∃ τ : Ω → WithTop ι, Measurable τ ∧
      ∀ ω, Continuous (fun t ↦ X t ω) → τ ω = Function.hittingAfter (X · ω) (Ici c) a := by
  let θ : ℕ → ℝ := fun n ↦ c - 1 / (n + 1)
  have hθc : ∀ n, θ n < c := fun n ↦ sub_lt_self _ (by positivity)
  have hθ : Tendsto θ atTop (𝓝 c) := by
    simpa only [θ, sub_zero] using
      (tendsto_const_nhds (x := c)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  choose τ hτ heq using fun n ↦ exists_measurable_eq_hittingAfter_of_isOpen hX
    (isOpen_Ioi (a := θ n)) a
  refine ⟨fun ω ↦ ⨆ n, τ n ω, .iSup hτ, fun ω hω ↦ ?_⟩
  rw [hω.hittingAfter_Ici_eq_iSup hθc hθ]
  exact iSup_congr fun n ↦ heq n ω hω.isRightContinuous

/-- Closed level hits of an everywhere-continuous process with measurable evaluations are
ambient-measurable. -/
theorem measurable_hittingAfter_Ici (hX : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (c : ℝ) (a : ι) :
    Measurable (fun ω ↦ Function.hittingAfter (X · ω) (Ici c) a) := by
  obtain ⟨τ, hτ, heq⟩ := exists_measurable_eq_hittingAfter_Ici hX c a
  have h : τ = fun ω ↦ Function.hittingAfter (X · ω) (Ici c) a := funext fun ω ↦ heq ω (hc ω)
  rwa [h] at hτ

/-- Closed level hits of a process with measurable evaluations and almost-surely continuous
paths are almost-everywhere measurable, even on an incomplete ambient space. This does not
assert the raw-filtration stopping-time property. -/
theorem aemeasurable_hittingAfter_Ici {P : Measure Ω} (hX : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (c : ℝ) (a : ι) :
    AEMeasurable (fun ω ↦ Function.hittingAfter (X · ω) (Ici c) a) P := by
  obtain ⟨τ, hτ, heq⟩ := exists_measurable_eq_hittingAfter_Ici hX c a
  exact hτ.aemeasurable.congr (hc.mono fun ω hω ↦ heq ω hω)

end Level

end TauCeti.Probability
