/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Topology.Order.LimWithin
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.CountableDiscontinuity
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Topology.Order.LeftRight

/-!
# Right limits of a process along a countable set of times

Let `X` be a strongly adapted process with values in a completely metrizable space, and `T` a
countable set of times. The process of the right limits of the paths of `X` along `T`,
`(t, ω) ↦ Function.rightLimWithin (X · ω) T t`, depends only on the values of `X` at `t` and at
countably many later times. This file proves that it is strongly adapted to the right-continuous
hull of the filtration.

Suppose moreover that the usual conditions hold, that `T` is dense and contains the times isolated
on the right, and that almost every path of `X` has one-sided limits along `T` at every time. Then
the process of right limits can be corrected on a null set into a strongly adapted process all of
whose paths are càdlàg. No assumption is made on the paths of `X` outside `T`.

Whether the regularized process is a modification of `X` depends on `X`. A sufficient condition at a
time `t` is that `X s` tends to `X t` in measure as `s` decreases to `t` along `T`, and that almost
every path of `X` has a right limit at `t` along `T`. For this criterion the values may lie in any
extended metric space.

Suppose now that the measure is finite and that, along every countable set of times, almost every
path of `X` has a right limit at `t`. Let `T` be a countable set which accumulates at `t` from the
right, unless `t` is isolated on the right; a countable dense set has this property at every `t`.
Then the right limit along `T` is also the limit in measure of `X s` as `s` decreases to `t` among
all times. It therefore does not depend on `T`, up to a null set, and the condition of
right-continuity in measure becomes necessary and sufficient. If moreover the set of times is second
countable, the usual conditions hold, and along every countable set of times almost every path has
one-sided limits at all times simultaneously, then there is a càdlàg process `Y` such that, for
every `t`, `X s` tends to `Y t` in measure as `s` decreases to `t`, and such that, for each `t`
outside a countable set, `Y t = X t` almost surely
(`MeasureTheory.StronglyAdapted.exists_isCadlag_tendstoInMeasure`). If `X` is right-continuous in
measure at every time, then it has a càdlàg modification, and the measure need not be finite
(`MeasureTheory.StronglyAdapted.exists_isCadlag_ae_eq`). For a finite measure, right-continuity in
measure is also necessary (`MeasureTheory.StronglyAdapted.exists_isCadlag_ae_eq_iff`).

## Main results

* `MeasureTheory.StronglyAdapted.rightLimWithin`: adaptedness of the process of right limits of a
  strongly adapted process.
* `MeasureTheory.StronglyAdapted.exists_isCadlag_ae_eq_rightLimWithin`: the càdlàg version of the
  process of right limits, under the conditions above.
* `MeasureTheory.TendstoInMeasure.rightLimWithin_ae_eq`: the right limit at `t` is almost surely
  `X t` if `X` is right-continuous in measure at `t` along `T` and almost every path has a right
  limit at `t` along `T`. The neighbourhoods of `t` from the right along `T` must be countably
  generated, as they are for `T` countable.
* `MeasureTheory.tendstoInMeasure_nhdsGT_of_modification`: for a finite measure, a process with a
  modification whose paths are right-continuous at `t` is right-continuous in measure at `t`.
* `MeasureTheory.tendstoInMeasure_rightLimWithin`: for a finite measure, the right limit at `t`
  along a countable set accumulating there is the limit of `X` in measure from the right at `t`, if
  along every countable set almost every path has a right limit at `t`.
* `MeasureTheory.rightLimWithin_ae_eq_iff`: in this case, again for a finite measure, the right
  limit at `t` is almost surely `X t` if and only if `X` is right-continuous in measure at `t`.
* `MeasureTheory.countable_not_rightLimWithin_ae_eq`: again for a finite measure, the right limits
  along any countable set of times agree almost surely with the process at each time outside a
  countable set, if along every countable set almost every path has a right limit at each time.
* `MeasureTheory.ae_forall_eq_rightLimWithin`: a process with right-continuous paths which is almost
  surely equal to `X` at each time of `T` is indistinguishable from the process of right limits, for
  `T` countable, dense and containing the times isolated on the right.
* `MeasureTheory.StronglyAdapted.exists_isCadlag_tendstoInMeasure`: for a finite measure, the càdlàg
  regularization of a process with one-sided limits along countable sets of times.
* `MeasureTheory.StronglyAdapted.exists_isCadlag_ae_eq`: for any measure, the càdlàg modification of
  such a process which is right-continuous in measure.
* `MeasureTheory.StronglyAdapted.exists_isCadlag_ae_eq_iff`: for a finite measure, such a process
  has a càdlàg modification if and only if it is right-continuous in measure.
-/

public section

open Filter Set TauCeti TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ι mΩ} {X : ι → Ω → E} {T : Set ι}

section Adapted

variable [TopologicalSpace E] [IsCompletelyMetrizableSpace E]

/-- The right limit at `t` along a countable set of times, of a strongly adapted process with values
in a completely metrizable space, is known at every time `u > t`. -/
private theorem StronglyAdapted.stronglyMeasurable_rightLimWithin_of_lt (hX : StronglyAdapted ℱ X)
    (hT : T.Countable) {t u : ι} (htu : t < u) :
    StronglyMeasurable[ℱ u] fun ω ↦ Function.rightLimWithin (X · ω) T t := by
  classical
  -- Only the times of `T` between `t` and `u` matter.
  let S : Set ι := T ∩ Ioo t u
  have : Countable S := (hT.mono inter_subset_left).to_subtype
  have := hT.isCountablyGenerated_nhdsWithin_inter_Ioi t
  let l : Filter S := comap (↑) (𝓝[T ∩ Ioi t] t)
  have hS : 𝓝[T ∩ Ioi t] t = map (↑) l := by
    rw [map_comap, Subtype.range_coe, eq_comm, inf_eq_left, le_principal_iff]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htu)]
      with r hr hru using ⟨hr.1, hr.2, hru⟩
  have hXS (r : S) : StronglyMeasurable[ℱ u] (X r) := (hX r).mono (ℱ.mono r.property.2.2.le)
  rcases eq_or_neBot l with hl | hl
  · simp_rw [rightLimWithin_eq_of_eq_bot _ (hS.trans (by rw [hl, map_bot]))]
    exact (hX t).mono (ℱ.mono htu.le)
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact .of_subsingleton_dom
  have : Nonempty E := ⟨X t ω₀⟩
  have : (𝓝[T ∩ Ioi t] t).NeBot := hS ▸ hl.map _
  have heq : (fun ω ↦ Function.rightLimWithin (X · ω) T t) = fun ω ↦
      if ∃ c, Tendsto (fun r : S ↦ X r ω) l (𝓝 c) then limUnder l (fun r : S ↦ X r ω)
      else X t ω := by
    ext ω
    split_ifs with h
    · obtain ⟨c, hc⟩ := h
      rw [hc.limUnder_eq]
      exact Tendsto.rightLimWithin_eq (by rwa [hS, tendsto_map'_iff])
    · refine rightLimWithin_eq_of_not_tendsto _ ?_
      simpa only [hS, tendsto_map'_iff, Function.comp_def] using h
  rw [heq]
  let : MeasurableSpace Ω := ℱ u
  exact (StronglyMeasurable.limUnder hXS).ite
    (StronglyMeasurable.measurableSet_exists_tendsto hXS) ((hX t).mono (ℱ.mono htu.le))

/-- Let `X` be a strongly adapted process with values in a completely metrizable space. The process
of the right limits of `X` along a countable set of times is strongly adapted to the
right-continuous hull of the filtration. -/
theorem StronglyAdapted.rightLimWithin (hX : StronglyAdapted ℱ X) (hT : T.Countable) :
    StronglyAdapted ℱ.rightCont fun t ω ↦ Function.rightLimWithin (X · ω) T t := by
  intro t
  rcases eq_or_neBot (𝓝[>] t) with ht | ht
  · simp_rw [rightLimWithin_eq_of_nhdsGT_eq_bot _ T ht]
    exact (hX t).mono (ℱ.le_rightCont t)
  have : Nonempty {u // u > t} := (ht.nonempty_of_mem self_mem_nhdsWithin).to_subtype
  rw [ℱ.rightCont_eq_of_neBot_nhdsGT, iInf_subtype']
  exact stronglyMeasurable_iInf_iff.2 fun u ↦
    hX.stronglyMeasurable_rightLimWithin_of_lt hT u.property

/-- **Càdlàg regularization of a process.** Assume the usual conditions. Let `T` be a countable
dense set of times which contains the times isolated on the right. Let `X` be a strongly adapted
process with values in a completely metrizable space, almost all of whose paths have one-sided
limits along `T` at every time. Then there is a strongly adapted process all of whose paths are
càdlàg, and which is indistinguishable from the process of the right limits of `X` along `T`. -/
theorem StronglyAdapted.exists_isCadlag_ae_eq_rightLimWithin [ℱ.IsRightContinuous] [ℱ.IsComplete μ]
    (hX : StronglyAdapted ℱ X) (hT : T.Countable) (hTd : Dense T)
    (hT' : ∀ t, 𝓝[>] t = ⊥ → t ∈ T)
    (hright : ∀ᵐ ω ∂μ, ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 y))
    (hleft : ∀ᵐ ω ∂μ, ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Iio t] t) (𝓝 y)) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      ∀ᵐ ω ∂μ, ∀ t, Y t ω = Function.rightLimWithin (X · ω) T t := by
  classical
  rcases isEmpty_or_nonempty (ι × Ω) with h | ⟨⟨t₀, ω₀⟩⟩
  · rcases isEmpty_prod.1 h with h | h
    · exact ⟨X, hX, fun ω ↦ ⟨isEmptyElim, isEmptyElim⟩, .of_forall fun _ ↦ isEmptyElim⟩
    · exact ⟨X, hX, isEmptyElim, .of_forall isEmptyElim⟩
  let G : Set Ω := {ω | (∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 y)) ∧
    ∀ t, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Iio t] t) (𝓝 y)}
  have hG : ∀ᵐ ω ∂μ, ω ∈ G := hright.and hleft
  refine ⟨fun t ω ↦ if ω ∈ G then Function.rightLimWithin (X · ω) T t else X t₀ ω₀, fun t ↦ ?_,
    fun ω ↦ ?_, hG.mono fun ω hω t ↦ ite_eq_left hω⟩
  · have hGt : MeasurableSet[ℱ t] G := by
      simpa using (Filtration.IsComplete.measurableSet_of_null (mem_ae_iff.1 hG) t).compl
    have h := hX.rightLimWithin hT t
    rw [Filtration.IsRightContinuous.eq] at h
    let : MeasurableSpace Ω := ℱ t
    exact h.ite hGt stronglyMeasurable_const
  · by_cases hω : ω ∈ G
    · simpa only [ite_eq_left hω] using hTd.isCadlag_rightLimWithin hT' hω.1 hω.2
    · simp only [ite_eq_right hω, IsCadlag.const]

end Adapted

/-- Let `X` be a process with values in an extended metric space. Suppose that the neighbourhoods of
`t` from the right along `T` are countably generated; this holds if `T` is countable. If `X s` tends
to `X t` in measure as `s` decreases to `t` along `T`, and almost every path of `X` has a right
limit at `t` along `T`, then this limit is almost surely `X t`. -/
theorem TendstoInMeasure.rightLimWithin_ae_eq [EMetricSpace E] {t : ι}
    [(𝓝[T ∩ Ioi t] t).IsCountablyGenerated] (h : TendstoInMeasure μ X (𝓝[T ∩ Ioi t] t) (X t))
    (hlim : ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Ioi t] t) (𝓝 y)) :
    (fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[μ] X t := by
  rcases eq_or_neBot (𝓝[T ∩ Ioi t] t) with ht | ht
  · exact .of_forall fun ω ↦ rightLimWithin_eq_of_eq_bot _ ht
  filter_upwards [h.ae_tendsto_of_ae_exists_tendsto hlim] with ω hω
  exact tendsto_nhds_unique (tendsto_rightLimWithin_of_tendsto ⟨_, hω⟩) hω

omit [OrderTopology ι] in
/-- **A process with a right-continuous modification is right-continuous in measure.** Suppose that
`μ` is finite and that the neighbourhoods of `t` from the right are countably generated. If `X` has
a modification `Y`, almost every path of which is right-continuous at `t`, then `X s` tends to `X t`
in measure as `s` decreases to `t`. -/
theorem tendstoInMeasure_nhdsGT_of_modification [PseudoEMetricSpace E] [IsFiniteMeasure μ] {t : ι}
    [(𝓝[>] t).IsCountablyGenerated] {Y : ι → Ω → E} (hX : ∀ s, AEStronglyMeasurable (X s) μ)
    (hY : ∀ᵐ ω ∂μ, ContinuousWithinAt (Y · ω) (Ioi t) t) (hYX : ∀ s, Y s =ᵐ[μ] X s) :
    TendstoInMeasure μ X (𝓝[>] t) (X t) := by
  refine fun ε hε ↦ tendsto_of_seq_tendsto fun v hv ↦ ?_
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ hX (v n)) ?_ ε hε
  filter_upwards [hY, hYX t, ae_all_iff.2 fun n ↦ hYX (v n)] with ω hω ht hvω
  rw [← ht]
  exact (hω.tendsto.comp hv).congr hvω

section AllCountableSets

variable [IsFiniteMeasure μ] {t : ι}

/-- **Right limits along a countable set are limits in measure.** Suppose that `μ` is finite and
that, along every countable set of times, almost every path of `X` has a right limit at `t`. Then
`X s` tends in measure, as `s` decreases to `t` among all times, to the right limit of `X` at `t`
along any countable set `T` which accumulates at `t` from the right, unless `t` is isolated on the
right. A countable dense set has this property at every `t`. -/
theorem tendstoInMeasure_rightLimWithin [PseudoEMetricSpace E]
    (hX : ∀ s, AEStronglyMeasurable (X s) μ)
    (h : ∀ S : Set ι, S.Countable → ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) (𝓝[S ∩ Ioi t] t) (𝓝 y))
    (hT : T.Countable) (hTt : (𝓝[>] t).NeBot → (𝓝[T ∩ Ioi t] t).NeBot) :
    TendstoInMeasure μ X (𝓝[>] t) fun ω ↦ Function.rightLimWithin (X · ω) T t := by
  rcases eq_or_neBot (𝓝[>] t) with ht | ht
  · exact fun ε _ ↦ by simp [ht]
  have := hT.isCountablyGenerated_nhdsGT hTt
  obtain ⟨g, hg⟩ := exists_tendstoInMeasure_of_forall_countable (l := 𝓝[>] t) hX fun S hS ↦ by
    simpa only [nhdsWithin_inter', inter_comm S, nhdsWithin, inf_assoc, inf_principal] using h S hS
  have := hT.isCountablyGenerated_nhdsWithin_inter_Ioi t
  have := hTt ht
  -- the limit in measure `g` and the right limit are almost surely at distance zero
  have hdist : ∀ᵐ ω ∂μ, edist (g ω) (Function.rightLimWithin (X · ω) T t) = 0 := by
    filter_upwards [(hg.mono (nhdsWithin_mono t inter_subset_right)).ae_tendsto_of_ae_exists_tendsto
      (h T hT)] with ω hω
    exact (tendsto_nhds_unique_inseparable hω
      (tendsto_rightLimWithin_of_tendsto ⟨_, hω⟩)).edist_eq_zero
  refine fun ε hε ↦ (hg ε hε).congr fun s ↦ measure_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hdist] with ω hω
  simp only [edist_congr_left hω]

/-- **When the right limit is the value.** Suppose that `μ` is finite and that, along every
countable set of times, almost every path of `X` has a right limit at `t`. Let `T` be a countable
set which accumulates at `t` from the right, unless `t` is isolated on the right; a countable dense
set has this property at every `t`. Then the right limit at `t` along `T` is almost surely `X t` if
and only if `X s` tends to `X t` in measure as `s` decreases to `t`. Both hold if `t` is isolated on
the right. -/
theorem rightLimWithin_ae_eq_iff [EMetricSpace E] (hX : ∀ s, AEStronglyMeasurable (X s) μ)
    (h : ∀ S : Set ι, S.Countable → ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) (𝓝[S ∩ Ioi t] t) (𝓝 y))
    (hT : T.Countable) (hTt : (𝓝[>] t).NeBot → (𝓝[T ∩ Ioi t] t).NeBot) :
    (fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[μ] X t ↔
      TendstoInMeasure μ X (𝓝[>] t) (X t) := by
  refine ⟨fun heq ↦ (tendstoInMeasure_rightLimWithin hX h hT hTt).congr_right heq, fun hlim ↦ ?_⟩
  have := hT.isCountablyGenerated_nhdsWithin_inter_Ioi t
  exact (hlim.mono (nhdsWithin_mono t inter_subset_right)).rightLimWithin_ae_eq (h T hT)

/-- **The right limits agree with the process outside a countable set of times.** Suppose that `μ`
is finite and that, along every countable set of times, almost every path of `X` has a right limit
at every given time. Then, for each time outside a countable set, the right limit of `X` along a
countable set `T` of times is almost surely the value of `X` at that time. The set `T` need not be
dense, and the null set may depend on the time. -/
theorem countable_not_rightLimWithin_ae_eq [EMetricSpace E] [SecondCountableTopology ι]
    (hX : ∀ s, AEStronglyMeasurable (X s) μ)
    (h : ∀ t, ∀ S : Set ι, S.Countable →
      ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) (𝓝[S ∩ Ioi t] t) (𝓝 y))
    (hT : T.Countable) :
    {t | ¬(fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[μ] X t}.Countable :=
  (countable_not_tendstoInMeasure_nhds_of_forall_countable hX h).mono fun t ↦ mt fun hcont ↦
    have := hT.isCountablyGenerated_nhdsWithin_inter_Ioi t
    (hcont.mono nhdsWithin_le_nhds).rightLimWithin_ae_eq (h t T hT)

end AllCountableSets

/-- **Uniqueness of the regularization.** Let `T` be a countable dense set of times which contains
the times isolated on the right. A process with right-continuous paths which is almost surely equal
to `X` at each time of `T` is indistinguishable from the process of the right limits of `X` along
`T`. -/
theorem ae_forall_eq_rightLimWithin [TopologicalSpace E] [T2Space E] {Y : ι → Ω → E}
    (hT : T.Countable) (hTd : Dense T) (hT' : ∀ t, 𝓝[>] t = ⊥ → t ∈ T)
    (hY : ∀ᵐ ω ∂μ, IsRightContinuous (Y · ω)) (hYX : ∀ t ∈ T, Y t =ᵐ[μ] X t) :
    ∀ᵐ ω ∂μ, ∀ t, Y t ω = Function.rightLimWithin (X · ω) T t := by
  filter_upwards [hY, (ae_ball_iff hT).2 hYX] with ω hω hωX t
  rcases eq_or_neBot (𝓝[>] t) with ht | ht
  · rw [rightLimWithin_eq_of_nhdsGT_eq_bot _ T ht, hωX t (hT' t ht)]
  have : (𝓝[T ∩ Ioi t] t).NeBot := hTd.nhdsWithin_inter_Ioi_neBot
  refine (Tendsto.rightLimWithin_eq ?_).symm
  exact ((hω t).mono inter_subset_right).tendsto.congr' <|
    eventually_nhdsWithin_of_forall fun s hs ↦ hωX s hs.1

section Regularization

variable [EMetricSpace E] [IsCompletelyMetrizableSpace E] [SecondCountableTopology ι]
  [ℱ.IsRightContinuous] [ℱ.IsComplete μ]

/-- **Càdlàg regularization by limits in measure.** Assume the usual conditions and that `μ` is
finite. Let `X` be a strongly adapted process such that, along every countable set of times, almost
every path of `X` has one-sided limits at every time. Then there is a strongly adapted process `Y`,
all of whose paths are càdlàg, such that `X s → Y t` in measure as `s` decreases to `t`, for every
`t`. Moreover `Y t = X t` almost surely if and only if `X` is right-continuous in measure at `t`,
which holds for all `t` outside a countable set and for all `t` isolated on the right. -/
theorem StronglyAdapted.exists_isCadlag_tendstoInMeasure [IsFiniteMeasure μ]
    (hX : StronglyAdapted ℱ X)
    (h : ∀ S : Set ι, S.Countable → ∀ᵐ ω ∂μ, ∀ t,
      (∃ y, Tendsto (X · ω) (𝓝[S ∩ Ioi t] t) (𝓝 y)) ∧
        ∃ y, Tendsto (X · ω) (𝓝[S ∩ Iio t] t) (𝓝 y)) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      (∀ t, TendstoInMeasure μ X (𝓝[>] t) (Y t)) ∧
      (∀ t, Y t =ᵐ[μ] X t ↔ TendstoInMeasure μ X (𝓝[>] t) (X t)) ∧
      {t | ¬Y t =ᵐ[μ] X t}.Countable := by
  have hXm (t : ι) : AEStronglyMeasurable (X t) μ := ((hX t).mono (ℱ.le t)).aestronglyMeasurable
  have hr (t : ι) (S : Set ι) (hS : S.Countable) :
      ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) (𝓝[S ∩ Ioi t] t) (𝓝 y) := (h S hS).mono fun _ h ↦ (h t).1
  -- take the right limits along a countable dense set containing the times isolated on the right
  obtain ⟨T, hT, hTd, hiso⟩ := exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  obtain ⟨Y, hY, hcad, hYX⟩ := hX.exists_isCadlag_ae_eq_rightLimWithin hT hTd hiso
    ((h T hT).mono fun _ h t ↦ (h t).1) ((h T hT).mono fun _ h t ↦ (h t).2)
  have hYt (t : ι) : Y t =ᵐ[μ] fun ω ↦ Function.rightLimWithin (X · ω) T t :=
    hYX.mono fun ω hω ↦ hω t
  have hiff (t : ι) : Y t =ᵐ[μ] X t ↔ TendstoInMeasure μ X (𝓝[>] t) (X t) :=
    (hYt t).congr_left.trans
      (rightLimWithin_ae_eq_iff hXm (hr t) hT fun _ ↦ hTd.nhdsWithin_inter_Ioi_neBot)
  refine ⟨Y, hY, hcad, fun t ↦ ?_, hiff, ?_⟩
  · exact (tendstoInMeasure_rightLimWithin hXm (hr t) hT
      fun _ ↦ hTd.nhdsWithin_inter_Ioi_neBot).congr_right (hYt t).symm
  · refine (countable_not_tendstoInMeasure_nhds_of_forall_countable hXm hr).mono fun t ht ↦ ?_
    exact fun hcont ↦ ht ((hiff t).2 (hcont.mono nhdsWithin_le_nhds))

/-- **Càdlàg modification of a process which is right-continuous in measure.** Assume the usual
conditions. Let `X` be a strongly adapted process such that, along every countable set of times,
almost every path of `X` has one-sided limits at every time. If `X` is right-continuous in measure
at every time, then it has a strongly adapted modification all of whose paths are càdlàg. The
measure need not be finite. -/
theorem StronglyAdapted.exists_isCadlag_ae_eq (hX : StronglyAdapted ℱ X)
    (h : ∀ S : Set ι, S.Countable → ∀ᵐ ω ∂μ, ∀ t,
      (∃ y, Tendsto (X · ω) (𝓝[S ∩ Ioi t] t) (𝓝 y)) ∧
        ∃ y, Tendsto (X · ω) (𝓝[S ∩ Iio t] t) (𝓝 y))
    (hright : ∀ t, TendstoInMeasure μ X (𝓝[>] t) (X t)) :
    ∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧ ∀ t, Y t =ᵐ[μ] X t := by
  obtain ⟨T, hT, hTd, hiso⟩ := exists_countable_dense_forall_nhdsGT_eq_bot_mem ι
  have hr := (h T hT).mono fun _ h t ↦ (h t).1
  obtain ⟨Y, hY, hcad, hYX⟩ := hX.exists_isCadlag_ae_eq_rightLimWithin hT hTd hiso hr
    ((h T hT).mono fun _ h t ↦ (h t).2)
  refine ⟨Y, hY, hcad, fun t ↦ .trans (hYX.mono fun _ h ↦ h t) ?_⟩
  have := hT.isCountablyGenerated_nhdsWithin_inter_Ioi t
  exact ((hright t).mono (nhdsWithin_mono t inter_subset_right)).rightLimWithin_ae_eq
    (hr.mono fun _ h ↦ h t)

/-- **Existence of a càdlàg modification.** Assume the usual conditions and that `μ` is finite. Let
`X` be a strongly adapted process such that, along every countable set of times, almost every path
of `X` has one-sided limits at every time. Then `X` has a strongly adapted modification all of whose
paths are càdlàg if and only if it is right-continuous in measure at every time. -/
theorem StronglyAdapted.exists_isCadlag_ae_eq_iff [IsFiniteMeasure μ] (hX : StronglyAdapted ℱ X)
    (h : ∀ S : Set ι, S.Countable → ∀ᵐ ω ∂μ, ∀ t,
      (∃ y, Tendsto (X · ω) (𝓝[S ∩ Ioi t] t) (𝓝 y)) ∧
        ∃ y, Tendsto (X · ω) (𝓝[S ∩ Iio t] t) (𝓝 y)) :
    (∃ Y : ι → Ω → E, StronglyAdapted ℱ Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧ ∀ t, Y t =ᵐ[μ] X t) ↔
      ∀ t, TendstoInMeasure μ X (𝓝[>] t) (X t) :=
  ⟨fun ⟨_, _, hcad, hYX⟩ t ↦ tendstoInMeasure_nhdsGT_of_modification
    (fun s ↦ ((hX s).mono (ℱ.le s)).aestronglyMeasurable)
    (.of_forall fun ω ↦ (hcad ω).isRightContinuous t) hYX, hX.exists_isCadlag_ae_eq h⟩

end Regularization

end MeasureTheory
