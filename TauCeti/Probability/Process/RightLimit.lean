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

Suppose, for a finite measure, that along every countable set of times almost every path of `X` has
a right limit at `t`; the exceptional event may depend on the set. If `T` accumulates at `t` from
the right, in particular if `T` is dense and `t` is not isolated on the right, `X s` then tends in
measure to the right limit of `X` at `t` along `T` as `s` decreases to `t` through all times. So the
criterion is also necessary: the right limit is almost surely `X t` if and only if `X` is
right-continuous in measure at `t`.

## Main results

* `MeasureTheory.StronglyAdapted.rightLimWithin`: adaptedness of the process of right limits of a
  strongly adapted process.
* `MeasureTheory.StronglyAdapted.exists_isCadlag_ae_eq_rightLimWithin`: the càdlàg version of the
  process of right limits, under the conditions above.
* `MeasureTheory.TendstoInMeasure.rightLimWithin_ae_eq`: the right limit at `t` is almost surely
  `X t` if `X` is right-continuous in measure at `t` along `T` and almost every path has a right
  limit at `t` along `T`. The neighbourhoods of `t` from the right along `T` must be countably
  generated, as they are for `T` countable.
* `MeasureTheory.tendstoInMeasure_nhdsGT_rightLimWithin`,
  `MeasureTheory.rightLimWithin_ae_eq_iff_tendstoInMeasure`: convergence in measure to the right
  limit at `t`, and the criterion for it to be `X t`, for a process with right limits along every
  countable set of times.
* `MeasureTheory.ae_forall_eq_rightLimWithin`: a process with right-continuous paths which is almost
  surely equal to `X` at each time of `T` is indistinguishable from the process of right limits.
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

section AllCountableSets

/-! ### Processes with right limits along every countable set of times

A process can have right limits along every countable set of times, with an exceptional event which
depends on the set, and have no right limits along the set of all times. In measure this makes no
difference. -/

variable [IsFiniteMeasure μ] {t : ι}

/-- Suppose that along every countable set of times almost every path of `X` has a limit from the
right at `t`. Then `X s` tends in measure, as `s` decreases to `t` through all times, to the right
limit of `X` at `t` along any countable set `T` which accumulates at `t` from the right, unless `t`
is isolated on the right. A countable dense set has this property at every `t`. -/
theorem tendstoInMeasure_nhdsGT_rightLimWithin [PseudoEMetricSpace E]
    (hX : ∀ s, AEStronglyMeasurable (X s) μ)
    (h : ∀ S : Set ι, S.Countable → ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) (𝓝[S ∩ Ioi t] t) (𝓝 y))
    (hT : T.Countable) (hTt : (𝓝[>] t).NeBot → (𝓝[T ∩ Ioi t] t).NeBot) :
    TendstoInMeasure μ X (𝓝[>] t) fun ω ↦ Function.rightLimWithin (X · ω) T t := by
  rcases eq_or_neBot (𝓝[>] t) with ht | ht
  · exact fun ε _ ↦ by simp [ht]
  have := hT.isCountablyGenerated_nhdsGT hTt
  obtain ⟨g, hg⟩ : ∃ g, TendstoInMeasure μ X (𝓝[>] t) g := by
    refine exists_tendstoInMeasure_of_forall_countable hX fun S hS ↦ ?_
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

/-- Suppose that along every countable set of times almost every path of `X` has a limit from the
right at `t`. Let `T` be a countable set which accumulates at `t` from the right, unless `t` is
isolated on the right; a countable dense set has this property at every `t`. The right limit of `X`
at `t` along `T` is almost surely `X t` if and only if `X` is right-continuous in measure at `t`. -/
theorem rightLimWithin_ae_eq_iff_tendstoInMeasure [EMetricSpace E]
    (hX : ∀ s, AEStronglyMeasurable (X s) μ)
    (h : ∀ S : Set ι, S.Countable → ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) (𝓝[S ∩ Ioi t] t) (𝓝 y))
    (hT : T.Countable) (hTt : (𝓝[>] t).NeBot → (𝓝[T ∩ Ioi t] t).NeBot) :
    (fun ω ↦ Function.rightLimWithin (X · ω) T t) =ᵐ[μ] X t ↔
      TendstoInMeasure μ X (𝓝[>] t) (X t) := by
  have := hT.isCountablyGenerated_nhdsWithin_inter_Ioi t
  exact ⟨(tendstoInMeasure_nhdsGT_rightLimWithin hX h hT hTt).congr_right, fun hcont ↦
    (hcont.mono (nhdsWithin_mono t inter_subset_right)).rightLimWithin_ae_eq (h T hT)⟩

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

end MeasureTheory
