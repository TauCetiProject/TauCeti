/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.NthDebut
public import TauCeti.Probability.Process.SingleJump.Sum
import TauCeti.Order.WellFounded.Set
import TauCeti.Probability.Process.StoppedValue

/-!
# Summing a process over a thin set

Let `J ⊆ ι × Ω` be a set of which every section `{s | (s, ω) ∈ J}` has finitely many points up to
any time, and let `Y` be a process. The process `t ↦ ∑_{s ≤ t, (s, ω) ∈ J} Y_s(ω)` jumps by
`Y_s(ω)` at each point `(s, ω)` of `J` and does not jump elsewhere. For `Y` the process of the jumps
of a càdlàg process `X` and `J` the set where these jumps are larger than a constant, it is the sum
of the large jumps of `X`.

This process is the sum of single jumps `sumSingleJump (nthDebut J) ξ` at the successive debuts of
`J`, where the size `ξ n = stoppedValue Y (nthDebut J n)` of the jump at the `n`-th debut is the
value of `Y` there. This file computes

* its value at `t`, the sum of `Y` over the points of `J` up to time `t`
  (`MeasureTheory.sumSingleJump_nthDebut_stoppedValue`);
* its left value at `t`, the sum of `Y` over the points of `J` strictly before `t`
  (`MeasureTheory.tsum_indicator_nthDebut_lt_stoppedValue`);
* its jump at `t`, which is `Y_t(ω)` if `(t, ω) ∈ J` and `0` otherwise
  (`MeasureTheory.tsum_indicator_nthDebut_eq_stoppedValue`).

The successive debuts of `J` are locally finite
(`TauCeti.finite_setOf_nthDebut_le_of_forall_finite_inter_Iic`), so the paths are càdlàg with
locally bounded variation, by the general results on sums of single jumps.

The main result is `MeasureTheory.IsStronglyProgressive.stronglyAdapted_sumSingleJump_nthDebut`:
under the usual conditions, if `J` and `Y` are progressive then this process is adapted. No
countability of the set of times at which it can jump is assumed. The proof rests on the debut
theorem, by which the successive debuts of `J` are stopping times.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, 1992, 7.16.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 23.5.

## Provenance

The argument follows brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/Decomposition.lean` by Rémy Degenne, declaration
`exists_jump_eq_ite_mem`, which treats the case where `Y` is the jump process of a càdlàg process.
-/

public section

open Set

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] {J : Set (ι × Ω)} {ω : Ω}

namespace TauCeti

/-- If the section of `J` over `ω` has finitely many points up to any time, then only finitely many
successive debuts of `J` occur up to any time. -/
theorem finite_setOf_nthDebut_le_of_forall_finite_inter_Iic
    (hJ : ∀ b, ({s | (s, ω) ∈ J} ∩ Iic b).Finite) (t : ι) : {n | nthDebut J n ω ≤ t}.Finite :=
  finite_setOf_nthDebut_le (IsPWO.of_finite_inter_Iic fun b _ ↦ hJ b).isWF (hJ t)

end TauCeti

namespace MeasureTheory

open TauCeti

variable [AddCommMonoid E] [TopologicalSpace E]

/-- For a set of times `A` containing finitely many points of the section of `J` over `ω`, the sum
over the successive debuts of `J` which are in `A` is the sum over the points of the section which
are in `A`. -/
private theorem tsum_indicator_nthDebut_mem_stoppedValue
    (hJ : ∀ b, ({s | (s, ω) ∈ J} ∩ Iic b).Finite) (Y : ι → Ω → E) {A : Set ι}
    (hA : ({s | (s, ω) ∈ J} ∩ A).Finite) :
    ∑' n, {ω | nthDebut J n ω ∈ (↑) '' A}.indicator (stoppedValue Y (nthDebut J n)) ω =
      ∑ s ∈ hA.toFinset, Y s ω := by
  have hwf : {s | (s, ω) ∈ J}.IsWF := (IsPWO.of_finite_inter_Iic fun b _ ↦ hJ b).isWF
  have hinj : InjOn (fun n ↦ nthDebut J n ω) {n | nthDebut J n ω ∈ (↑) '' A} :=
    (injOn_nthDebut hwf).mono fun n ⟨s, _, hs⟩ ↦ hs.symm.trans_ne WithTop.coe_ne_top
  have hT : {n | nthDebut J n ω ∈ (↑) '' A}.Finite := by
    refine .of_injOn (fun n ⟨s, hsA, hs⟩ ↦ ?_) hinj (hA.image ((↑) : ι → WithTop ι))
    exact ⟨s, ⟨mem_of_nthDebut_eq hwf hs.symm, hsA⟩, hs⟩
  have hzero (n : ℕ) (hn : n ∉ hT.toFinset) :
      {ω | nthDebut J n ω ∈ (↑) '' A}.indicator (stoppedValue Y (nthDebut J n)) ω = 0 :=
    indicator_of_notMem (s := {ω | nthDebut J n ω ∈ (↑) '' A})
      (fun h ↦ hn (hT.mem_toFinset.2 h)) _
  rw [tsum_eq_sum hzero]
  symm
  -- Each point of the section in `A` is a successive debut, for exactly one index.
  choose! n hn using fun s (hs : (s, ω) ∈ J) ↦ (exists_nthDebut_eq_iff fun b _ ↦ hJ b).2 hs
  refine Finset.sum_bij (fun s _ ↦ n s) (fun s hs ↦ ?_) (fun s hs s' hs' h ↦ ?_) (fun k hk ↦ ?_)
    fun s hs ↦ ?_
  · obtain ⟨hsJ, hsA⟩ := hA.mem_toFinset.1 hs
    exact hT.mem_toFinset.2 ⟨s, hsA, (hn s hsJ).symm⟩
  · rw [← WithTop.coe_inj, ← hn s (hA.mem_toFinset.1 hs).1, ← hn s' (hA.mem_toFinset.1 hs').1, h]
  · obtain ⟨s, hsA, hs⟩ := hT.mem_toFinset.1 hk
    have hsJ := mem_of_nthDebut_eq hwf hs.symm
    refine ⟨s, hA.mem_toFinset.2 ⟨hsJ, hsA⟩, hinj ?_ (hT.mem_toFinset.1 hk) ?_⟩
    · exact ⟨s, hsA, (hn s hsJ).symm⟩
    · exact (hn s hsJ).trans hs
  · obtain ⟨hsJ, hsA⟩ := hA.mem_toFinset.1 hs
    rw [indicator_of_mem (by exact ⟨s, hsA, (hn s hsJ).symm⟩), stoppedValue_of_eq (hn s hsJ)]

/-- The sum of single jumps at the successive debuts of `J`, the jump at each of them being the
value of a process `Y` there, is at time `t` the sum of `Y` over the points of `J` up to time
`t`. -/
theorem sumSingleJump_nthDebut_stoppedValue (hJ : ∀ b, ({s | (s, ω) ∈ J} ∩ Iic b).Finite)
    (Y : ι → Ω → E) (t : ι) :
    sumSingleJump (nthDebut J) (fun n ↦ stoppedValue Y (nthDebut J n)) t ω =
      ∑ s ∈ (hJ t).toFinset, Y s ω := by
  rw [← tsum_indicator_nthDebut_mem_stoppedValue hJ Y (hJ t), sumSingleJump_apply]
  refine tsum_congr fun n ↦ ?_
  simp only [singleJump_eq_indicator, WithTop.image_coe_Iic, mem_Iic]

/-- The sum of the jumps of `sumSingleJump (nthDebut J) fun n ↦ stoppedValue Y (nthDebut J n)`
strictly before `t`, which is the left value of this process at `t`, is the sum of `Y` over the
points of `J` strictly before `t`. -/
theorem tsum_indicator_nthDebut_lt_stoppedValue (hJ : ∀ b, ({s | (s, ω) ∈ J} ∩ Iic b).Finite)
    (Y : ι → Ω → E) (t : ι) :
    ∑' n, {ω | nthDebut J n ω < t}.indicator (stoppedValue Y (nthDebut J n)) ω =
      ∑ s ∈ ((hJ t).subset (inter_subset_inter_right _ Iio_subset_Iic_self)).toFinset, Y s ω := by
  rw [← tsum_indicator_nthDebut_mem_stoppedValue hJ Y]
  simp only [WithTop.image_coe_Iio, mem_Iio]

/-- The sum of the jumps of `sumSingleJump (nthDebut J) fun n ↦ stoppedValue Y (nthDebut J n)` at
time `t` is the value of `Y` if `(t, ω)` is in `J`, and `0` otherwise. -/
theorem tsum_indicator_nthDebut_eq_stoppedValue (hJ : ∀ b, ({s | (s, ω) ∈ J} ∩ Iic b).Finite)
    (Y : ι → Ω → E) (t : ι) [Decidable ((t, ω) ∈ J)] :
    ∑' n, {ω | nthDebut J n ω = t}.indicator (stoppedValue Y (nthDebut J n)) ω =
      if (t, ω) ∈ J then Y t ω else 0 := by
  have hfin : ({s | (s, ω) ∈ J} ∩ {t}).Finite := (finite_singleton t).inter_of_right _
  have h := tsum_indicator_nthDebut_mem_stoppedValue hJ Y hfin
  simp only [image_singleton, mem_singleton_iff] at h
  rw [h]
  split_ifs with ht
  · rw [Finset.sum_eq_single_of_mem t (by simpa using ht) (by simp +contextual)]
  · refine Finset.sum_eq_zero fun s hs ↦ ?_
    obtain ⟨hsJ, rfl⟩ := hfin.mem_toFinset.1 hs
    exact absurd hsJ ht

/-- **Sums over a progressive thin set are adapted.** Let `J` be a progressive set whose sections
have finitely many points up to any time, and `Y` a strongly progressive process. Under the usual
conditions on the filtration, the process `t ↦ ∑_{s ≤ t, (s, ω) ∈ J} Y_s(ω)`, written here as a sum
of single jumps at the successive debuts of `J`, is adapted.

The filtration is right-continuous with complete trims of the s-finite measure `P`, in particular
under `𝓕.IsComplete P`. -/
theorem IsStronglyProgressive.stronglyAdapted_sumSingleJump_nthDebut [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    [StandardBorelSpace ι] [ContinuousAdd E] [TopologicalSpace.PseudoMetrizableSpace E]
    {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {Y : ι → Ω → E}
    (hY : IsStronglyProgressive 𝓕 Y) (P : Measure Ω) [SFinite P] [𝓕.IsRightContinuous]
    [∀ t, (P.trim (𝓕.le t)).IsComplete] (hJ : MeasurableSet[𝓕.progressive] J)
    (hJ_fin : ∀ ω t, ({s | (s, ω) ∈ J} ∩ Iic t).Finite) :
    StronglyAdapted 𝓕 (sumSingleJump (nthDebut J) fun n ↦ stoppedValue Y (nthDebut J n)) :=
  stronglyAdapted_sumSingleJump
    (fun ω ↦ finite_setOf_nthDebut_le_of_forall_finite_inter_Iic (hJ_fin ω)) fun n ↦
      stronglyAdapted_singleJump (hJ.isStoppingTime_nthDebut P n)
        (hY.stronglyMeasurable_stoppedValue _)

end MeasureTheory
