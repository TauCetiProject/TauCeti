/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Order.Filter.ENNReal

/-!
# Lower bounds for limits of measures of unions

The portmanteau theorem reduces convergence in distribution to the inequalities
`μ G ≤ liminf μᵢ G` for open sets `G`. This file passes such inequalities from the members of a
family of sets to their union. For a countable disjoint family this is Fatou's lemma for sums. Here
the sets may overlap, under a condition on the overlaps that depends on the number of sets.

* For two sets `A` and `B`, it is enough that the measure of the overlap does not exceed its
  limiting value: `limsup μᵢ (A ∩ B) ≤ μ (A ∩ B)`. This holds in particular when `μᵢ (A ∩ B)`
  converges to `μ (A ∩ B)`.
* For a countable family, two distinct members are assumed to have finitely many common points, with
  `limsup μᵢ {ω} ≤ μ {ω}` at each of these points `ω`. Bounds on the measures of the pairwise
  intersections alone would not be enough, already for three sets.

## Main statements

* `MeasureTheory.Measure.le_liminf_measure_union_of_limsup_inter_le`: the inequality passes from `A`
  and `B` to `A ∪ B` when `B` is measurable and `limsup μᵢ (A ∩ B) ≤ μ (A ∩ B)`.
* `MeasureTheory.Measure.limsup_measure_finset_le`: upper bounds `limsup μᵢ {ω} ≤ μ {ω}` at the
  points of a finite set `s` give `limsup μᵢ s ≤ μ s`.
* `MeasureTheory.Measure.le_liminf_measure_sUnion_of_limsup_singleton_le`: the inequality passes
  from the members of a countable family of measurable sets to its union when two distinct members
  have finitely many common points and `limsup μᵢ {ω} ≤ μ {ω}` at each of these points `ω`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {Ω ι : Type*} [MeasurableSpace Ω] {l : Filter ι} {μ : Measure Ω} {μs : ι → Measure Ω}

/-- Let `B` be measurable. If `μ A ≤ liminf μᵢ A` and `μ B ≤ liminf μᵢ B`, and if
`limsup μᵢ (A ∩ B) ≤ μ (A ∩ B)`, then `μ (A ∪ B) ≤ liminf μᵢ (A ∪ B)`. -/
theorem le_liminf_measure_union_of_limsup_inter_le {A B : Set Ω} (hB : MeasurableSet B)
    (hμA : μ A ≤ l.liminf fun i ↦ μs i A) (hμB : μ B ≤ l.liminf fun i ↦ μs i B)
    (hAB : l.limsup (fun i ↦ μs i (A ∩ B)) ≤ μ (A ∩ B)) :
    μ (A ∪ B) ≤ l.liminf fun i ↦ μs i (A ∪ B) := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  -- if the intersection has infinite measure, then so does `A`
  by_cases hfin : μ (A ∩ B) = ∞
  · calc
      μ (A ∪ B) ≤ ∞ := le_top
      _ = μ A := (measure_mono_top inter_subset_left hfin).symm
      _ ≤ l.liminf fun i ↦ μs i (A ∪ B) :=
        hμA.trans (liminf_le_liminf (.of_forall fun i ↦ measure_mono subset_union_left))
  have hsum : μ (A ∪ B) + μ (A ∩ B) ≤ l.liminf fun i ↦ μs i (A ∪ B) + μs i (A ∩ B) := by
    simp only [measure_union_add_inter _ hB]
    exact (add_le_add hμA hμB).trans (ENNReal.le_liminf_add _ _)
  -- the excess of the measure of the intersection over its limiting bound tends to `0`
  have hexcess : Tendsto (fun i ↦ μs i (A ∩ B) - μ (A ∩ B)) l (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le zero_le
      (by rw [ENNReal.limsup_sub_const, tsub_eq_zero_of_le hAB])
  calc
    μ (A ∪ B) = μ (A ∪ B) + μ (A ∩ B) - μ (A ∩ B) := (ENNReal.add_sub_cancel_right hfin).symm
    _ ≤ (l.liminf fun i ↦ μs i (A ∪ B) + μs i (A ∩ B)) - μ (A ∩ B) := tsub_le_tsub_right hsum _
    _ = l.liminf fun i ↦ μs i (A ∪ B) + μs i (A ∩ B) - μ (A ∩ B) :=
      (ENNReal.liminf_sub_const _ _ _).symm
    _ ≤ l.liminf ((fun i ↦ μs i (A ∪ B)) + fun i ↦ μs i (A ∩ B) - μ (A ∩ B)) :=
      liminf_le_liminf (.of_forall fun _ ↦ add_tsub_le_assoc)
    _ = l.liminf fun i ↦ μs i (A ∪ B) := ENNReal.liminf_add_of_right_tendsto_zero hexcess _

/-- If `limsup μᵢ {ω} ≤ μ {ω}` at every point `ω` of a finite set `s`, then
`limsup μᵢ s ≤ μ s`. -/
theorem limsup_measure_finset_le [MeasurableSingletonClass Ω] (s : Finset Ω)
    (h : ∀ ω ∈ s, l.limsup (fun i ↦ μs i {ω}) ≤ μ {ω}) :
    l.limsup (fun i ↦ μs i s) ≤ μ s := by
  simp only [← sum_measure_singleton]
  rw [← Finset.sum_fn]
  exact (Finset.le_sum_of_subadditive l.limsup limsup_const_zero.le ENNReal.limsup_add_le s _).trans
    (Finset.sum_le_sum h)

/-- Let `𝒜` be a countable family of measurable sets with `μ A ≤ liminf μᵢ A` for every `A ∈ 𝒜`. If
two distinct members of `𝒜` have only finitely many common points, and `limsup μᵢ {ω} ≤ μ {ω}` at
each of these points `ω`, then `μ (⋃₀ 𝒜) ≤ liminf μᵢ (⋃₀ 𝒜)`. -/
theorem le_liminf_measure_sUnion_of_limsup_singleton_le [MeasurableSingletonClass Ω]
    {𝒜 : Set (Set Ω)} (hc : 𝒜.Countable) (hm : ∀ A ∈ 𝒜, MeasurableSet A)
    (hle : ∀ A ∈ 𝒜, μ A ≤ l.liminf fun i ↦ μs i A)
    (hinter : 𝒜.Pairwise fun A B ↦ (A ∩ B).Finite ∧
      ∀ ω ∈ A ∩ B, l.limsup (fun i ↦ μs i {ω}) ≤ μ {ω}) :
    μ (⋃₀ 𝒜) ≤ l.liminf fun i ↦ μs i (⋃₀ 𝒜) := by
  -- finite subfamilies, adding one set at a time
  have key (s : Finset (Set Ω)) (hs : ↑s ⊆ 𝒜) :
      μ (⋃₀ ↑s) ≤ l.liminf fun i ↦ μs i (⋃₀ ↑s) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert A s hA ih =>
      rw [Finset.coe_insert, insert_subset_iff] at hs
      have hAs : ∀ B ∈ s, _ := fun B hB ↦ hinter hs.1 (hs.2 hB) fun h ↦ hA (h ▸ hB)
      have hF : (A ∩ ⋃₀ ↑s).Finite := by
        rw [sUnion_eq_biUnion, inter_iUnion₂]
        exact s.finite_toSet.biUnion fun B hB ↦ (hAs B hB).1
      rw [Finset.coe_insert, sUnion_insert]
      refine le_liminf_measure_union_of_limsup_inter_le
        (.sUnion s.countable_toSet fun B hB ↦ hm B (hs.2 hB)) (hle A hs.1) (ih hs.2) ?_
      rw [← hF.coe_toFinset]
      refine limsup_measure_finset_le _ fun ω hω ↦ ?_
      obtain ⟨hωA, B, hB, hωB⟩ := hF.mem_toFinset.1 hω
      exact (hAs B hB).2 ω ⟨hωA, hωB⟩
  rcases 𝒜.eq_empty_or_nonempty with rfl | hne
  · simp
  -- the measure of the countable union is the supremum over an increasing sequence of them
  obtain ⟨f, rfl⟩ := hc.exists_eq_range hne
  rw [sUnion_range, measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun n ↦ ?_
  rw [← partialSups_eq_accumulate, partialSups_eq_sUnion_image]
  refine (key _ (by simp [image_subset_iff])).trans (liminf_le_liminf (.of_forall fun i ↦ ?_))
  exact measure_mono (by simp [iUnion_subset_iff, subset_iUnion f])

end MeasureTheory.Measure
