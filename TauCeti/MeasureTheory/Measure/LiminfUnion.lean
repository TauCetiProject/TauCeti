/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Order.Filter.ENNReal

/-!
# Lower bounds for limits of measures of unions

The portmanteau theorem reduces convergence in distribution to the inequalities
`μ G ≤ liminf μᵢ G` for open sets `G`. This file passes such inequalities from the members of a
family of sets to their union. For a disjoint family this is Fatou's lemma for sums. Here the
sets may overlap, provided that the measures of the overlaps converge.

## Main statements

* `MeasureTheory.Measure.le_liminf_measure_union_of_tendsto_inter`: the inequality passes from `A`
  and `B` to `A ∪ B` when the measure of `A ∩ B` converges.
* `MeasureTheory.Measure.le_liminf_measure_sUnion_of_tendsto_singleton`: the inequality passes from
  the members of a countable family to its union when two distinct members have finitely many common
  points and the mass of each of these points converges.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {Ω ι : Type*} [MeasurableSpace Ω] {l : Filter ι} {μ : Measure Ω} {μs : ι → Measure Ω}

/-- If `μ A ≤ liminf μᵢ A` and `μ B ≤ liminf μᵢ B`, and if `μᵢ (A ∩ B)` converges to `μ (A ∩ B)`,
then `μ (A ∪ B) ≤ liminf μᵢ (A ∪ B)`. -/
theorem le_liminf_measure_union_of_tendsto_inter {A B : Set Ω} (hB : MeasurableSet B)
    (hμA : μ A ≤ l.liminf fun i ↦ μs i A) (hμB : μ B ≤ l.liminf fun i ↦ μs i B)
    (hAB : Tendsto (fun i ↦ μs i (A ∩ B)) l (𝓝 (μ (A ∩ B)))) :
    μ (A ∪ B) ≤ l.liminf fun i ↦ μs i (A ∪ B) := by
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
  -- for `c < d < μ (A ∪ B)`, eventually the sum exceeds `d + μ (A ∩ B)` while the measure of the
  -- intersection is below `μ (A ∩ B) + (d - c)`
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨c, hbc, hc⟩ := exists_between hb
  refine hbc.trans_le (le_liminf_of_le (h := ?_))
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  have hlt : μ (A ∩ B) < μ (A ∩ B) + (d - c) :=
    ENNReal.lt_add_right hfin (tsub_pos_of_lt hcd).ne'
  have hlt' : d + μ (A ∩ B) < μ (A ∪ B) + μ (A ∩ B) := ENNReal.add_lt_add_right hfin hd
  filter_upwards [hAB.eventually_lt_const hlt,
    eventually_lt_of_lt_liminf (hlt'.trans_le hsum)] with i hi hi'
  by_contra! hcon
  refine lt_irrefl _ (hi'.trans_le ((add_le_add hcon.le hi.le).trans ?_))
  rw [add_left_comm, add_tsub_cancel_of_le hcd.le, add_comm]

/-- Let `𝒜` be a countable family of measurable sets with `μ A ≤ liminf μᵢ A` for every `A ∈ 𝒜`. If
two distinct members of `𝒜` have only finitely many common points, and `μᵢ {ω}` converges to `μ {ω}`
at each of these points, then `μ (⋃₀ 𝒜) ≤ liminf μᵢ (⋃₀ 𝒜)`. -/
theorem le_liminf_measure_sUnion_of_tendsto_singleton [MeasurableSingletonClass Ω]
    {𝒜 : Set (Set Ω)} (hc : 𝒜.Countable) (hm : ∀ A ∈ 𝒜, MeasurableSet A)
    (hle : ∀ A ∈ 𝒜, μ A ≤ l.liminf fun i ↦ μs i A)
    (hinter : 𝒜.Pairwise fun A B ↦ (A ∩ B).Finite ∧
      ∀ ω ∈ A ∩ B, Tendsto (fun i ↦ μs i {ω}) l (𝓝 (μ {ω}))) :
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
      refine le_liminf_measure_union_of_tendsto_inter
        (.sUnion s.countable_toSet fun B hB ↦ hm B (hs.2 hB)) (hle A hs.1) (ih hs.2) ?_
      rw [← hF.coe_toFinset]
      simp only [← sum_measure_singleton]
      refine tendsto_finsetSum _ fun ω hω ↦ ?_
      obtain ⟨hωA, B, hB, hωB⟩ := hF.mem_toFinset.1 hω
      exact (hAs B hB).2 ω ⟨hωA, hωB⟩
  rcases 𝒜.eq_empty_or_nonempty with rfl | hne
  · simp
  -- the measure of the countable union is the supremum over an increasing sequence of them
  obtain ⟨f, rfl⟩ := hc.exists_eq_range hne
  rw [sUnion_range, measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun n ↦ ?_
  have hacc : accumulate f n = ⋃₀ ↑((Finset.range (n + 1)).image f) := by
    ext ω
    simp [accumulate_def]
  rw [hacc]
  refine (key _ (by simp [image_subset_iff])).trans (liminf_le_liminf (.of_forall fun i ↦ ?_))
  exact measure_mono (by simp [iUnion_subset_iff, subset_iUnion f])

end MeasureTheory.Measure
