/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.Topology.Compactness.Compact

/-!
# σ-additivity of contents on compact open sets

A pairwise disjoint family of open sets, indexed by any type, whose union is compact has only
finitely many nonempty members. Hence an additive content is σ-additive on such families
(`MeasureTheory.addContent_iUnion_eq_tsum_of_isOpen_of_isCompact`), and a content on a ring of
sets is σ-subadditive when every member of the ring is compact and open
(`MeasureTheory.AddContent.isSigmaSubadditive_of_isOpen_of_isCompact`). No finiteness of the
content is needed, unlike for inner regular contents (Mathlib's
`MeasureTheory.addContent_iUnion_eq_sum_of_innerRegular`).

The typical ring is that of the clopen subsets of a compact space, such as the cylinder events of
a countable product of finite spaces, so that Mathlib's `MeasureTheory.AddContent.measure` extends
any additive content on them to a measure on the σ-algebra they generate.
-/

public section

open Set Function
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [TopologicalSpace α] {C : Set (Set α)}

/-- An additive content is σ-additive on a pairwise disjoint family of open members, indexed by
any type, whose union is a compact member. Indeed all but finitely many members of the family are
empty. -/
theorem addContent_iUnion_eq_tsum_of_isOpen_of_isCompact {G : Type*} [AddCommMonoid G]
    [TopologicalSpace G] {ι : Type*} (m : AddContent G C) {f : ι → Set α} (hf : ∀ i, f i ∈ C)
    (hUf : (⋃ i, f i) ∈ C) (hf_open : ∀ i, IsOpen (f i))
    (hU : IsCompact (⋃ i, f i)) (hd : Pairwise (Disjoint on f)) :
    m (⋃ i, f i) = ∑' i, m (f i) := by
  obtain ⟨I, hI⟩ := hU.elim_finite_subcover f hf_open subset_rfl
  -- A member outside the finite subcover is disjoint from the whole union, hence empty.
  have hempty (i : ι) (hi : i ∉ I) : f i = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hI (mem_iUnion.2 ⟨i, hx⟩))
    exact disjoint_left.1 (hd (ne_of_mem_of_not_mem hj hi).symm) hx hxj
  have hUI : ⋃ i, f i = ⋃ i ∈ I, f i :=
    Subset.antisymm hI (iUnion₂_subset fun i _ => subset_iUnion f i)
  rw [tsum_eq_sum fun i hi => by rw [hempty i hi, addContent_empty], hUI,
    addContent_biUnion (fun i _ => hf i) (fun i _ j _ hij => hd hij) (hUI ▸ hUf)]

/-- An additive content on a ring of compact open sets is σ-subadditive, so that
`MeasureTheory.AddContent.measure` extends it to a measure. -/
theorem AddContent.isSigmaSubadditive_of_isOpen_of_isCompact (hC : IsSetRing C)
    (m : AddContent ℝ≥0∞ C) (hC_open : ∀ s ∈ C, IsOpen s) (hC_compact : ∀ s ∈ C, IsCompact s) :
    m.IsSigmaSubadditive :=
  isSigmaSubadditive_of_addContent_iUnion_eq_tsum hC fun _ hf hU hd =>
    addContent_iUnion_eq_tsum_of_isOpen_of_isCompact m hf hU (fun i => hC_open _ (hf i))
      (hC_compact _ hU) hd

end MeasureTheory
