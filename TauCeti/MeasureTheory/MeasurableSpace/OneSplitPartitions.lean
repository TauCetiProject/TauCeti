/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import TauCeti.Order.Setoid.Partition.Split

/-!
# Measurable one-split partition chains

`TauCeti.OneSplitPartitions` describes finite chains of measurable partitions of a set,
each step splitting one part into two. Such chains can be transported along measurable
embeddings by `TauCeti.OneSplitPartitions.image`. The constructor
`TauCeti.oneSplitPartitions_univ` turns chains of single splits of measurable partitions
of the whole space into this form, for use in successive atom refinements.
-/

public section

open Set

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `P 0, …, P N` are finite partitions of `s` into nonempty measurable sets, each refining the
previous one and having exactly one more part. Thus each step splits one part into two and keeps
the others. The values `P j` for `j > N` are not constrained. -/
structure OneSplitPartitions (s : Set Ω) (N : ℕ) (P : ℕ → Finset (Set Ω)) : Prop where
  measurableSet_of_mem : ∀ j ≤ N, ∀ A ∈ P j, MeasurableSet A
  nonempty_of_mem : ∀ j ≤ N, ∀ A ∈ P j, A.Nonempty
  subset_of_mem : ∀ j ≤ N, ∀ A ∈ P j, A ⊆ s
  existsUnique_mem : ∀ j ≤ N, ∀ ω ∈ s, ∃! A, A ∈ P j ∧ ω ∈ A
  card_succ : ∀ j < N, (P (j + 1)).card = (P j).card + 1
  exists_superset_of_mem : ∀ j < N, ∀ A ∈ P (j + 1), ∃ B ∈ P j, A ⊆ B

/-- One-split partitions of `s` are carried by a measurable embedding `e` to one-split partitions
of `e '' s`. -/
theorem OneSplitPartitions.image {Ω' : Type*} [MeasurableSpace Ω'] [DecidableEq (Set Ω)]
    {e : Ω' → Ω} (he : MeasurableEmbedding e) {s : Set Ω'} {N : ℕ} {P : ℕ → Finset (Set Ω')}
    (hP : OneSplitPartitions s N P) :
    OneSplitPartitions (e '' s) N fun j ↦ (P j).image (e '' ·) where
  measurableSet_of_mem j hj A hA := by
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    exact he.measurableSet_image' (hP.measurableSet_of_mem j hj A' hA')
  nonempty_of_mem j hj A hA := by
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    exact (hP.nonempty_of_mem j hj A' hA').image e
  subset_of_mem j hj A hA := by
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    exact image_mono (hP.subset_of_mem j hj A' hA')
  existsUnique_mem j hj ω hω := by
    obtain ⟨x, hx, rfl⟩ := hω
    obtain ⟨A, ⟨hA, hxA⟩, huniq⟩ := hP.existsUnique_mem j hj x hx
    refine ⟨e '' A, ⟨Finset.mem_image_of_mem _ hA, mem_image_of_mem e hxA⟩, ?_⟩
    rintro B ⟨hB, hxB⟩
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.1 hB
    rw [huniq B' ⟨hB', he.injective.mem_set_image.1 hxB⟩]
  card_succ j hj := by
    simp only [Finset.card_image_of_injective _ (image_injective.2 he.injective),
      hP.card_succ j hj]
  exists_superset_of_mem j hj A hA := by
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨B, hB, hAB⟩ := hP.exists_superset_of_mem j hj A' hA'
    exact ⟨e '' B, Finset.mem_image_of_mem _ hB, image_mono hAB⟩

/-- A chain of single splits of measurable partitions of the whole space is a
`TauCeti.OneSplitPartitions` of `univ`. -/
theorem oneSplitPartitions_univ {N : ℕ} {R : ℕ → Finset (Set Ω)} {S : ℕ → Set Ω}
    (hR : ∀ i ≤ N, (∀ A ∈ R i, MeasurableSet A) ∧
      Setoid.IsPartition (R i : Set (Set Ω))) (hRs : ∀ i < N, IsSplit (R i) (R (i + 1)) (S i)) :
    OneSplitPartitions univ N R :=
  ⟨fun j hj => (hR j hj).1, fun j hj _ hA => Setoid.nonempty_of_mem_partition (hR j hj).2 hA,
    fun _ _ _ _ => subset_univ _, fun j hj ω _ => (hR j hj).2.2 ω, fun j hj => (hRs j hj).card_eq,
    fun j hj => (hRs j hj).exists_superset⟩

end TauCeti
