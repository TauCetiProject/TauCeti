/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Algebra.Order.BigOperators.Antitone
import TauCeti.Data.List.GetD
import TauCeti.Data.Multiset.Sort

/-!
# Partitions and Young diagrams

Mathlib relates partitions of `n` and Young diagrams with `n` cells by
`YoungDiagram.ofPartition`, which builds the Young diagram whose rows are the decreasingly sorted
parts of a partition, and `YoungDiagram.toPartition`, which reads the row lengths of a sized
diagram back as a partition; these are inverse to each other (`YoungDiagram.equivPartition`).

This file adds the individual row and column lengths of `YoungDiagram.ofPartition` (column `j` has
one cell for each part larger than `j`, the first row is the largest part, the nonempty rows
listed in order are the parts, so sums and products over the rows are sums and products over the
parts (`YoungDiagram.prod_rowLen_ofPartition`) and the rows of a partition of `n` have `n` cells in
all (`YoungDiagram.sum_fin_rowLen_ofPartition`), a property of `0` holds for all row lengths
exactly when it holds for all parts (`YoungDiagram.forall_rowLen_ofPartition_iff`), the first `k`
rows hold the `k` largest parts, and any `k` rows numbered by parts hold at most as much as the
first `k`), row- and column-length bounds for the special shapes `Nat.Partition.ones`,
`Nat.Partition.indiscrete` and `Nat.Partition.singletonSecondRow`, the parts of
`YoungDiagram.toPartition`, the injectivity of `YoungDiagram.ofPartition` (partitions of the same
number with nested diagrams are equal, `YoungDiagram.eq_of_ofPartition_le`), the equivalence that
indexes a family over the Young diagrams with `k` cells by the partitions of `k`
(`YoungDiagram.sigmaPartitionEquiv`), the resulting rewriting
of a sum over Young diagrams as a sum over the partitions of each size
(`YoungDiagram.sum_antidiagonal_sum_filter_ofPartition_mem`) and count of the partitions whose
diagram is the unique witness of a property
(`YoungDiagram.sum_antidiagonal_card_filter_eq_one`), and the **shape
partition** `TauCeti.shapePartition` of a Young diagram, a partition of `μ.card` itself rather
than of a number equal to it, whose parts for the diagram of a partition `p` are those of `p`
(`TauCeti.shapePartition_ofPartition_parts`).

## References

* [Mathlib PR #39722](https://github.com/leanprover-community/mathlib4/pull/39722)
  (Kevin Gomez), which added `Mathlib/Combinatorics/Enumerative/Partition/YoungDiagram.lean`:
  the `YoungDiagram.ofPartition`/`YoungDiagram.toPartition` correspondence,
  `YoungDiagram.equivPartition` and `Nat.Partition.conjugate` that this file builds on.
-/

public section

namespace YoungDiagram

/-- The Young diagram of a partition of zero is empty. -/
@[simp]
theorem ofPartition_partition_zero (p : Nat.Partition 0) : ofPartition p = ⊥ :=
  YoungDiagram.ext ((Finset.card_eq_zero.mp (card_ofPartition p)).trans cells_bot.symm)

/-- The parts of the partition of a sized Young diagram are its row lengths. -/
@[simp]
theorem toPartition_parts {n : ℕ} (μ : YoungDiagram) (h : μ.card = n) :
    (μ.toPartition h).parts = μ.rowLens := by
  rfl

/-- The row lengths of the Young diagram of a partition are its decreasingly sorted parts, padded
by zeros. -/
@[simp]
theorem rowLen_ofPartition {n : ℕ} (ν : n.Partition) (i : ℕ) :
    (ofPartition ν).rowLen i = (ν.parts.sort (· ≥ ·)).getD i 0 := by
  rw [← getD_rowLens, rowLens_ofPartition_eq_sort_parts]

/-- **The Young diagram of a partition has one row per part**: its rows are the parts, so the
length of its first column counts them.  This is not a `simp` lemma: `simp` reaches the same
normal form through `YoungDiagram.colLen_ofPartition` and `Nat.Partition.filter_pos_parts`. -/
theorem colLen_zero_ofPartition {n : ℕ} (ν : n.Partition) :
    (ofPartition ν).colLen 0 = ν.parts.card := by
  rw [← length_rowLens, rowLens_ofPartition_eq_sort_parts, Multiset.length_sort]

/-- **The nonempty rows of the Young diagram of a partition are its parts**: row `i` is nonempty
exactly when the partition has more than `i` parts. -/
theorem rowLen_ofPartition_pos_iff {n : ℕ} {ν : n.Partition} {i : ℕ} :
    0 < (ofPartition ν).rowLen i ↔ i < ν.parts.card := by
  rw [rowLen_pos_iff, colLen_zero_ofPartition]

/-- **The partial sums of the sorted parts of a partition are row sums**: the `k` largest parts of
`ν` add up to the total length of the first `k` rows of its Young diagram. -/
theorem sum_range_rowLen_ofPartition {n : ℕ} (ν : n.Partition) (k : ℕ) :
    ∑ i ∈ Finset.range k, (ofPartition ν).rowLen i = ((ν.parts.sort (· ≥ ·)).take k).sum := by
  rw [← rowLens_ofPartition_eq_sort_parts, sum_take_rowLens]

/-- The row lengths of the Young diagram of a partition, listed over its rows, are its parts. -/
theorem map_univ_rowLen_ofPartition {n : ℕ} (ν : n.Partition) :
    (Finset.univ : Finset (Fin ν.parts.card)).val.map
        (fun i : Fin ν.parts.card => (ofPartition ν).rowLen i) = ν.parts := by
  conv_rhs => rw [← Multiset.sort_eq ν.parts (· ≥ ·), ← rowLens_ofPartition_eq_sort_parts,
    rowLens, colLen_zero_ofPartition]
  rw [Fin.univ_val_map, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map,
    Function.comp_def]

/-- A property of `0` holds for all row lengths of the Young diagram of a partition exactly when it
holds for all parts: the row lengths are the parts, followed by zeros. -/
theorem forall_rowLen_ofPartition_iff {n : ℕ} (ν : n.Partition) {p : ℕ → Prop} (hp : p 0) :
    (∀ i, p ((ofPartition ν).rowLen i)) ↔ ∀ r ∈ ν.parts, p r := by
  refine ⟨fun h r hr ↦ ?_, fun h i ↦ ?_⟩
  · rw [← map_univ_rowLen_ofPartition ν] at hr
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hr
    exact h i
  · rw [rowLen_ofPartition]
    exact List.getD_of_forall_mem hp (fun r hr ↦ h r ((Multiset.mem_sort _).1 hr)) i

open Finset in
/-- **Partial row sums over the parts**: the first `k` rows of the Young diagram of `ν` have the
same total length as the rows among them that are numbered by the parts of `ν`, since the rows
beyond the parts are empty. -/
theorem sum_range_rowLen_ofPartition_eq_sum_fin_filter {n : ℕ} (ν : n.Partition) (k : ℕ) :
    ∑ i ∈ range k, (ofPartition ν).rowLen i =
      ∑ i ∈ univ.filter fun i : Fin ν.parts.card => (i : ℕ) < k, (ofPartition ν).rowLen i := by
  refine (sum_subset (fun i hi => ?_) fun i hi hi' => ?_).symm.trans (sum_map _ Fin.valEmbedding _)
  · obtain ⟨i', hi', rfl⟩ := mem_map.mp hi
    exact mem_range.mpr (mem_filter.mp hi').2
  · -- A row numbered beyond the parts is empty.
    refine Nat.eq_zero_of_not_pos fun h => hi' (mem_map.mpr ⟨⟨i, ?_⟩, ?_, rfl⟩)
    · exact rowLen_ofPartition_pos_iff.mp h
    · exact mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩

open Finset in
/-- **Any `k` rows hold at most the `k` largest parts**: the rows of the Young diagram of `ν`
numbered by a set of at most `k` parts have total length at most that of the first `k` rows, the
row lengths being decreasing. -/
theorem sum_rowLen_ofPartition_le_sum_range {n : ℕ} (ν : n.Partition)
    {T : Finset (Fin ν.parts.card)} {k : ℕ} (hT : #T ≤ k) :
    ∑ j ∈ T, (ofPartition ν).rowLen j ≤ ∑ j ∈ range k, (ofPartition ν).rowLen j := by
  -- Number the rows of `T` by their indices in `ℕ`, where the row lengths are antitone.
  refine (sum_map T Fin.valEmbedding fun j => (ofPartition ν).rowLen j).symm.trans_le <|
    (sum_le_sum_range_card (fun i j h => (ofPartition ν).rowLen_anti i j h) _).trans ?_
  exact sum_le_sum_of_subset (range_subset_range.mpr (by rwa [card_map]))

/-- A product over the rows of the Young diagram of a partition of a function of the row lengths
is the product of that function over the parts. -/
@[to_additive /-- A sum over the rows of the Young diagram of a partition of a function of the row
lengths is the sum of that function over the parts. -/]
theorem prod_rowLen_ofPartition {M : Type*} [CommMonoid M] {n : ℕ} (ν : n.Partition)
    (g : ℕ → M) :
    ∏ i : Fin ν.parts.card, g ((ofPartition ν).rowLen i) = (ν.parts.map g).prod := by
  conv_rhs => rw [← map_univ_rowLen_ofPartition ν, Multiset.map_map]
  rw [Finset.prod_eq_multiset_prod, Function.comp_def]

/-- **The rows of the Young diagram of a partition of `n` have `n` cells in all**: for a
partition `ν` of `n` with at most `N` parts, the first `N` rows hold `n` cells. -/
theorem sum_fin_rowLen_ofPartition {n N : ℕ} {ν : n.Partition} (hν : ν.parts.card ≤ N) :
    ∑ i : Fin N, (ofPartition ν).rowLen i = n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (ofPartition ν).rowLen i),
    ← card_eq_sum_range_rowLen _ ((colLen_zero_ofPartition ν).trans_le hν), card_ofPartition]

/-- **The columns of the Young diagram of a partition**: column `j` has one cell for each part
larger than `j`. -/
@[simp]
theorem colLen_ofPartition {n : ℕ} (ν : n.Partition) (j : ℕ) :
    (ofPartition ν).colLen j = (ν.parts.filter (j < ·)).card := by
  set μ := ofPartition ν
  -- The rows longer than `j` are exactly the rows meeting column `j`.
  have hrange : (Finset.range (μ.colLen 0)).filter (fun i => j < μ.rowLen i) =
      Finset.range (μ.colLen j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, ← mem_iff_lt_rowLen, ← mem_iff_lt_colLen]
    exact ⟨And.right, fun h => ⟨μ.up_left_mem le_rfl j.zero_le h, h⟩⟩
  rw [← Multiset.sort_eq ν.parts (· ≥ ·), ← rowLens_ofPartition_eq_sort_parts,
    card_filter_coe_rowLens, hrange, Finset.card_range]

/-- **The first row of the Young diagram of a partition is its largest part**, with value `0` for
the empty partition. -/
theorem rowLen_zero_ofPartition {n : ℕ} (ν : n.Partition) :
    (ofPartition ν).rowLen 0 = ν.parts.sup := by
  -- Both sides exceed `j` exactly when some part exceeds `j`, that is, when `(0, j)` is a cell.
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen, colLen_ofPartition, Multiset.card_pos_iff_exists_mem,
    ← not_le, Multiset.sup_le]
  simp

/-- A partition has all parts at most `d` exactly when its Young diagram's first row has
length at most `d`. -/
theorem _root_.Nat.Partition.mem_restricted_le_iff_rowLen_zero_ofPartition_le {n d : ℕ}
    (ν : n.Partition) :
    ν ∈ Nat.Partition.restricted n (· ≤ d) ↔ (ofPartition ν).rowLen 0 ≤ d := by
  rw [rowLen_zero_ofPartition, Multiset.sup_le]
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The Young diagram construction is injective on partitions of a fixed size. -/
theorem ofPartition_injective {n : ℕ} : Function.Injective (ofPartition (n := n)) :=
  fun _ _ h => equivPartition.symm.injective (Subtype.ext h)

/-- Two partitions of the same number whose Young diagrams are nested are equal. -/
theorem eq_of_ofPartition_le {n : ℕ} {μ ν : n.Partition} (h : ofPartition μ ≤ ofPartition ν) :
    μ = ν :=
  ofPartition_injective (eq_of_le_of_card_le h (by rw [card_ofPartition, card_ofPartition]))

/-- **Families over the Young diagrams with `k` cells.** For a family of types `β` indexed by Young
diagrams, the elements of `β` over the diagrams of the partitions of `k` are the elements over the
Young diagrams with `k` cells. -/
def sigmaPartitionEquiv (β : YoungDiagram → Type*) (k : ℕ) :
    (Σ μ : k.Partition, β (ofPartition μ)) ≃ {x : Σ ν, β ν // x.1.card = k} :=
  (equivPartition.symm.sigmaCongrLeft (β := fun ν => β ν.val)).trans
    (Equiv.subtypeSigmaEquiv β (·.card = k)).symm

/-- The equivalence replaces a partition by its Young diagram. -/
@[simp]
theorem val_sigmaPartitionEquiv_apply {β : YoungDiagram → Type*} {k : ℕ}
    (x : Σ μ : k.Partition, β (ofPartition μ)) :
    (sigmaPartitionEquiv β k x).val = ⟨ofPartition x.1, x.2⟩ := by
  rfl

/-- The inverse equivalence recovers a partition from its Young diagram. -/
@[simp]
theorem sigmaPartitionEquiv_symm_apply_ofPartition {β : YoungDiagram → Type*} {k : ℕ}
    (μ : k.Partition) (b : β (ofPartition μ)) (h : (ofPartition μ).card = k) :
    (sigmaPartitionEquiv β k).symm ⟨⟨ofPartition μ, b⟩, h⟩ = ⟨μ, b⟩ :=
  (Equiv.symm_apply_eq _).2 (Subtype.ext (val_sigmaPartitionEquiv_apply ⟨μ, b⟩).symm)

open Finset in
/-- **Summing over Young diagrams by size.** A sum over a finite set `T` of Young diagrams with at
most `n` cells is the sum, over the decompositions `n = r + m`, of the sums over the partitions of
`m` whose Young diagram lies in `T`. -/
theorem sum_antidiagonal_sum_filter_ofPartition_mem {M : Type*} [AddCommMonoid M] {n : ℕ}
    {T : Finset YoungDiagram} [DecidablePred (· ∈ T)] (hT : ∀ ν ∈ T, ν.card ≤ n)
    (F : YoungDiagram → M) :
    ∑ p ∈ antidiagonal n, ∑ ν : p.2.Partition with ofPartition ν ∈ T, F (ofPartition ν) =
      ∑ ν ∈ T, F ν := by
  rw [sum_sigma']
  refine sum_bij (fun x _ => ofPartition x.2) (fun x hx => ?_) ?_ (fun ν hν => ?_) fun _ _ => rfl
  · exact (mem_filter.mp (mem_sigma.mp hx).2).2
  · -- The size of the diagram determines the decomposition of `n`.
    rintro ⟨⟨r, m⟩, ν⟩ hν ⟨⟨r', m'⟩, ν'⟩ hν' h
    obtain rfl : m = m' := by simpa using congrArg YoungDiagram.card h
    obtain rfl : r = r' := by
      have h₁ := mem_antidiagonal.mp (mem_sigma.mp hν).1
      have h₂ := mem_antidiagonal.mp (mem_sigma.mp hν').1
      dsimp only at h₁ h₂
      omega
    exact congrArg (Sigma.mk (r, m)) (ofPartition_injective h)
  · exact ⟨⟨(n - ν.card, ν.card), ν.toPartition rfl⟩,
      by simpa using ⟨Nat.sub_add_cancel (hT ν hν), hν⟩, ofPartition_toPartition rfl⟩

open Finset in
/-- **Counting the partitions whose diagram is the unique witness of a property.** If exactly one
Young diagram has the property `Q`, and it has at most `n` cells, then exactly one partition `ν` of
a summand `m` of `n = r + m` has a Young diagram with the property `Q`. -/
theorem sum_antidiagonal_card_filter_eq_one {n : ℕ} (Q : YoungDiagram → Prop) [DecidablePred Q]
    (hQ : ∃! ν, Q ν) (hcard : ∀ ν, Q ν → ν.card ≤ n) :
    ∑ p ∈ antidiagonal n, #{ν : p.2.Partition | Q (ofPartition ν)} = 1 := by
  classical
  obtain ⟨ν₀, hν₀, huniq⟩ := hQ
  have hmem (ν : YoungDiagram) : ν ∈ ({ν₀} : Finset YoungDiagram) ↔ Q ν :=
    mem_singleton.trans ⟨fun h => h ▸ hν₀, huniq ν⟩
  simpa only [card_eq_sum_ones, hmem, sum_singleton] using
    sum_antidiagonal_sum_filter_ofPartition_mem (T := {ν₀})
      (fun ν hν => hcard ν ((hmem ν).mp hν)) fun _ => 1

/-- **The rows of the Young diagram of the partition `(1ⁿ)`**: each of the first `n` rows is a
single cell, and the other rows are empty. -/
theorem rowLen_ofPartition_ones (n i : ℕ) :
    (ofPartition (TauCeti.Nat.Partition.ones n)).rowLen i = if i < n then 1 else 0 := by
  rw [rowLen_ofPartition, TauCeti.Nat.Partition.ones_parts, Multiset.sort_replicate]
  split_ifs with hi
  · exact List.getD_replicate (x := 1) hi
  · exact List.getD_eq_default _ _ (by simpa using hi)

/-- **The Young diagram of the partition `(1ⁿ)` is a single column**: every part is `1`, so every
row has at most one cell. -/
theorem rowLen_ofPartition_ones_le_one (n i : ℕ) :
    (ofPartition (TauCeti.Nat.Partition.ones n)).rowLen i ≤ 1 := by
  rw [rowLen_ofPartition_ones]
  split_ifs <;> omega

/-- **The Young diagram of the partition `(n)` has at most one row**: for `n > 0` its only part is
`n`, so there is nothing below the first row, and for `n = 0` the diagram is empty. -/
theorem colLen_ofPartition_indiscrete_le_one (n : ℕ) :
    (ofPartition (Nat.Partition.indiscrete n)).colLen 0 ≤ 1 := by
  rw [colLen_zero_ofPartition]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.Partition.indiscrete_parts hn.ne']
    simp

/-- The second row of the Young diagram of the partition `(n+1, 1)` is a single cell. -/
theorem rowLen_ofPartition_singletonSecondRow_one (n : ℕ) :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow n)).rowLen 1 = 1 := by
  rw [rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
  rfl

/-- The Young diagram of the partition `(n+1, 1)` has no third row. -/
theorem rowLen_ofPartition_singletonSecondRow_two (n : ℕ) :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow n)).rowLen 2 = 0 := by
  rw [rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
  rfl

end YoungDiagram

namespace TauCeti

/-- The **shape partition** of a Young diagram: the partition of `μ.card` whose parts are the row
lengths. -/
def shapePartition (μ : YoungDiagram) : μ.card.Partition :=
  μ.toPartition rfl

/-- A partition built from a Young diagram along the trivial equality of sizes is its shape
partition. -/
@[simp]
theorem toPartition_eq_shapePartition (μ : YoungDiagram) : μ.toPartition rfl = shapePartition μ :=
  (rfl)

/-- The Young diagram of the shape partition of a Young diagram is that diagram. -/
@[simp]
theorem ofPartition_shapePartition (μ : YoungDiagram) :
    YoungDiagram.ofPartition (shapePartition μ) = μ :=
  YoungDiagram.ofPartition_toPartition rfl

/-- The parts of the shape partition are the row lengths of the diagram. -/
@[simp]
theorem shapePartition_parts (μ : YoungDiagram) :
    (shapePartition μ).parts = μ.rowLens := by
  rfl

/-- Sorting the parts of the shape partition into decreasing order returns the row lengths, which
are already decreasing.  This is not a `simp` lemma: `simp` reaches the same normal form through
`TauCeti.shapePartition_parts` and `YoungDiagram.sort_coe_rowLens`. -/
theorem shapePartition_parts_sort (μ : YoungDiagram) :
    (shapePartition μ).parts.sort (· ≥ ·) = μ.rowLens := by
  rw [shapePartition_parts, YoungDiagram.sort_coe_rowLens]

/-- The shape partition of the Young diagram of a partition `p` has the parts of `p`. It is a
partition of `(YoungDiagram.ofPartition p).card` rather than of `n`, so only the parts can be
compared. -/
theorem shapePartition_ofPartition_parts {n : ℕ} (p : n.Partition) :
    (shapePartition (YoungDiagram.ofPartition p)).parts = p.parts := by
  rw [← toPartition_eq_shapePartition]
  exact congrArg Nat.Partition.parts (YoungDiagram.toPartition_ofPartition (p := p))

end TauCeti
