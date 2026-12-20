/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Dominance
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.Combinatorics.Young.Partitions

/-!
# Dominance of partitions through row lengths

For a partition `ν` with at most `N` parts, the row lengths of its Young diagram form a vector
`Fin N → ℕ` listing the parts in decreasing order, padded with zeros. Its prefix sums are the
partial sums of the sorted parts (`YoungDiagram.prefixSum_rowLen_ofPartition`), so dominance of
partitions, `Nat.Partition.Dominates`, is the dominance order `TauCeti.Dominates` between these
vectors (`Nat.Partition.dominates_iff_dominates_rowLen`). This transfers inequalities between
prefix sums of vectors, such as those for largest subset sums and majorization, to partitions.

## Main results

* `YoungDiagram.sum_fin_rowLen_ofPartition_of_card_le`: the first `N` rows hold all the cells.
* `YoungDiagram.prefixSum_rowLen_ofPartition`: the prefix sums of the row lengths on `Fin N` are
  the partial sums of the sorted parts.
* `Nat.Partition.dominates_iff_dominates_rowLen`: for partitions with at most `N` parts, `λ`
  dominates `μ` exactly when the row lengths of `μ` lie below those of `λ` on `Fin N`.
-/

public section

open Finset

namespace YoungDiagram

variable {n N : ℕ}

/-- For a partition `ν` of `n` with at most `N` parts, the first `N` rows of its Young diagram
have `n` cells in all. -/
theorem sum_fin_rowLen_ofPartition_of_card_le {ν : n.Partition} (hν : ν.parts.card ≤ N) :
    ∑ i : Fin N, (ofPartition ν).rowLen i = n := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (ofPartition ν).rowLen i),
    ← card_eq_sum_range_rowLen _ ((colLen_zero_ofPartition ν).trans_le hν), card_ofPartition]

/-- For a partition `ν` with at most `N` parts, the prefix sums of the row lengths of its Young
diagram on `Fin N` are the partial sums of its parts sorted in decreasing order. -/
theorem prefixSum_rowLen_ofPartition {ν : n.Partition} (hν : ν.parts.card ≤ N) (k : ℕ) :
    TauCeti.prefixSum k (fun i : Fin N ↦ (ofPartition ν).rowLen i) =
      ((ν.parts.sort (· ≥ ·)).take k).sum := by
  rw [TauCeti.prefixSum_eq_sum_range, ← sum_range_rowLen_ofPartition]
  -- The rows from the `N`-th on are empty.
  refine sum_subset (range_mono (min_le_left k N)) fun i hi hiN ↦ ?_
  rw [rowLen_eq_zero_iff, colLen_zero_ofPartition]
  simp only [mem_range, lt_min_iff, not_and, not_lt] at hi hiN
  exact hν.trans (hiN hi)

end YoungDiagram

namespace Nat.Partition

open YoungDiagram

variable {n N : ℕ}

/-- For partitions with at most `N` parts, `λ` dominates `μ` exactly when the row lengths of `μ`
lie below those of `λ` in the dominance order on `Fin N`. -/
theorem dominates_iff_dominates_rowLen {lam μ : n.Partition} (hlam : lam.parts.card ≤ N)
    (hμ : μ.parts.card ≤ N) :
    lam.Dominates μ ↔ TauCeti.Dominates (fun i : Fin N ↦ (ofPartition μ).rowLen i)
      fun i : Fin N ↦ (ofPartition lam).rowLen i := by
  rw [dominates_iff, TauCeti.dominates_iff_forall_prefixSum_le]
  simp only [sum_fin_rowLen_ofPartition_of_card_le hlam,
    sum_fin_rowLen_ofPartition_of_card_le hμ, prefixSum_rowLen_ofPartition hlam,
    prefixSum_rowLen_ofPartition hμ, true_and]

end Nat.Partition
