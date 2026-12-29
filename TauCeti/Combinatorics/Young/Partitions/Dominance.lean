/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Dominance
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import Mathlib.Tactic.Ring

/-!
# Dominance of partitions through row lengths

For a partition `ν` with at most `N` parts, the row lengths of its Young diagram form a vector
`Fin N → ℕ` listing the parts in decreasing order, padded with zeros. Its prefix sums are the
partial sums of the sorted parts (`YoungDiagram.prefixSum_rowLen_ofPartition`), so dominance of
partitions, `Nat.Partition.Dominates`, is the dominance order `TauCeti.Dominates` between these
vectors (`Nat.Partition.dominates_iff_dominates_rowLen`). This transfers inequalities between
prefix sums of vectors, such as those for largest subset sums and majorization, to partitions.

It also gives the strict monotonicity in the dominance order of the sum `n(λ) = ∑ᵢ i λᵢ` of the row
indices of the cells of the diagram of `λ`, rows numbered from `0`, and of the sum
`n(λ') = ∑ᵢ (λᵢ choose 2)` of their column indices: the first decreases and the second increases.

## Main results

* `Nat.Partition.rowLen_zero_ofPartition_lt_iff`: the first row is shorter than `n` exactly for the
  partitions of `n` other than `(n)`.
* `YoungDiagram.prefixSum_rowLen_ofPartition`: the prefix sums of the row lengths on `Fin N` are
  the partial sums of the sorted parts.
* `Nat.Partition.dominates_iff_dominates_rowLen`: for partitions with at most `N` parts, `λ`
  dominates `μ` exactly when the row lengths of `μ` lie below those of `λ` on `Fin N`.
* `Nat.Partition.StrictlyDominates.sum_cells_fst_lt`,
  `Nat.Partition.StrictlyDominates.sum_cells_snd_lt`: if `λ` strictly dominates `μ`, then
  `n(λ) < n(μ)` and `n(μ') < n(λ')`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter I, §1, (1.5) and (1.6), for the two expressions of `n(λ)`.
-/

public section

open Finset

namespace YoungDiagram

variable {n N : ℕ}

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

/-- The first row of the diagram of a partition of `n` has fewer than `n` cells exactly when the
partition is not `(n)`, the top element of the dominance order. -/
theorem rowLen_zero_ofPartition_lt_iff {μ : n.Partition} :
    (ofPartition μ).rowLen 0 < n ↔ μ ≠ indiscrete n := by
  have hle : (ofPartition μ).rowLen 0 ≤ n :=
    (rowLen_le_card _ 0).trans_eq (card_ofPartition μ)
  rw [hle.lt_iff_ne, not_iff_not]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Subsingleton.elim μ (indiscrete 0)]
  refine ⟨fun h ↦ dominates_indiscrete_iff.1 (dominates_iff.2 fun k ↦ ?_), ?_⟩
  · -- One row of length `n` already accounts for all the parts.
    rcases k with _ | k
    · simp
    rw [← sum_range_rowLen_ofPartition μ]
    calc (((indiscrete n).parts.sort (· ≥ ·)).take (k + 1)).sum ≤ n := by
          simp [indiscrete_parts hn]
      _ = (ofPartition μ).rowLen 0 := h.symm
      _ ≤ _ := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.2 k.succ_pos)
  · rintro rfl
    simp [indiscrete_parts hn]

/-- For partitions with at most `N` parts, `λ` dominates `μ` exactly when the row lengths of `μ`
lie below those of `λ` in the dominance order on `Fin N`. -/
theorem dominates_iff_dominates_rowLen {lam μ : n.Partition} (hlam : lam.parts.card ≤ N)
    (hμ : μ.parts.card ≤ N) :
    lam.Dominates μ ↔ TauCeti.Dominates (fun i : Fin N ↦ (ofPartition μ).rowLen i)
      fun i : Fin N ↦ (ofPartition lam).rowLen i := by
  rw [dominates_iff, TauCeti.dominates_iff_forall_prefixSum_le]
  simp only [sum_fin_rowLen_ofPartition hlam, sum_fin_rowLen_ofPartition hμ,
    prefixSum_rowLen_ofPartition hlam, prefixSum_rowLen_ofPartition hμ, true_and]

/-- For a partition `ν` of `n`, the pairing of its row lengths `ν₀, …, ν_{n-1}` with `2ρ`, plus
twice the sum of the row indices of its cells, is `(n - 1) n`. -/
private theorem twoRhoPairing_rowLen_add (ν : n.Partition) :
    TauCeti.twoRhoPairing (fun i : Fin n ↦ ((ofPartition ν).rowLen i : ℤ)) +
      2 * ((∑ c ∈ (ofPartition ν).cells, c.1 : ℕ) : ℤ) = (n - 1) * n := by
  have hsum : ∑ i : Fin n, ((n : ℤ) - 1) * (ofPartition ν).rowLen i = (n - 1) * n := by
    rw [← mul_sum]
    exact congrArg _ (mod_cast sum_fin_rowLen_ofPartition ν.card_parts_le)
  rw [sum_cells_fst_eq_sum_range _ ((colLen_zero_ofPartition ν).trans_le ν.card_parts_le),
    ← Fin.sum_univ_eq_sum_range, TauCeti.twoRhoPairing_eq_sum_zsmul, Nat.cast_sum, mul_sum,
    ← sum_add_distrib, ← hsum]
  exact sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, Nat.cast_mul]; ring

/-- **`n(λ)` is strictly decreasing in the dominance order**: if `λ` strictly dominates `μ`, then
the sum `n(λ) = ∑ᵢ i λᵢ` of the row indices of the cells of `λ` is less than that of `μ`. -/
theorem StrictlyDominates.sum_cells_fst_lt {lam μ : n.Partition} (h : lam.StrictlyDominates μ) :
    ∑ c ∈ (ofPartition lam).cells, c.1 < ∑ c ∈ (ofPartition μ).cells, c.1 := by
  obtain ⟨hdom, hne⟩ := strictlyDominates_iff.1 h
  have hrow {κ ν : n.Partition} := dominates_iff_dominates_rowLen κ.card_parts_le ν.card_parts_le
  have hlt := TauCeti.Dominates.twoRhoPairing_lt
    (a := fun i : Fin n ↦ ((ofPartition μ).rowLen i : ℤ))
    (g := fun i : Fin n ↦ ((ofPartition lam).rowLen i : ℤ))
    (TauCeti.dominates_natCast_iff.2 (hrow.1 hdom)) fun heq ↦
      hne (hdom.antisymm (hrow.2 (Nat.cast_injective.comp_left heq ▸ .refl _)))
  have hlam := twoRhoPairing_rowLen_add lam
  have hμ := twoRhoPairing_rowLen_add μ
  omega

/-- **`n(λ')` is strictly increasing in the dominance order**: if `λ` strictly dominates `μ`, then
the sum `n(λ') = ∑ᵢ (λᵢ choose 2)` of the column indices of the cells of `λ` is greater than that
of `μ`. -/
theorem StrictlyDominates.sum_cells_snd_lt {lam μ : n.Partition} (h : lam.StrictlyDominates μ) :
    ∑ c ∈ (ofPartition μ).cells, c.2 < ∑ c ∈ (ofPartition lam).cells, c.2 := by
  simpa [ofPartition_conjugate] using h.conjugate.sum_cells_fst_lt

end Nat.Partition
