/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.SelfConjugate.Basic
public import TauCeti.Combinatorics.Young.Durfee
import TauCeti.Combinatorics.Young.Partitions

/-!
# Durfee squares of self-conjugate partitions

Removing the `k × k` Durfee square of a symmetric Young diagram leaves a piece to its right and a
piece `ν` below it. The first row of `ν` has length at most `k`, and the right piece is the
transpose of `ν`, so the diagram has `k² + 2|ν|` cells. Conversely, for every diagram `ν` with
first row of length at most `k`, the square with `ν` below it and the transpose of `ν` to its right
is a symmetric diagram with Durfee square of side `k`. Hence the self-conjugate partitions of `n`
with Durfee square of side `k` are counted by the partitions of `(n - k²) / 2` into parts at most
`k` when `k² ≤ n` and `n - k²` is even, and there are none otherwise.

## Main results

* `Nat.Partition.card_selfConjugates_durfeeSize`: the self-conjugate partitions of `n` with
  Durfee square of side `k` are equinumerous with the partitions of `(n - k²) / 2` into parts at
  most `k` when `k² ≤ n` and `n - k²` is even, and there are none otherwise.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Exercise 1.76 and its solution, pp. 116 and 163.
-/

public section

open Finset

namespace Nat.Partition

open YoungDiagram

/-- A self-conjugate partition of `n` with Durfee square of side `k` has `k² ≤ n`, `n - k²` even,
and the piece below its Durfee square has `(n - k²) / 2` cells. -/
private theorem card_below_of_selfConjugate {n k : ℕ} {μ : n.Partition}
    (hμ : μ ∈ selfConjugates n) (hk : (ofPartition μ).durfeeSize = k) :
    k ^ 2 ≤ n ∧ Even (n - k ^ 2) ∧
      (durfeeDissection (ofPartition μ)).2.2.val.card = (n - k ^ 2) / 2 := by
  have h := card_eq_durfeeSize_sq_add_two_mul (conjugate_eq_self_iff.1 (mem_selfConjugates.1 hμ))
  rw [card_ofPartition, hk] at h
  refine ⟨by omega, ⟨(durfeeDissection (ofPartition μ)).2.2.val.card, by omega⟩, by omega⟩

/-- **Durfee squares of self-conjugate partitions** (Stanley EC1, Exercise 1.76): the
self-conjugate partitions of `n` with Durfee square of side `k` are equinumerous with the
partitions of `(n - k²) / 2` into parts at most `k` when `k² ≤ n` and `n - k²` is even, and there
are none otherwise. -/
theorem card_selfConjugates_durfeeSize (n k : ℕ) :
    #{μ ∈ selfConjugates n | (ofPartition μ).durfeeSize = k} =
      if k ^ 2 ≤ n ∧ Even (n - k ^ 2) then #(restricted ((n - k ^ 2) / 2) (· ≤ k)) else 0 := by
  split_ifs with hc
  swap
  · refine Finset.card_eq_zero.2 (filter_eq_empty_iff.2 fun μ hμ hk ↦ hc ?_)
    obtain ⟨h₁, h₂, -⟩ := card_below_of_selfConjugate hμ hk
    exact ⟨h₁, h₂⟩
  obtain ⟨hle, m, hm⟩ := hc
  have hn : n = k ^ 2 + (n - k ^ 2) / 2 + (n - k ^ 2) / 2 := by omega
  refine card_bij'
    (fun μ hμ ↦ (durfeeDissection (ofPartition μ)).2.2.val.toPartition
      (card_below_of_selfConjugate (mem_filter.1 hμ).1 (mem_filter.1 hμ).2).2.2)
    (fun ν hν ↦ (durfeeDissection.symm ⟨k,
      ⟨ofPartition ν, (mem_restricted_le_iff_rowLen_zero_ofPartition_le ν).1 hν⟩,
      ⟨ofPartition ν, (mem_restricted_le_iff_rowLen_zero_ofPartition_le ν).1 hν⟩⟩).toPartition
      (by rw [card_durfeeDissection_symm, card_ofPartition, ← hn]))
    (fun μ hμ ↦ ?_) (fun ν hν ↦ ?_) (fun μ hμ ↦ ?_) (fun ν hν ↦ ?_)
  · rw [mem_restricted_le_iff_rowLen_zero_ofPartition_le, ofPartition_toPartition]
    have h := (durfeeDissection (ofPartition μ)).2.2.property
    exact h.trans_eq ((durfeeDissection_fst _).trans (mem_filter.1 hμ).2)
  · rw [mem_filter, mem_selfConjugates, conjugate_eq_self_iff, ofPartition_toPartition,
      transpose_durfeeDissection_symm, durfeeSize_durfeeDissection_symm]
    exact ⟨rfl, rfl⟩
  · obtain ⟨hμ, hk⟩ := mem_filter.1 hμ
    have hs := conjugate_eq_self_iff.1 (mem_selfConjugates.1 hμ)
    refine ofPartition_injective ?_
    rw [ofPartition_toPartition]
    conv_rhs => rw [← durfeeDissection.symm_apply_apply (ofPartition μ)]
    refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
    simp only [mem_durfeeDissection_symm, ofPartition_toPartition,
      durfeeDissection_fst, hk, durfeeDissection_right_eq_below hs]
  · refine ofPartition_injective ?_
    rw [ofPartition_toPartition, ofPartition_toPartition, Equiv.apply_symm_apply]

end Nat.Partition
