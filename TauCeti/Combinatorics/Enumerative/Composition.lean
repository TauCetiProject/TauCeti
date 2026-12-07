/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Order of the blocks of a composition

The block index of a position in a composition is monotone, and a position lies in one of
the first `k` blocks exactly when it precedes their total size. This lets the consecutive
blocks of an arbitrary composition be used as the level sets of a monotone function,
and hence as the blocks of a standard parabolic subgroup of a symmetric group.

The boundaries of a composition, the partial sums of its blocks, determine it
(`Composition.boundaries_injective`), and two adjacent positions lie in different blocks exactly
when the second one is a boundary (`Composition.index_lt_index_iff_castSucc_mem_boundaries`).
Since `0` and `n` are always boundaries, an inclusion between the boundaries of two compositions
only needs to be checked at the interior points (`Composition.boundaries_subset_boundaries_iff`).
The composition `(1, …, 1)` has every point as a boundary, and the composition `(n)` only `0` and
`n`.
-/

public section

namespace Composition

variable {n : ℕ}

/-- Positions in a composition encounter its blocks in increasing order. -/
theorem index_mono (c : Composition n) : Monotone c.index := by
  intro a b hab
  exact Nat.find_mono (fun i hi ↦ ⟨lt_of_le_of_lt (Fin.le_def.mp hab) hi.1, hi.2⟩)

/-- A position lies in one of the first `k` blocks exactly when it precedes the total size of
those blocks. -/
theorem index_lt_iff (c : Composition n) (x : Fin n) (k : ℕ) :
    (c.index x : ℕ) < k ↔ (x : ℕ) < c.sizeUpTo k := by
  constructor
  · intro h
    exact (c.lt_sizeUpTo_index_succ x).trans_le (c.monotone_sizeUpTo h)
  · intro h
    by_contra hk
    exact ((c.monotone_sizeUpTo (not_lt.mp hk)).trans (c.sizeUpTo_index_le x)).not_gt h

/-- A point of `Fin (n + 1)` is a boundary of a composition exactly when it is the total size of
its first `k` blocks for some `k`. -/
theorem mem_boundaries_iff (c : Composition n) {j : Fin (n + 1)} :
    j ∈ c.boundaries ↔ ∃ k, c.sizeUpTo k = j := by
  simp only [boundaries, Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
    Fin.ext_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    rcases le_or_gt k c.length with h | h
    · exact ⟨⟨k, Nat.lt_succ_of_le h⟩, hk⟩
    · refine ⟨Fin.last _, ?_⟩
      rw [boundary_last, Fin.val_last, ← hk, c.sizeUpTo_ofLength_le k h.le]

/-- Two compositions with the same boundaries are equal. -/
theorem boundaries_injective : Function.Injective (boundaries : Composition n → _) :=
  fun _ _ h => (compositionEquiv n).injective (CompositionAsSet.ext h)

/-- One composition has all the boundaries of another exactly when it does at the interior
points, since every composition has the boundaries `0` and `n`. -/
theorem boundaries_subset_boundaries_iff {c d : Composition n} :
    c.boundaries ⊆ d.boundaries ↔ ∀ i k : Fin n, (k : ℕ) = i + 1 →
      k.castSucc ∈ c.boundaries → k.castSucc ∈ d.boundaries := by
  refine ⟨fun h _ _ _ hk => h hk, fun h j hj => ?_⟩
  rcases j.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [show k.castSucc = 0 from Fin.ext hk]
      exact d.toCompositionAsSet.zero_mem
    · exact h ⟨k - 1, by omega⟩ k (by simp only; omega) hj
  · exact d.toCompositionAsSet.getLast_mem

/-- Every point of `Fin (n + 1)` is a boundary of the composition `(1, …, 1)`. -/
@[simp]
theorem boundaries_ones : (ones n).boundaries = Finset.univ := by
  refine Finset.eq_univ_of_forall fun j => (ones n).mem_boundaries_iff.mpr ⟨j, ?_⟩
  rw [ones_sizeUpTo, min_eq_left (Nat.lt_succ_iff.mp j.isLt)]

/-- The only boundaries of the composition `(n)` with a single block are `0` and `n`. -/
@[simp]
theorem boundaries_single (h : 0 < n) : (single n h).boundaries = {0, Fin.last n} := by
  ext j
  rw [mem_boundaries_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff,
    Fin.val_zero, Fin.val_last]
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact Or.inl (by rw [← hk, sizeUpTo_zero])
    · rw [sizeUpTo_ofLength_le _ _ (by rwa [single_length])] at hk
      exact Or.inr hk.symm
  · rintro (hj | hj)
    · exact ⟨0, by rw [sizeUpTo_zero, hj]⟩
    · exact ⟨1, by rw [sizeUpTo_ofLength_le _ _ (by rw [single_length]), hj]⟩

/-- Two adjacent positions `i` and `k = i + 1` lie in different blocks of a composition exactly
when `k` is a boundary, that is, when `k` starts a block. -/
theorem index_lt_index_iff_castSucc_mem_boundaries (c : Composition n) {i k : Fin n}
    (hik : (k : ℕ) = i + 1) : c.index i < c.index k ↔ k.castSucc ∈ c.boundaries := by
  rw [c.mem_boundaries_iff, Fin.lt_def]
  constructor
  · intro h
    have h₁ := (c.index_lt_iff i _).mp h
    have h₂ := c.sizeUpTo_index_le k
    exact ⟨c.index k, by rw [Fin.val_castSucc]; omega⟩
  · rintro ⟨m, hm⟩
    rw [Fin.val_castSucc] at hm
    have h₁ : (c.index i : ℕ) < m := (c.index_lt_iff i m).mpr (by omega)
    have h₂ : ¬ (c.index k : ℕ) < m := fun h => by
      have := (c.index_lt_iff k m).mp h
      omega
    omega

/-- The block-coordinate equivalence embeds the indicated position of the indicated block. -/
@[simp]
theorem blocksFinEquiv_apply (c : Composition n)
    (x : Σ i : Fin c.length, Fin (c.blocksFun i)) :
    c.blocksFinEquiv x = c.embedding x.1 x.2 := (rfl)

end Composition
