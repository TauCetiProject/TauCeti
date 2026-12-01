/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sum
public import TauCeti.Combinatorics.Young.Diagram

/-!
# Sums of Young diagrams

Let `μ`, `μ'` and `ν` be Young diagrams whose rows add up, `ν.rowLen i = μ.rowLen i + μ'.rowLen i`
for every `i`: `ν` is the sum `μ + μ'` of the two partitions. Its columns are the columns of `μ`
and the columns of `μ'` together, sorted by height. This file records that matching in the form
used to split a product over the columns of `ν`: there is a bijection from the columns of `μ` and
those of `μ'` to the columns of `ν` that keeps the height of every column
(`YoungDiagram.exists_equiv_colLen_of_rowLen_eq_add`).

The bijection comes from counting: a Young diagram has `μ.rowLen m - μ.rowLen (m + 1)` columns of
height `m + 1` (`YoungDiagram.card_filter_colLen_eq_add_one`), namely the columns from
`μ.rowLen (m + 1)` to `μ.rowLen m`, and this number is additive in the rows.

## Main results

* `YoungDiagram.le_of_rowLen_eq_add_left`, `YoungDiagram.le_of_rowLen_eq_add_right`: both summands
  are contained in the sum.
* `YoungDiagram.card_filter_colLen_eq_add_one`: the number of columns of a given height.
* `YoungDiagram.exists_equiv_colLen_of_rowLen_eq_add`: the columns of the sum are the columns of
  the summands.
-/

public section

open Finset

namespace YoungDiagram

variable {μ μ' ν : YoungDiagram}

/-- If the rows of `ν` are those of `μ` and `μ'` added up, `μ` is contained in `ν`. -/
theorem le_of_rowLen_eq_add_left (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) : μ ≤ ν :=
  le_of_forall_rowLen_le fun i => (h i).symm ▸ Nat.le_add_right _ _

/-- If the rows of `ν` are those of `μ` and `μ'` added up, `μ'` is contained in `ν`. -/
theorem le_of_rowLen_eq_add_right (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) : μ' ≤ ν :=
  le_of_forall_rowLen_le fun i => (h i).symm ▸ Nat.le_add_left _ _

/-- Every column of a Young diagram has positive height. -/
theorem card_filter_colLen_eq_zero (μ : YoungDiagram) :
    #{j : Fin (μ.rowLen 0) | μ.colLen j = 0} = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ => ?_)
  have h0 : (0, (j : ℕ)) ∈ μ := mem_iff_lt_rowLen.mpr j.isLt
  rw [mem_iff_lt_colLen] at h0
  omega

/-- **The columns of a given height.** The columns of height `m + 1` of a Young diagram `μ` are
the columns from `μ.rowLen (m + 1)` to `μ.rowLen m`, so there are
`μ.rowLen m - μ.rowLen (m + 1)` of them. -/
theorem card_filter_colLen_eq_add_one (μ : YoungDiagram) (m : ℕ) :
    #{j : Fin (μ.rowLen 0) | μ.colLen j = m + 1} = μ.rowLen m - μ.rowLen (m + 1) := by
  -- the columns of height `m + 1` are the columns from `μ.rowLen (m + 1)` to `μ.rowLen m`
  rw [← card_map Fin.valEmbedding, ← Nat.card_Ico]
  congr 1
  ext c
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have h1 : (m, (j : ℕ)) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
    have h2 : (m + 1, (j : ℕ)) ∉ μ := fun h => by rw [mem_iff_lt_colLen] at h; omega
    rw [mem_iff_lt_rowLen] at h1 h2
    exact ⟨not_lt.mp h2, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨c, h2.trans_le (μ.rowLen_anti 0 m (Nat.zero_le m))⟩, ?_, rfl⟩
    have h1' : (m + 1, c) ∉ μ := fun h => by rw [mem_iff_lt_rowLen] at h; omega
    have h2' : (m, c) ∈ μ := mem_iff_lt_rowLen.mpr h2
    rw [mem_iff_lt_colLen] at h1' h2'
    change μ.colLen c = m + 1
    omega

/-- **The columns of a sum of Young diagrams.** If the rows of `ν` are those of `μ` and `μ'` added
up, there is a bijection from the columns of `μ` and the columns of `μ'` to the columns of `ν`
keeping the height of every column. -/
theorem exists_equiv_colLen_of_rowLen_eq_add (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) :
    ∃ e : Fin (μ.rowLen 0) ⊕ Fin (μ'.rowLen 0) ≃ Fin (ν.rowLen 0),
      (∀ j, ν.colLen (e (.inl j)) = μ.colLen j) ∧ ∀ j, ν.colLen (e (.inr j)) = μ'.colLen j := by
  classical
  -- the columns of every height `k` of `ν` are as many as those of `μ` and `μ'` together
  have hcard : ∀ k, Fintype.card {j : Fin (μ.rowLen 0) // μ.colLen j = k} +
      Fintype.card {j : Fin (μ'.rowLen 0) // μ'.colLen j = k} =
      Fintype.card {c : Fin (ν.rowLen 0) // ν.colLen c = k} := fun k => by
    rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
    rcases k with _ | m
    · simp only [card_filter_colLen_eq_zero]
    · rw [card_filter_colLen_eq_add_one, card_filter_colLen_eq_add_one,
        card_filter_colLen_eq_add_one, h, h]
      have := μ.rowLen_anti m (m + 1) (Nat.le_succ m)
      have := μ'.rowLen_anti m (m + 1) (Nat.le_succ m)
      omega
  -- glue equivalences of the fibres of the heights
  let f : Fin (μ.rowLen 0) ⊕ Fin (μ'.rowLen 0) → ℕ :=
    Sum.elim (fun j => μ.colLen j) (fun j => μ'.colLen j)
  let g : Fin (ν.rowLen 0) → ℕ := fun c => ν.colLen c
  let E : ∀ k, {x // f x = k} ≃ {c // g c = k} := fun k =>
    Equiv.subtypeSum.trans (Fintype.equivOfCardEq ((Fintype.card_sum ..).trans (hcard k)))
  exact ⟨Equiv.ofFiberEquiv E, fun j => Equiv.ofFiberEquiv_map E (Sum.inl j),
    fun j => Equiv.ofFiberEquiv_map E (Sum.inr j)⟩

end YoungDiagram
