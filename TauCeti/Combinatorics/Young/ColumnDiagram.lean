/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BetaNumbers.Free
public import TauCeti.Combinatorics.Young.OfColCounts

/-!
# Young diagrams from column multiplicities

For `n : ℕ` and `κ : ℕ → ℕ`, the **column diagram** `YoungDiagram.columnDiagram n κ` has `κ h`
columns of height `h` for `0 < h < n`: its row `p` has length `∑_{p<h<n} κ h`. Conversely, the
**column multiplicities** of a Young diagram `ν` are
`ν.columnMultiplicity h = ν.rowLen (h - 1) - ν.rowLen h`, for `h > 0` the number of columns of
height `h`. The two constructions are inverse to each other on the diagrams with fewer than `n` rows
(`YoungDiagram.columnMultiplicity_columnDiagram`, `YoungDiagram.columnDiagram_columnMultiplicity`).
A diagram with at most `n` rows is the column diagram of its column multiplicities with
`ν.rowLen (n - 1)` full columns of height `n` prepended
(`YoungDiagram.rowLen_eq_rowLen_columnDiagram_add`). The shifted entries
`-∑_{j < h < n} (columnMultiplicity ν h + 1)` of a free diagram have no small relations
(`YoungDiagram.IsFree.hasNoSmallRelations_neg_sum_Ioo_columnMultiplicity`): up to a common shift
they are the negatives of the beta numbers of `ν`.

## Main definitions

* `YoungDiagram.columnDiagram n κ`: the diagram with `κ h` columns of height `h`, `0 < h < n`.
* `YoungDiagram.columnMultiplicity ν h`: the number of columns of height `h` of `ν`, for `h > 0`.

## Main results

* `YoungDiagram.rowLen_columnDiagram`: the rows of the column diagram.
* `YoungDiagram.ofColCounts_eq_columnDiagram`: `ofColCounts n c` coincides with
  `columnDiagram n c`.
* `YoungDiagram.card_filter_colLen_eq_columnMultiplicity`: the column multiplicities count the
  columns of a given height.
* `YoungDiagram.sum_Ioo_columnMultiplicity_add`,
  `YoungDiagram.rowLen_eq_rowLen_columnDiagram_add`: the rows of `ν` from its column multiplicities.
* `YoungDiagram.columnMultiplicity_columnDiagram`,
  `YoungDiagram.columnDiagram_columnMultiplicity`: the two constructions are mutually inverse.
* `YoungDiagram.IsFree.hasNoSmallRelations_neg_sum_Ioo_columnMultiplicity`: freeness in terms
  of the column multiplicities.

## Attribution

The column multiplicities and the freeness statement are adapted from the construction of the
weights of the seeds in `New.GaloisRep.exists_rep_of_free_weight`, in
`src/Lib/GaloisRep/Main/SplitCase.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from grh-lean).
-/

public section

open Finset

namespace YoungDiagram

/-- The **column diagram** with `κ h` columns of height `h` for `0 < h < n`: its row `p` has
length `∑_{p<h<n} κ h`. -/
def columnDiagram (n : ℕ) (κ : ℕ → ℕ) : YoungDiagram :=
  ofRowLensFin (fun p : Fin n ↦ ∑ h ∈ Ioo (p : ℕ) n, κ h) fun _ _ hpq ↦
    sum_le_sum_of_subset (Ioo_subset_Ioo_left hpq)

/-- The row `p` of the column diagram has length `∑_{p<h<n} κ h`, which is `0` for `p ≥ n`. -/
@[simp]
theorem rowLen_columnDiagram (n : ℕ) (κ : ℕ → ℕ) (p : ℕ) :
    (columnDiagram n κ).rowLen p = ∑ h ∈ Ioo p n, κ h :=
  rowLen_ofRowLensFin_of_eq_zero_of_le (g := fun p ↦ ∑ h ∈ Ioo p n, κ h) _
    (fun _ hi ↦ by rw [Ioo_eq_empty_of_le hi, sum_empty]) p

/-- The column diagram has at most `n` rows. -/
theorem colLen_zero_columnDiagram_le (n : ℕ) (κ : ℕ → ℕ) : (columnDiagram n κ).colLen 0 ≤ n :=
  colLen_zero_ofRowLensFin_le _ _

/-- The Young diagram `ofColCounts n c` coincides with `columnDiagram n c`. -/
theorem ofColCounts_eq_columnDiagram (n : ℕ) (c : ℕ → ℕ) :
    ofColCounts n c = columnDiagram n c :=
  rowLen_injective (funext fun i ↦ by rw [rowLen_ofColCounts, rowLen_columnDiagram])

/-- The **column multiplicities** `h ↦ ν.rowLen (h - 1) - ν.rowLen h` of a Young diagram: for
`h > 0`, the number of columns of height `h`. -/
def columnMultiplicity (ν : YoungDiagram) (h : ℕ) : ℕ := ν.rowLen (h - 1) - ν.rowLen h

/-- The column multiplicities are the differences of consecutive row lengths. -/
theorem columnMultiplicity_def (ν : YoungDiagram) (h : ℕ) :
    ν.columnMultiplicity h = ν.rowLen (h - 1) - ν.rowLen h :=
  (rfl)

/-- For `h > 0`, a Young diagram `ν` has `ν.columnMultiplicity h` columns of height `h`. -/
theorem card_filter_colLen_eq_columnMultiplicity (ν : YoungDiagram) {h : ℕ} (hh : 0 < h) :
    #{j : Fin (ν.rowLen 0) | ν.colLen j = h} = ν.columnMultiplicity h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hh
  rw [card_filter_colLen_eq_rowLen_sub, columnMultiplicity_def, Nat.add_sub_cancel]

/-- The column diagram `columnDiagram n κ` has `κ h` columns of height `h`, for `0 < h < n`. -/
@[simp]
theorem columnMultiplicity_columnDiagram {n h : ℕ} (κ : ℕ → ℕ) (h_pos : 0 < h) (hn : h < n) :
    (columnDiagram n κ).columnMultiplicity h = κ h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 h_pos
  have hI : Ioo m n = insert (m + 1) (Ioo (m + 1) n) := by
    rw [← Ico_add_one_left_eq_Ioo, insert_left_Ioo hn]
  rw [columnMultiplicity_def, rowLen_columnDiagram, rowLen_columnDiagram, Nat.add_sub_cancel, hI,
    sum_insert left_notMem_Ioo, Nat.add_sub_cancel]

/-- The rows of a diagram from its column multiplicities: for `i < n`,
`∑_{i<h<n} columnMultiplicity ν h + ν.rowLen (n - 1) = ν.rowLen i`. -/
theorem sum_Ioo_columnMultiplicity_add (ν : YoungDiagram) {i n : ℕ} (hi : i < n) :
    ∑ h ∈ Ioo i n, ν.columnMultiplicity h + ν.rowLen (n - 1) = ν.rowLen i := by
  induction n, hi using Nat.le_induction with
  | base => simp
  | succ m him ih =>
    have hle := ν.rowLen_anti (m - 1) m (Nat.sub_le m 1)
    rw [Ioo_add_one_right_eq_Ioc, ← sum_Ioo_add_eq_sum_Ioc him, Nat.add_sub_cancel,
      columnMultiplicity_def, ← ih]
    omega

/-- A diagram with at most `n` rows has the rows of the column diagram of its column multiplicities,
lengthened by its number `ν.rowLen (n - 1)` of full columns. -/
theorem rowLen_eq_rowLen_columnDiagram_add (ν : YoungDiagram) {n i : ℕ} (hi : i < n) :
    ν.rowLen i = (columnDiagram n ν.columnMultiplicity).rowLen i + ν.rowLen (n - 1) := by
  rw [rowLen_columnDiagram, sum_Ioo_columnMultiplicity_add ν hi]

/-- A diagram whose rows from `n - 1` on are empty is the column diagram of its column
multiplicities. -/
@[simp]
theorem columnDiagram_columnMultiplicity {ν : YoungDiagram} {n : ℕ} (hν : ν.rowLen (n - 1) = 0) :
    columnDiagram n ν.columnMultiplicity = ν := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rcases lt_or_ge i n with hi | hi
  · rw [rowLen_eq_rowLen_columnDiagram_add ν hi, hν, add_zero]
  · rw [rowLen_columnDiagram, Ioo_eq_empty_of_le hi, sum_empty]
    exact (Nat.eq_zero_of_le_zero (hν ▸ ν.rowLen_anti _ _ ((Nat.sub_le n 1).trans hi))).symm

/-- **Freeness in column multiplicities.** If `ν` is free up to `B` relative to `n`, then the
shifted entries `-∑_{j < h < n} (columnMultiplicity ν h + 1)`, `j < n`, have no small
relations up to `B`. -/
theorem IsFree.hasNoSmallRelations_neg_sum_Ioo_columnMultiplicity {ν : YoungDiagram} {B n : ℕ}
    (hν : ν.IsFree B n) :
    TauCeti.HasNoSmallRelations B fun j : Fin n ↦
      -((∑ h ∈ Ioo (j : ℕ) n, (ν.columnMultiplicity h + 1) : ℕ) : ℤ) := by
  have h (j : Fin n) : ((∑ h ∈ Ioo (j : ℕ) n, (ν.columnMultiplicity h + 1) : ℕ) : ℤ) =
      (ν.betaNumber n j : ℤ) + -(ν.rowLen (n - 1) : ℤ) := by
    have hs := sum_Ioo_columnMultiplicity_add ν j.is_lt
    rw [sum_add_distrib, sum_const, Nat.card_Ioo, smul_eq_mul, mul_one, betaNumber_def]
    omega
  convert (TauCeti.hasNoSmallRelations_const_add_mul_iff (ν.rowLen (n - 1) : ℤ)
    (neg_ne_zero.2 one_ne_zero)).2 hν.hasNoSmallRelations using 2 with j
  rw [h]
  omega

end YoungDiagram
