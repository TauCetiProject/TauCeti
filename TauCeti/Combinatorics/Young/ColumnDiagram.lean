/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BetaNumbers.Free

/-!
# Young diagrams from column multiplicities

For `n : ℕ` and `κ : ℕ → ℕ`, the **column diagram** `YoungDiagram.columnDiagram n κ` has `κ h`
columns of height `h` for `0 < h < n`: its row `p < n` has length `∑_{p<h<n} κ h`. Conversely, the
**column multiplicities** of a Young diagram `ν` are `ν.stripCol h = ν.rowLen (h - 1) - ν.rowLen h`.
A diagram with at most `n` rows is the column diagram of its column multiplicities with
`ν.rowLen (n - 1)` full columns of height `n` prepended
(`YoungDiagram.rowLen_eq_rowLen_columnDiagram_add`). The shifted entries
`-∑_{j < h < n} (stripCol ν h + 1)` of a free diagram have no small relations
(`YoungDiagram.IsFree.hasNoSmallRelations_neg_sum_Ioo_stripCol`): up to a common shift they are the
beta numbers of `ν`.

## Main definitions

* `YoungDiagram.columnDiagram n κ`: the diagram with `κ h` columns of height `h`, `0 < h < n`.
* `YoungDiagram.stripCol ν h`: the number of columns of height `h` of `ν`, for `h > 0`.

## Main results

* `YoungDiagram.rowLen_columnDiagram`: the rows of the column diagram.
* `YoungDiagram.sum_Ioo_stripCol_add`, `YoungDiagram.rowLen_eq_rowLen_columnDiagram_add`: the rows
  of `ν` from its column multiplicities.
* `YoungDiagram.IsFree.hasNoSmallRelations_neg_sum_Ioo_stripCol`: freeness in terms of the column
  multiplicities.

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

/-- The sums `∑_{p<h<n} κ h` decrease in `p`. -/
theorem antitone_sum_Ioo (n : ℕ) (κ : ℕ → ℕ) :
    Antitone fun p : Fin n ↦ ∑ h ∈ Ioo (p : ℕ) n, κ h := fun _ _ hpq ↦
  sum_le_sum_of_subset (Ioo_subset_Ioo_left hpq)

/-- The **column diagram** with `κ h` columns of height `h` for `0 < h < n`: its row `p < n` has
length `∑_{p<h<n} κ h`. -/
def columnDiagram (n : ℕ) (κ : ℕ → ℕ) : YoungDiagram :=
  ofRowLensFin _ (antitone_sum_Ioo n κ)

/-- The row `p < n` of the column diagram has length `∑_{p<h<n} κ h`. -/
theorem rowLen_columnDiagram (n : ℕ) (κ : ℕ → ℕ) (p : Fin n) :
    (columnDiagram n κ).rowLen p = ∑ h ∈ Ioo (p : ℕ) n, κ h := by
  rw [columnDiagram, rowLen_ofRowLensFin]

/-- The column diagram has at most `n` rows. -/
theorem colLen_zero_columnDiagram_le (n : ℕ) (κ : ℕ → ℕ) : (columnDiagram n κ).colLen 0 ≤ n :=
  colLen_zero_ofRowLensFin_le _ _

/-- The **column multiplicities** `h ↦ ν.rowLen (h - 1) - ν.rowLen h` of a Young diagram: for
`h > 0`, the number of columns of height `h`. -/
def stripCol (ν : YoungDiagram) (h : ℕ) : ℕ := ν.rowLen (h - 1) - ν.rowLen h

/-- The rows of a diagram from its column multiplicities: for `i < n`,
`∑_{i<h<n} stripCol ν h + ν.rowLen (n - 1) = ν.rowLen i`. -/
theorem sum_Ioo_stripCol_add (ν : YoungDiagram) {i n : ℕ} (hi : i < n) :
    ∑ h ∈ Ioo i n, ν.stripCol h + ν.rowLen (n - 1) = ν.rowLen i := by
  induction n, hi using Nat.le_induction with
  | base => simp
  | succ m him ih =>
    have hI : Ioo i (m + 1) = insert m (Ioo i m) := by
      ext x
      simp only [mem_Ioo, mem_insert]
      omega
    rw [hI, sum_insert (by simp), Nat.add_sub_cancel]
    have hle := ν.rowLen_anti (m - 1) m (Nat.sub_le m 1)
    rw [stripCol, ← ih]
    omega

/-- A diagram with at most `n` rows has the rows of the column diagram of its column multiplicities,
lengthened by its number `ν.rowLen (n - 1)` of full columns. -/
theorem rowLen_eq_rowLen_columnDiagram_add (ν : YoungDiagram) {n i : ℕ} (hi : i < n) :
    ν.rowLen i = (columnDiagram n ν.stripCol).rowLen i + ν.rowLen (n - 1) := by
  rw [rowLen_columnDiagram n ν.stripCol ⟨i, hi⟩, sum_Ioo_stripCol_add ν hi]

/-- **Freeness in column multiplicities.** If `ν` is free up to `B` relative to `n`, then the
shifted entries `-∑_{j < h < n} (stripCol ν h + 1)`, `j < n`, have no small relations up to `B`. -/
theorem IsFree.hasNoSmallRelations_neg_sum_Ioo_stripCol {ν : YoungDiagram} {B n : ℕ}
    (hν : ν.IsFree B n) :
    TauCeti.HasNoSmallRelations B fun j : Fin n ↦
      -((∑ h ∈ Ioo (j : ℕ) n, (ν.stripCol h + 1) : ℕ) : ℤ) := by
  have h (j : Fin n) : ((∑ h ∈ Ioo (j : ℕ) n, (ν.stripCol h + 1) : ℕ) : ℤ) =
      (ν.betaNumber n j : ℤ) + -(ν.rowLen (n - 1) : ℤ) := by
    have hs := sum_Ioo_stripCol_add ν j.is_lt
    rw [sum_add_distrib, sum_const, Nat.card_Ioo, smul_eq_mul, mul_one, betaNumber_def]
    omega
  simp only [h, neg_add_rev, neg_neg]
  convert (TauCeti.hasNoSmallRelations_add_const_iff (e := -fun j : Fin n ↦
    (ν.betaNumber n j : ℤ)) (ν.rowLen (n - 1) : ℤ)).2
    (TauCeti.hasNoSmallRelations_neg_iff.2 hν.hasNoSmallRelations) using 2 with j
  simp [add_comm]

end YoungDiagram
