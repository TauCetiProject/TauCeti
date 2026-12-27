/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite and zero rank in `ℕ∞` of a matrix

Over a semiring with the strong rank condition, a matrix with a finite column index type or a
finite row index type has finite rank in `ℕ∞`. These facts follow from the Mathlib bounds
`Matrix.eRank_le_card_width` and `Matrix.eRank_le_card_height`. Over a domain, only the zero matrix
has rank zero in `ℕ∞`, for index types of any size; for the rank in `ℕ`, this holds among the
matrices of finite rank in `ℕ∞`.

## Main statements

* `Matrix.eRank_ne_top_of_finite_width`: `A.eRank ≠ ⊤` when the column index type is finite.
* `Matrix.eRank_ne_top_of_finite_height`: `A.eRank ≠ ⊤` when the row index type is finite.
* `Matrix.eRank_eq_zero_iff`: over a domain, `A.eRank = 0` exactly when `A = 0`.
* `Matrix.rank_eq_zero_iff_of_eRank_ne_top`: over a domain, if `A.eRank ≠ ⊤`, then `A.rank = 0`
  exactly when `A = 0`.
-/

public section

namespace Matrix

variable {m n R : Type*}

section StrongRankCondition

variable [Semiring R] [StrongRankCondition R]

/-- A matrix with a finite column index type has finite rank in `ℕ∞`. -/
theorem eRank_ne_top_of_finite_width [Finite n] (A : Matrix m n R) : A.eRank ≠ ⊤ :=
  ((eRank_le_card_width A).trans_lt ENat.card_lt_top_of_finite).ne

/-- A matrix with a finite row index type has finite rank in `ℕ∞`. -/
theorem eRank_ne_top_of_finite_height [Finite m] (A : Matrix m n R) : A.eRank ≠ ⊤ :=
  ((eRank_le_card_height A).trans_lt ENat.card_lt_top_of_finite).ne

end StrongRankCondition

/-- Over a domain, a matrix has rank zero in `ℕ∞` exactly when it is zero, for index types of any
size. -/
@[simp]
theorem eRank_eq_zero_iff [Ring R] [IsDomain R] {A : Matrix m n R} : A.eRank = 0 ↔ A = 0 := by
  -- `eRank` is `toENat` of `cRank`, the rank of the span of the columns (definition of `cRank`).
  rw [← toENat_cRank, Cardinal.toENat_eq_zero, cRank, rank_zero_iff,
    Submodule.subsingleton_iff_eq_bot, Submodule.span_eq_bot, Set.forall_mem_range]
  exact ⟨ext_col, by rintro rfl _; simp⟩

/-- Over a domain, a matrix of finite rank in `ℕ∞` has rank zero in `ℕ` exactly when it is zero. The
finiteness holds when there are finitely many columns (`Matrix.eRank_ne_top_of_finite_width`) or
finitely many rows (`Matrix.eRank_ne_top_of_finite_height`). -/
theorem rank_eq_zero_iff_of_eRank_ne_top [Ring R] [IsDomain R] {A : Matrix m n R}
    (hA : A.eRank ≠ ⊤) : A.rank = 0 ↔ A = 0 := by
  rw [← eRank_toNat_eq_rank, ENat.toNat_eq_zero, or_iff_left hA, eRank_eq_zero_iff]

end Matrix
