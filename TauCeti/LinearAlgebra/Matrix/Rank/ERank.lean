/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite rank in `ℕ∞` of a matrix

Over a semiring with the strong rank condition, a matrix with a finite column index type or a
finite row index type has finite rank in `ℕ∞`. These facts follow from the Mathlib bounds
`Matrix.eRank_le_card_width` and `Matrix.eRank_le_card_height`.

## Main statements

* `Matrix.eRank_ne_top_of_finite_width`: `A.eRank ≠ ⊤` when the column index type is finite.
* `Matrix.eRank_ne_top_of_finite_height`: `A.eRank ≠ ⊤` when the row index type is finite.
-/

public section

namespace Matrix

variable {m n R : Type*} [Semiring R] [StrongRankCondition R]

/-- A matrix with a finite column index type has finite rank in `ℕ∞`. -/
theorem eRank_ne_top_of_finite_width [Finite n] (A : Matrix m n R) : A.eRank ≠ ⊤ :=
  ((eRank_le_card_width A).trans_lt ENat.card_lt_top_of_finite).ne

/-- A matrix with a finite row index type has finite rank in `ℕ∞`. -/
theorem eRank_ne_top_of_finite_height [Finite m] (A : Matrix m n R) : A.eRank ≠ ⊤ :=
  ((eRank_le_card_height A).trans_lt ENat.card_lt_top_of_finite).ne

end Matrix
