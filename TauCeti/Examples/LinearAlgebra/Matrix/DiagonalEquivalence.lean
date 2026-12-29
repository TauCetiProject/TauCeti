/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Diagonal.Equivalence

/-!
# Two matrices with the same zero entries that are not diagonally equivalent

The matrices `!![1, 1; 1, 2]` and `!![1, 1; 1, 3]` over `ℚ` have no zero entries. The closed walk
through all four entries has the products `2` and `3`, so by `Matrix.exists_units_mul_mul_inv_iff`
no invertible diagonal matrices `G` and `H` carry one to the other by `A ↦ G * A * H⁻¹`. The
condition on closed walks in that criterion can therefore not be omitted.
-/

public section

open Finset Matrix

namespace TauCeti.Examples.DiagonalEquivalence

/-- The matrices `!![1, 1; 1, 2]` and `!![1, 1; 1, 3]` over `ℚ`, which have the same zero entries,
are not related by invertible diagonal matrices. -/
theorem not_exists_units_mul_mul_inv :
    ¬∃ g h : Fin 2 → ℚˣ, ∀ i j,
      (!![1, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℚ) i j =
        g i * (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) i j * ↑(h j)⁻¹ := by
  intro H
  -- The closed walk visits the rows `1, 0, 1` and the columns `1, 0`.
  have h := (exists_units_mul_mul_inv_iff.mp H).2 2 (fun k ↦ if k = 1 then 0 else 1)
    (fun k ↦ if k = 0 then 1 else 0) rfl fun k hk ↦ by interval_cases k <;> simp
  simp [prod_range_succ] at h

end TauCeti.Examples.DiagonalEquivalence
