/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Logarithmic order bounds for products of general linear groups

Counting all matrix tuples bounds the logarithmic order by the common rank squared times the
logarithm of the product of the coefficient cardinalities.
-/

public section

open scoped BigOperators MatrixGroups

namespace TauCeti

/-- The logarithm of the order of a product of general linear groups is bounded by the square
of the common matrix size times the logarithm of the product of the coefficient cardinalities. -/
theorem log_natCard_pi_GL_le {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (R : ι → Type*) [∀ i, Semiring (R i)] [∀ i, Finite (R i)] :
    Real.log (Nat.card (∀ i, GL n (R i))) ≤
      (Nat.card n : ℝ) ^ 2 * Real.log (∏ i, (Nat.card (R i) : ℝ)) := by
  have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.card_pos (α := ∀ i, GL n (R i))))
    (Nat.cast_le.mpr (natCard_pi_GL_le (n := n) R))
  simpa only [Nat.cast_pow, Nat.cast_prod, Real.log_pow] using h

end TauCeti
