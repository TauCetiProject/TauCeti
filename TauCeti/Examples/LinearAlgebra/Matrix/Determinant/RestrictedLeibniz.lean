/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Determinant.RestrictedLeibniz
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Checks: a restricted Leibniz sum of a `3 × 3` matrix

For `A = !![1, 2, 0; 0, 1, 3; 4, 0, 1]`, of determinant `25`, prescribe the entries at the rows
`0, 2` and the columns `1, 0`. The only permutation through them is the 3-cycle `0 ↦ 1 ↦ 2 ↦ 0`, of
sign `1`, so the restricted Leibniz sum is the remaining entry `A 1 2 = 3`. Prescribing the columns
`0, 1` at the rows `0, 2` instead leaves the transposition of `1` and `2`, and the sum is `-3`.
-/

public section

namespace TauCeti.Examples.RestrictedLeibnizChecks

/-- The matrix of the checks. -/
abbrev checkMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 0; 0, 1, 3; 4, 0, 1]

example : checkMatrix.det = 25 := by decide

example : checkMatrix.restrictedLeibnizSum ![0, 2] ![1, 0] = 3 := by
  rw [Matrix.restrictedLeibnizSum_of_injective _ (by decide)]
  decide

example : checkMatrix.restrictedLeibnizSum ![0, 2] ![0, 1] = -3 := by
  rw [Matrix.restrictedLeibnizSum_of_injective _ (by decide)]
  decide

end TauCeti.Examples.RestrictedLeibnizChecks
