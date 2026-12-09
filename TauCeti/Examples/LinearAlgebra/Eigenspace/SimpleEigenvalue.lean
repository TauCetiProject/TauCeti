/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.LinearAlgebra.Eigenspace.SimpleEigenvalue

/-!
# Left and right eigenvectors of a simple eigenvalue: examples

These examples test the hypotheses of `Matrix.dotProduct_ne_zero_of_rootMultiplicity_eq_one`.
-/

open Matrix

-- Simplicity is needed: for the Jordan block `!![0, 1; 0, 0]`, the eigenvalue `0` is a double
-- root of the characteristic polynomial, `x = ![1, 0]` is a right eigenvector, `w = ![0, 1]` is
-- a left eigenvector, and `w ⬝ᵥ x = 0`.
example {K : Type*} [Field K] :
    !![(0 : K), 1; 0, 0] *ᵥ ![1, 0] = (0 : K) • ![1, 0] ∧
      ![(0 : K), 1] ᵥ* !![(0 : K), 1; 0, 0] = (0 : K) • ![0, 1] ∧
      ![(0 : K), 1] ⬝ᵥ ![1, 0] = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]

-- The same data and `dotProduct_ne_zero_of_rootMultiplicity_eq_one` show that `0` is not a
-- simple root of the characteristic polynomial of the Jordan block.
example {K : Type*} [Field K] : (!![(0 : K), 1; 0, 0]).charpoly.rootMultiplicity 0 ≠ 1 := by
  intro h
  refine dotProduct_ne_zero_of_rootMultiplicity_eq_one h (x := ![1, 0]) (w := ![0, 1]) ?_ ?_ ?_
    ?_ ?_
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp
  · ext i
    fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  · simp
  · simp [dotProduct, Fin.sum_univ_two]
