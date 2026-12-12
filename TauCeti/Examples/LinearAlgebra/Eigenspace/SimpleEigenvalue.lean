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

-- Simplicity is needed: for the Jordan block `!![0, 1; 0, 0]`, `x = ![1, 0]` is a right
-- eigenvector and `w = ![0, 1]` is a left eigenvector for the eigenvalue `0`, and `w ⬝ᵥ x = 0`.
-- With `dotProduct_ne_zero_of_rootMultiplicity_eq_one`, these data show that `0` is not a simple
-- root of the characteristic polynomial.
example {K : Type*} [Field K] :
    ![(0 : K), 1] ⬝ᵥ ![1, 0] = 0 ∧
      (!![(0 : K), 1; 0, 0]).charpoly.rootMultiplicity 0 ≠ 1 := by
  have hx : !![(0 : K), 1; 0, 0] *ᵥ ![1, 0] = (0 : K) • ![1, 0] := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hw : ![(0 : K), 1] ᵥ* !![(0 : K), 1; 0, 0] = (0 : K) • ![0, 1] := by
    ext i
    fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  have hwx : ![(0 : K), 1] ⬝ᵥ ![1, 0] = 0 := by simp [dotProduct, Fin.sum_univ_two]
  exact ⟨hwx, fun h ↦
    dotProduct_ne_zero_of_rootMultiplicity_eq_one h hx (by simp) hw (by simp) hwx⟩
