/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.ColZero

/-!
# A one-sided matrix ideal

`Matrix.colZero` is the left `Ideal` of matrices vanishing in a fixed column.
`Matrix.not_isTwoSided_colZero` shows that over a nontrivial semiring this ideal is
not two-sided if there is another column. In particular,
`TauCeti.complex_not_isTwoSided_colZero` gives a one-sided ideal in the algebra of
two-by-two complex matrices.
-/

public section

namespace TauCeti

/-- The unit `E₀₁` has zero first column, but `E₀₁ * E₁₀` does not. -/
theorem complex_single_mem_colZero_and_mul_notMem :
    Matrix.single 0 1 (1 : ℂ) ∈ Matrix.colZero (0 : Fin 2) ∧
      Matrix.single 0 1 (1 : ℂ) * Matrix.single 1 0 1 ∉ Matrix.colZero (0 : Fin 2) :=
  Matrix.single_mem_colZero_and_mul_notMem (k := 1) (by decide) 0

/-- The first-column-zero left ideal of complex two-by-two matrices is not two-sided. -/
theorem complex_not_isTwoSided_colZero : ¬ (Matrix.colZero (R := ℂ) (0 : Fin 2)).IsTwoSided :=
  Matrix.not_isTwoSided_colZero (k := 1) (by decide)

end TauCeti
