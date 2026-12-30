/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.RepresentationTheory.Species.DivisionAlgebra
import Mathlib.Tactic.FinCases

/-!
# The real–complex species

For the arrow from the reals to the complex numbers the Cartan matrix is of type
`B₂` in Mathlib's convention. Its source is the real vertex, so the first row
contains the right rank two. The two vertex vectors have different Tits values.

## Reference

V. Dlab and C. M. Ringel, *Real subspaces of a quaternion vector space*, §1, p. 1228.
-/

public section

namespace TauCeti.FieldSpecies

/-- In source–target order the matrix has off-diagonal entries `-2` and `-1`. -/
theorem cartanMatrix_realComplex :
    (ofDivisionAlgebra ℝ ℂ).cartanMatrix.submatrix finTwoEquiv finTwoEquiv = CartanMatrix.B 2 := by
  simp [cartanMatrix_ofDivisionAlgebra, CartanMatrix.B_two]

/-- The vertex weights of the real–complex species in the same order. -/
theorem vertexWeights_realComplex :
    (fun i ↦ Module.finrank ℝ ((ofDivisionAlgebra ℝ ℂ).D (finTwoEquiv i))) = ![1, 2] := by
  funext i
  rw [finrank_D_ofDivisionAlgebra]
  fin_cases i <;> simp [finTwoEquiv]

/-- The real Tits form of the real–complex species. -/
theorem titsForm_realComplex (x : Bool → ℝ) :
    (ofDivisionAlgebra ℝ ℂ).titsForm x =
      x false ^ 2 + 2 * x true ^ 2 - 2 * x false * x true := by
  rw [titsForm_ofDivisionAlgebra]
  simp

end TauCeti.FieldSpecies
