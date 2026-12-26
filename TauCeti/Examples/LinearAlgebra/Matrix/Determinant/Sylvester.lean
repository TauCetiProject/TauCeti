/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Determinant.Sylvester

/-!
# The empty border in Sylvester's determinant identity

Over a nontrivial commutative ring, the one-by-one matrix with entry two shows
why `Matrix.det_borderedMinors` needs a nonempty trailing index type. With an empty
border the determinant of the bordered minors is one. Since `0 - 1 = 0` in the natural
numbers, the right-hand side of Sylvester's formula is two.

## References

For the identity, see R. A. Brualdi and H. Schneider, *Determinantal identities*
(1983), (7)–(8).
-/

public section

open Matrix

namespace TauCeti.SchurComplementExamples

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- With an empty trailing block, Sylvester's identity would equate one with two. -/
theorem det_borderedMinors_ne_of_isEmpty :
    let +zeta M := fromBlocks (2 : Matrix Unit Unit R) 0 0 (0 : Matrix Empty Empty R)
    M.borderedMinors.det = 1 ∧ M.toBlocks₁₁.det ^ (Fintype.card Empty - 1) * M.det = 2 ∧
      M.borderedMinors.det ≠ M.toBlocks₁₁.det ^ (Fintype.card Empty - 1) * M.det := by
  simp [one_add_one_eq_two.symm]

end TauCeti.SchurComplementExamples
