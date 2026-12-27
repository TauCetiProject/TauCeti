/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AlgebraTower

/-!
# The inverse of two in a complex algebra

The algebra map transports the inverse of two from the complex scalars. Open
`scoped TauCeti.ComplexAlgebra` for the resulting `Invertible (2 : A)` instance.
For any choice of that instance, `⅟(2 : A)` is the image of `2⁻¹`, by `TauCeti.map_inv_ofNat`.
-/

public section

namespace TauCeti.ComplexAlgebra

/-- The inverse of two in a complex algebra, transported from the scalar inverse. -/
noncomputable scoped instance invertibleTwoOfAlgebraComplex
    (A : Type*) [Semiring A] [Algebra ℂ A] : Invertible (2 : A) :=
  IsScalarTower.invertibleAlgebraCoeNat ℂ A 2

end TauCeti.ComplexAlgebra
