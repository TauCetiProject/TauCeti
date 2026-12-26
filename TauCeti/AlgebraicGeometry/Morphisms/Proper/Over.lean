/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Proper objects of the cartesian monoidal category `Over S`

The objects of `Over S` that are proper over `S` are closed under the cartesian monoidal
structure: the product `X ⊗ Y` of two proper `S`-schemes is proper over `S`. These instances make
the domains of the structure maps of a monoid object of `Over S`, and of its axioms, available
where properness over `S` is required.

## Main declarations

* `TauCeti.AlgebraicGeometry.isProper_tensorObj_hom`: products of proper `S`-schemes are proper.

The instance that the unit is proper, `TauCeti.AlgebraicGeometry.isProper_tensorUnit_hom`, lives in
`TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {S : Scheme.{u}}

/-- The product in `Over S` of two proper `S`-schemes is proper over `S`. -/
instance isProper_tensorObj_hom (X Y : Over S) [IsProper X.hom] [IsProper Y.hom] :
    IsProper (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

end TauCeti.AlgebraicGeometry
