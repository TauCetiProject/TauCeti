/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Flat objects of the cartesian monoidal category `Over S`

The objects of `Over S` that are flat over `S` are closed under the cartesian monoidal structure:
the product `X ⊗ Y` of two flat `S`-schemes is flat over `S`. These instances make the domains of
the structure maps of a monoid object of `Over S`, and of its axioms, available where flatness over
`S` is required.

## Main declarations

* `TauCeti.AlgebraicGeometry.flat_tensorObj_hom`: products of flat `S`-schemes are flat.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {S : Scheme.{u}}

/-- The product in `Over S` of two flat `S`-schemes is flat over `S`. -/
instance flat_tensorObj_hom (X Y : Over S) [Flat X.hom] [Flat Y.hom] :
    Flat (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

end TauCeti.AlgebraicGeometry
