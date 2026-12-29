/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-!
# Line bundles are invertible objects

A line bundle `L` on a scheme is an invertible object of the monoidal category of line bundles,
with inverse its dual. Hence tensoring with `L`, on either side, is an equivalence, and `L` can be
cancelled from isomorphisms `L ⊗ M ≅ L ⊗ N`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}}

/-- A line bundle is an invertible object of the monoidal category of line bundles, with inverse
its dual. -/
instance (L : InvertibleSheaf X) : MonoidalCategory.IsInvertible L :=
  .of_tensorIso (tensorDualUnitIso L) (dualTensorUnitIso L)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
