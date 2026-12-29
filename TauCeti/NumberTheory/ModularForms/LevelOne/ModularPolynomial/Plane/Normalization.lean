/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Plane.Projection
public import TauCeti.AlgebraicGeometry.Normalization.Finite

/-!
# Normalization of the modular plane

The normalization of an integral modular plane over a universally Japanese ring is finite.
In particular, this applies over any field, regardless of its characteristic.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.ModularForm

variable (n : ℕ) [NeZero n] (K : Type*) [CommRing K] [Ring.IsUniversallyJapanese K]
  [IsDomain (ModularPolynomialCoordinateRing n K)]

/-- An integral modular plane over a universally Japanese ring has finite normalization. -/
instance isFinite_modularPolynomialPlaneNormalization :
    IsFinite ((modularPolynomialPlane n K).fromSpecStalk
      (genericPoint (modularPolynomialPlane n K))).fromNormalization :=
  isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (modularPolynomialPlaneToSpec n K)

end TauCeti.ModularForm
