/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Plane.Projection
public import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite

/-!
# Normalization of the diagonal modular equation

Over any field the level-one modular equation is a normal affine line. Its normalization
in its function field therefore maps isomorphically to the plane curve.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial
open TauCeti.AlgebraicGeometry

namespace TauCeti.ModularForm

universe u

instance (R : Type u) [CommRing R] [IsDomain R] :
    IsDomain (ModularPolynomialCoordinateRing 1 R) :=
  MulEquiv.isDomain R[X] (modularPolynomialCoordinateRingOneEquiv R).toMulEquiv

variable (K : Type u) [Field K]

local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 K)
  (genericPoint (modularPolynomialPlane 1 K))

/-- Normalization preserves the level-one plane equation over any field. -/
instance : IsIso (η).fromNormalization := by
  have : IsNormalScheme (modularPolynomialPlane 1 K) :=
    (isNormalScheme_Spec_iff _).mpr
      (.of_equiv (modularPolynomialCoordinateRingOneEquiv K).symm.toRingEquiv)
  have : IsFinite (η).fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (modularPolynomialPlaneToSpec 1 K)
  exact AlgebraicGeometry.IsModification.isIso_of_isFinite _

end TauCeti.ModularForm
