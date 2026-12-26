/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Plane.Projection
public import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Normalization of the diagonal modular equation

Over any field the level-one modular equation is a normal affine line. Its normalization
in its function field therefore maps isomorphically to the plane curve.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped Polynomial.Bivariate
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

/-- The isomorphism from the j-line over `K` to the normalization of the level-one equation.
Its coordinate X corresponds to the common value of the two plane coordinates. -/
noncomputable def jLineNormalizationIso : Spec (.of K[X]) ≅ (η).normalization :=
  asIso (Spec.map (modularPolynomialCoordinateRingOneEquiv K).toRingEquiv.toCommRingCatIso.hom)
    ≪≫ (asIso (η).fromNormalization).symm

variable {K}

local notation "A₁" => ModularPolynomialCoordinateRing 1 K

/-- The j-line isomorphism pulls a plane polynomial back to its diagonal restriction. -/
@[simp] theorem jLineNormalizationIso_hom_fromNormalization_appTop (p : K[X][Y]) :
    ((jLineNormalizationIso K).hom ≫ (η).fromNormalization).appTop
      ((Scheme.ΓSpecIso (.of A₁)).inv (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 K) p)) =
        (Scheme.ΓSpecIso (.of K[X])).inv (p.eval X) := by
  simp only [jLineNormalizationIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [Spec.map_appTop_ΓSpecIso_inv]
  exact congrArg (fun x ↦ (Scheme.ΓSpecIso (.of K[X])).inv x)
    (modularPolynomialCoordinateRingOneEquiv_mk K p)

end TauCeti.ModularForm
