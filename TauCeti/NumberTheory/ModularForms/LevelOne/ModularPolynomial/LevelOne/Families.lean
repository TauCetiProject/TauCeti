/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.JLine
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.LevelOne.Normalization

/-!
# The normalized modular equation on level-one families

An elliptic curve over a scheme over a field defines a natural map to the normalization of the
level-one modular equation. Both plane coordinates pull back to its geometric j-invariant.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

local notation "A₁" => ModularPolynomialCoordinateRing 1 K
local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 K)
  (genericPoint (modularPolynomialPlane 1 K))

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (s : S ⟶ Spec (.of K))

/-- The classifying morphism to the normalized level-one modular equation. -/
noncomputable def toLevelOneModularPolynomialNormalization : S ⟶ (η).normalization :=
  E.toJLine s ≫ (jLineNormalizationIso K).hom

/-- Transport to the j-line recovers the relative j-invariant. -/
@[reassoc (attr := simp)]
theorem toLevelOneModularPolynomialNormalization_comp_inv :
    toLevelOneModularPolynomialNormalization E s ≫ (jLineNormalizationIso K).inv =
      E.toJLine s := by
  simp [toLevelOneModularPolynomialNormalization]

/-- Pulling a plane polynomial back along the level-one family morphism substitutes the geometric
j-invariant of the family for both variables. -/
@[simp] theorem toLevelOneModularPolynomialNormalization_fromNormalization_appTop (p : K[X][Y]) :
    (toLevelOneModularPolynomialNormalization E s ≫ (η).fromNormalization).appTop
        ((Scheme.ΓSpecIso (.of A₁)).inv
          (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 K) p)) =
      (p.eval X).eval₂ ((Scheme.ΓSpecIso (.of K)).inv ≫ s.appTop).hom E.j := by
  rw [toLevelOneModularPolynomialNormalization, Category.assoc, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, jLineNormalizationIso_hom_fromNormalization_appTop,
    EllipticCurveGeom.toJLine_appTop]

variable {E} {S' : Scheme.{u}} {E' : EllipticCurveGeom S'} {f : S' ⟶ S}
  {g : E'.carrier ⟶ E.carrier}

/-- The normalized level-one family morphism is compatible with arbitrary base change. -/
@[reassoc]
theorem comp_toLevelOneModularPolynomialNormalization
    (hg : IsPullback g E'.structureMap E.structureMap f) :
    f ≫ toLevelOneModularPolynomialNormalization E s =
      toLevelOneModularPolynomialNormalization E' (f ≫ s) := by
  rw [toLevelOneModularPolynomialNormalization, toLevelOneModularPolynomialNormalization,
    ← Category.assoc, EllipticCurveGeom.comp_toJLine s hg]

end TauCeti.ModularForm
