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

variable (K : Type u) [Field K]

local notation "A₁" => ModularPolynomialCoordinateRing 1 K
local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 K)
  (genericPoint (modularPolynomialPlane 1 K))

/-- The isomorphism from the j-line over `K` to the normalization of the level-one equation.
Its coordinate X corresponds to the common value of the two plane coordinates. -/
noncomputable def jLineNormalizationIso : Spec (.of K[X]) ≅ (η).normalization :=
  asIso (Spec.map (modularPolynomialCoordinateRingOneEquiv K).toRingEquiv.toCommRingCatIso.hom)
    ≪≫ (asIso (η).fromNormalization).symm

variable {K} {S : Scheme.{u}} (E : EllipticCurveGeom S) (s : S ⟶ Spec (.of K))

/-- The classifying morphism to the normalized level-one modular equation. -/
noncomputable def toLevelOneModularPolynomialNormalization : S ⟶ (η).normalization :=
  E.toJLine s ≫ (jLineNormalizationIso K).hom

/-- Transport to the j-line recovers the relative j-invariant. -/
@[reassoc (attr := simp)]
theorem toLevelOneModularPolynomialNormalization_comp_inv :
    toLevelOneModularPolynomialNormalization E s ≫ (jLineNormalizationIso K).inv =
      E.toJLine s := by
  simp [toLevelOneModularPolynomialNormalization]

/-- The j-line isomorphism pulls a plane polynomial back to its diagonal restriction. -/
@[simp] theorem jLineNormalizationIso_hom_fromNormalization_appTop (p : K[X][Y]) :
    ((jLineNormalizationIso K).hom ≫ (η).fromNormalization).appTop
      ((Scheme.ΓSpecIso (.of A₁)).inv (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 K) p)) =
        (Scheme.ΓSpecIso (.of K[X])).inv (p.eval X) := by
  simp only [jLineNormalizationIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let e := modularPolynomialCoordinateRingOneEquiv K
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality e.toRingEquiv.toCommRingCatIso.hom)
    (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 K) p)
  exact h.symm.trans (congrArg (fun x ↦ (Scheme.ΓSpecIso (.of K[X])).inv x)
    (modularPolynomialCoordinateRingOneEquiv_mk K p))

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
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero) :
    f ≫ toLevelOneModularPolynomialNormalization E s =
      toLevelOneModularPolynomialNormalization E' (f ≫ s) := by
  rw [toLevelOneModularPolynomialNormalization, toLevelOneModularPolynomialNormalization,
    ← Category.assoc, EllipticCurveGeom.comp_toJLine s hg h0]

end TauCeti.ModularForm
