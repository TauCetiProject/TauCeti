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

Over an integrally closed domain an elliptic family defines a natural map to the normalization
of the level-one modular equation. Both plane coordinates pull back to its geometric j-invariant.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry

universe u

variable {K : Type u} [CommRing K] [IsDomain K] [IsIntegrallyClosed K]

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

/-- The normalized classifying morphism lies over the specified coefficient map. -/
@[reassoc (attr := simp)]
theorem toLevelOneModularPolynomialNormalization_fromNormalization_modularPolynomialPlaneToSpec :
    toLevelOneModularPolynomialNormalization E s ≫ (η).fromNormalization ≫
      modularPolynomialPlaneToSpec 1 K = s := by
  rw [toLevelOneModularPolynomialNormalization, Category.assoc,
    jLineNormalizationIso_hom_fromNormalization_modularPolynomialPlaneToSpec,
    EllipticCurveGeom.toJLine_comp_SpecMap_C]

/-- Over a fixed base, the classifying morphisms agree exactly when the j-invariants agree. -/
theorem toLevelOneModularPolynomialNormalization_eq_iff (F : EllipticCurveGeom S) :
    toLevelOneModularPolynomialNormalization E s = toLevelOneModularPolynomialNormalization F s ↔
      E.j = F.j := by
  rw [toLevelOneModularPolynomialNormalization, toLevelOneModularPolynomialNormalization,
    cancel_mono, EllipticCurveGeom.toJLine_eq_iff]

/-- Pullback of an elliptic family pulls back its classifying morphism. -/
@[simp] theorem toLevelOneModularPolynomialNormalization_baseChange {S' : Scheme.{u}}
    (f : S' ⟶ S) :
    toLevelOneModularPolynomialNormalization (E.baseChange f) (f ≫ s) =
      f ≫ toLevelOneModularPolynomialNormalization E s := by
  rw [toLevelOneModularPolynomialNormalization, EllipticCurveGeom.toJLine_baseChange,
    Category.assoc, toLevelOneModularPolynomialNormalization]

/-- Pulling a plane polynomial back along the level-one family morphism substitutes the geometric
j-invariant of the family for both variables. -/
@[simp] theorem toLevelOneModularPolynomialNormalization_fromNormalization_appTop (p : K[X][Y]) :
    (toLevelOneModularPolynomialNormalization E s).appTop
      ((η).fromNormalization.appTop
        ((Scheme.ΓSpecIso (.of A₁)).inv
          (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 K) p))) =
      (p.eval X).eval₂ ((Scheme.ΓSpecIso (.of K)).inv ≫ s.appTop).hom E.j := by
  rw [toLevelOneModularPolynomialNormalization, Scheme.Hom.comp_appTop,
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
