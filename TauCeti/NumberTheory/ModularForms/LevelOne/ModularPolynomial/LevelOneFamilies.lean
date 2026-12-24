/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.JInvariant
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Plane.Rational.Normalization

/-!
# The normalized modular equation on level-one families

An elliptic curve over a rational scheme defines a natural map to the normalization of the
level-one modular equation. Both plane coordinates pull back to its geometric j-invariant.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry

local notation "A₁" => ModularPolynomialCoordinateRing 1 ℚ
local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 ℚ)
  (genericPoint (modularPolynomialPlane 1 ℚ))

variable {S : Scheme.{0}} (E : EllipticCurveGeom S) (s : S ⟶ Spec (.of ℚ))

private noncomputable def levelOnePlaneCoordinates : A₁ →+* Γ(S, ⊤) :=
  (eval₂RingHom ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ s.appTop).hom E.j).comp
    (modularPolynomialCoordinateRingOneEquiv ℚ).toRingEquiv.toRingHom

private noncomputable def toLevelOnePlane : S ⟶ modularPolynomialPlane 1 ℚ :=
  S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (levelOnePlaneCoordinates E s))

private theorem toLevelOnePlane_appTop :
    (Scheme.ΓSpecIso (.of A₁)).inv ≫ (toLevelOnePlane E s).appTop =
      CommRingCat.ofHom (levelOnePlaneCoordinates E s) := by
  rw [toLevelOnePlane, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
    Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]

/-- The classifying morphism of an elliptic curve over a rational scheme to the normalized
level-one modular equation. -/
noncomputable def toLevelOneModularPolynomialNormalization : S ⟶ (η).normalization :=
  toLevelOnePlane E s ≫ inv (η).fromNormalization

/-- Pulling a plane polynomial back along the level-one family morphism substitutes the geometric
j-invariant of the family for both variables. -/
theorem toLevelOneModularPolynomialNormalization_appTop (p : ℚ[X][Y]) :
    (toLevelOneModularPolynomialNormalization E s ≫ (η).fromNormalization).appTop
        ((Scheme.ΓSpecIso (.of A₁)).inv
          (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 ℚ) p)) =
      (p.eval X).eval₂ ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ s.appTop).hom E.j := by
  rw [toLevelOneModularPolynomialNormalization, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine (congrArg (fun m : CommRingCat.of A₁ ⟶ Γ(S, ⊤) ↦
    m (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 ℚ) p))
      (toLevelOnePlane_appTop E s)).trans ?_
  change (modularPolynomialCoordinateRingOneEquiv ℚ
    (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 ℚ) p)).eval₂ _ _ = _
  rw [modularPolynomialCoordinateRingOneEquiv_mk ℚ]

variable {E} {S' : Scheme.{0}} {E' : EllipticCurveGeom S'} {f : S' ⟶ S}
  {g : E'.carrier ⟶ E.carrier}

private theorem comp_toLevelOnePlane
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero) :
    f ≫ toLevelOnePlane E s = toLevelOnePlane E' (f ≫ s) := by
  rw [toLevelOnePlane, toLevelOnePlane, Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp]
  refine congrArg (fun φ ↦ S'.toSpecΓ ≫ Spec.map φ) ?_
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change f.appTop ((modularPolynomialCoordinateRingOneEquiv ℚ a).eval₂ _ E.j) =
    (modularPolynomialCoordinateRingOneEquiv ℚ a).eval₂ _ E'.j
  rw [Polynomial.hom_eval₂, EllipticCurveGeom.appTop_j_of_isPullback hg h0]
  congr 1

/-- The normalized level-one family morphism is compatible with arbitrary base change. -/
@[reassoc]
theorem comp_toLevelOneModularPolynomialNormalization
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero) :
    f ≫ toLevelOneModularPolynomialNormalization E s =
      toLevelOneModularPolynomialNormalization E' (f ≫ s) := by
  rw [toLevelOneModularPolynomialNormalization, toLevelOneModularPolynomialNormalization,
    ← Category.assoc, comp_toLevelOnePlane s hg h0]

end TauCeti.ModularForm
