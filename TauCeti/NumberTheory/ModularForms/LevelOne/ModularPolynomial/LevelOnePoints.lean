/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.LevelOneFamilies
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GeometricJ

/-!
# Geometric points of the normalized level-one modular equation

Every field-valued point of the rational level-one normalization arises from a family of elliptic
curves. Over a separably closed field two families give the same point precisely when they are
isomorphic over that field by an isomorphism preserving their origins.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry

local notation "A₁" => ModularPolynomialCoordinateRing 1 ℚ
local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 ℚ)
  (genericPoint (modularPolynomialPlane 1 ℚ))

/-- The normalization of the level-one equation in its ordinary j-coordinate. -/
@[expose] noncomputable def rationalJLineNormalizationIso : Spec (.of ℚ[X]) ≅ (η).normalization :=
  asIso (Spec.map (modularPolynomialCoordinateRingOneEquiv ℚ).toRingEquiv.toCommRingCatIso.hom)
    ≪≫ (asIso (η).fromNormalization).symm

variable {S : Scheme.{0}}

/-- The pullback of the first coordinate of the normalized level-one modular equation. -/
@[expose] noncomputable def levelOneNormalizationCoordinate (f : S ⟶ (η).normalization) : Γ(S, ⊤) :=
  (f ≫ (η).fromNormalization).appTop ((Scheme.ΓSpecIso (.of A₁)).inv
    (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 ℚ) (C (X : ℚ[X]))))

/-- Morphisms to the normalized level-one equation are determined by their first coordinate. -/
theorem injective_levelOneNormalizationCoordinate :
    Function.Injective (levelOneNormalizationCoordinate (S := S)) := by
  intro f g h
  let e := modularPolynomialCoordinateRingOneEquiv ℚ
  let φ (f : S ⟶ (η).normalization) : ℚ[X] →+* Γ(S, ⊤) :=
    ((Scheme.ΓSpecIso (.of A₁)).inv ≫ (f ≫ (η).fromNormalization).appTop).hom.comp
      e.symm.toRingEquiv.toRingHom
  have hX : e.symm X = Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 ℚ) (C (X : ℚ[X])) :=
    e.injective (by simp [e])
  have hφ : φ f = φ g := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change (f ≫ (η).fromNormalization).appTop ((Scheme.ΓSpecIso (.of A₁)).inv (e.symm X)) =
      (g ≫ (η).fromNormalization).appTop ((Scheme.ΓSpecIso (.of A₁)).inv (e.symm X))
    rwa [hX]
  apply (cancel_mono (η).fromNormalization).mp
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (.of A₁)).inv).mp
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  have ha := DFunLike.congr_fun hφ (e a)
  change (f ≫ (η).fromNormalization).appTop ((Scheme.ΓSpecIso (.of A₁)).inv (e.symm (e a))) =
    (g ≫ (η).fromNormalization).appTop ((Scheme.ΓSpecIso (.of A₁)).inv (e.symm (e a))) at ha
  simpa using ha

/-- The coordinate of a level-one elliptic family is its geometric j-invariant. -/
@[simp] theorem levelOneNormalizationCoordinate_toLevelOneModularPolynomialNormalization
    (E : EllipticCurveGeom S) (s : S ⟶ Spec (.of ℚ)) :
    levelOneNormalizationCoordinate (toLevelOneModularPolynomialNormalization E s) = E.j := by
  simpa only [levelOneNormalizationCoordinate, eval_C, eval₂_X] using
    toLevelOneModularPolynomialNormalization_appTop E s (C (X : ℚ[X]))

variable {K : Type} [Field K] (s : Spec (.of K) ⟶ Spec (.of ℚ))

/-- Every field-valued point of the normalized rational level-one equation comes from an
elliptic curve over the same field. -/
theorem surjective_toLevelOneModularPolynomialNormalization :
    Function.Surjective (fun E : EllipticCurveGeom (Spec (.of K)) ↦
      toLevelOneModularPolynomialNormalization E s) := by
  intro f
  obtain ⟨E, hE⟩ := EllipticCurveGeom.surjective_j (levelOneNormalizationCoordinate f)
  exact ⟨E, injective_levelOneNormalizationCoordinate (by simpa using hE)⟩

/-- The geometric fibres of the level-one family map are pointed isomorphism classes. -/
theorem toLevelOneModularPolynomialNormalization_eq_iff_exists_iso [IsSepClosed K]
    (E F : EllipticCurveGeom (Spec (.of K))) :
    toLevelOneModularPolynomialNormalization E s = toLevelOneModularPolynomialNormalization F s ↔
      ∃ e : E.carrier ≅ F.carrier, e.hom ≫ F.structureMap = E.structureMap ∧
        E.zero ≫ e.hom = F.zero := by
  rw [← EllipticCurveGeom.j_eq_iff_exists_iso, ← injective_levelOneNormalizationCoordinate.eq_iff]
  simp

end TauCeti.ModularForm
