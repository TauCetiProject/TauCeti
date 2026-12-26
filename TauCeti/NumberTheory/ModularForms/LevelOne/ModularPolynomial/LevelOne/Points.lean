/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.LevelOne.Families
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GeometricJ

/-!
# Geometric points of the normalized level-one modular equation

Over the rationals every field-valued point of the normalization comes from an elliptic
curve. Over a separably closed field two families give the same point precisely when they are
isomorphic over that field by an isomorphism preserving their origins.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

local notation "A₁" => ModularPolynomialCoordinateRing 1 k
local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 k)
  (genericPoint (modularPolynomialPlane 1 k))

section Coordinate

variable {S : Scheme.{u}}

/-- The pullback of the first coordinate of the normalized level-one modular equation. -/
noncomputable def levelOneNormalizationCoordinate (f : S ⟶ (η).normalization) : Γ(S, ⊤) :=
  (f ≫ (η).fromNormalization).appTop ((Scheme.ΓSpecIso (.of A₁)).inv
    (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 k) (C (X : k[X]))))

/-- The coordinate is obtained by restriction of the first plane variable. -/
theorem levelOneNormalizationCoordinate_def (f : S ⟶ (η).normalization) :
    levelOneNormalizationCoordinate f =
      (f ≫ (η).fromNormalization).appTop ((Scheme.ΓSpecIso (.of A₁)).inv
        (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 k) (C (X : k[X])))) :=
  (rfl)

/-- The coordinate commutes with pullback. -/
@[simp] theorem levelOneNormalizationCoordinate_comp {S' : Scheme.{u}}
    (g : S' ⟶ S) (f : S ⟶ (η).normalization) :
    levelOneNormalizationCoordinate (g ≫ f) = g.appTop (levelOneNormalizationCoordinate f) := by
  rw [levelOneNormalizationCoordinate_def, Category.assoc, Scheme.Hom.comp_appTop,
    levelOneNormalizationCoordinate_def]
  rfl

/-- The first plane coordinate is the standard coordinate on the j-line. -/
@[simp] theorem levelOneNormalizationCoordinate_jLineNormalizationIso_hom :
    levelOneNormalizationCoordinate (jLineNormalizationIso k).hom =
      (Scheme.ΓSpecIso (.of k[X])).inv X := by
  rw [levelOneNormalizationCoordinate_def, jLineNormalizationIso_hom_fromNormalization_appTop,
    eval_C]

/-- If the coefficient map is unique, the first coordinate determines the morphism. -/
theorem levelOneNormalizationCoordinate_injective [Subsingleton (k →+* Γ(S, ⊤))] :
    Function.Injective (levelOneNormalizationCoordinate (k := k) (S := S)) := by
  intro f g h
  apply (cancel_mono (jLineNormalizationIso k).inv).mp
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (.of k[X])).inv).mp
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
  have hc (v : S ⟶ (η).normalization) :
      (v ≫ (jLineNormalizationIso k).inv).appTop ((Scheme.ΓSpecIso (.of k[X])).inv X) =
        levelOneNormalizationCoordinate v := by
    rw [← levelOneNormalizationCoordinate_jLineNormalizationIso_hom,
      ← levelOneNormalizationCoordinate_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (hc f).trans (h.trans (hc g).symm)

/-- The coordinate of a level-one elliptic family is its geometric j-invariant. -/
@[simp] theorem levelOneNormalizationCoordinate_toLevelOneModularPolynomialNormalization
    (E : EllipticCurveGeom S) (s : S ⟶ Spec (.of k)) :
    levelOneNormalizationCoordinate (toLevelOneModularPolynomialNormalization E s) = E.j := by
  rw [levelOneNormalizationCoordinate_def,
    toLevelOneModularPolynomialNormalization_fromNormalization_appTop, eval_C, eval₂_X]

end Coordinate

variable {K : Type u} [Field K] (s : Spec (.of K) ⟶ Spec (.of k))

/-- Every field-valued point of the normalization with unique coefficient map comes from an
elliptic curve over the same field. -/
theorem toLevelOneModularPolynomialNormalization_surjective
    [Subsingleton (k →+* Γ(Spec (.of K), ⊤))] :
    Function.Surjective (fun E : EllipticCurveGeom (Spec (.of K)) ↦
      toLevelOneModularPolynomialNormalization E s) := by
  intro f
  obtain ⟨E, hE⟩ := EllipticCurveGeom.j_surjective (levelOneNormalizationCoordinate f)
  exact ⟨E, levelOneNormalizationCoordinate_injective (by simpa using hE)⟩

/-- The geometric fibres of the level-one family map are pointed isomorphism classes. -/
theorem toLevelOneModularPolynomialNormalization_eq_iff_exists_iso [IsSepClosed K]
    (E F : EllipticCurveGeom (Spec (.of K))) :
    toLevelOneModularPolynomialNormalization E s = toLevelOneModularPolynomialNormalization F s ↔
      ∃ e : E.carrier ≅ F.carrier, e.hom ≫ F.structureMap = E.structureMap ∧
        E.zero ≫ e.hom = F.zero := by
  rw [← EllipticCurveGeom.j_eq_iff_exists_iso]
  constructor
  · intro h
    simpa using congrArg levelOneNormalizationCoordinate h
  · intro h
    apply (cancel_mono (jLineNormalizationIso k).inv).mp
    rw [toLevelOneModularPolynomialNormalization_comp_inv,
      toLevelOneModularPolynomialNormalization_comp_inv]
    apply ext_of_isAffine
    apply (cancel_epi (Scheme.ΓSpecIso (.of k[X])).inv).mp
    apply ConcreteCategory.hom_ext
    intro p
    exact (E.toJLine_appTop s p).trans (by rw [h]; exact (F.toJLine_appTop s p).symm)

end TauCeti.ModularForm
