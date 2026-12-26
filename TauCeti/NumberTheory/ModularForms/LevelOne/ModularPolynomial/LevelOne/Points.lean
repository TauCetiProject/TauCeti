/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.LevelOne.Families

/-!
# Geometric points of the normalized level-one modular equation

Every field-valued point of the normalization comes from an elliptic curve over that field.
Over a separably closed field two families give the same point precisely when they are
isomorphic over that field by an isomorphism preserving their origins.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [CommRing k] [IsDomain k]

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
    CommRingCat.comp_apply, levelOneNormalizationCoordinate_def]

variable [IsIntegrallyClosed k]

/-- The first plane coordinate is the standard coordinate on the j-line. -/
@[simp] theorem levelOneNormalizationCoordinate_jLineNormalizationIso_hom :
    levelOneNormalizationCoordinate (jLineNormalizationIso k).hom =
      (Scheme.ΓSpecIso (.of k[X])).inv X := by
  rw [levelOneNormalizationCoordinate_def, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    jLineNormalizationIso_hom_fromNormalization_appTop,
    eval_C]

/-- The structure map and first coordinate determine a map to the normalization. -/
theorem levelOneNormalization_ext {f g : S ⟶ (η).normalization}
    (hs : f ≫ (η).fromNormalization ≫ modularPolynomialPlaneToSpec 1 k =
      g ≫ (η).fromNormalization ≫ modularPolynomialPlaneToSpec 1 k)
    (h : levelOneNormalizationCoordinate f = levelOneNormalizationCoordinate g) : f = g := by
  apply (cancel_mono (jLineNormalizationIso k).inv).mp
  apply Scheme.Hom.ext_toSpecPolynomial (by
    simpa only [Category.assoc, jLineNormalizationIso_inv_comp_SpecMap_C] using hs)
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
  rw [levelOneNormalizationCoordinate_def, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    toLevelOneModularPolynomialNormalization_fromNormalization_appTop, eval_C, eval₂_X]

end Coordinate

variable [IsIntegrallyClosed k] {K : Type u} [Field K]

/-- Every field-valued point comes from an elliptic curve with the induced coefficient map. -/
theorem exists_toLevelOneModularPolynomialNormalization_eq (f : Spec (.of K) ⟶ (η).normalization) :
    ∃ E : EllipticCurveGeom (Spec (.of K)),
      toLevelOneModularPolynomialNormalization E (f ≫ (η).fromNormalization ≫
        modularPolynomialPlaneToSpec 1 k) = f := by
  obtain ⟨E, hE⟩ := EllipticCurveGeom.exists_toJLine_eq (f ≫ (jLineNormalizationIso k).inv)
  refine ⟨E, (cancel_mono (jLineNormalizationIso k).inv).mp ?_⟩
  rw [toLevelOneModularPolynomialNormalization_comp_inv]
  rwa [Category.assoc, jLineNormalizationIso_inv_comp_SpecMap_C] at hE

/-- The geometric fibres of the level-one family map are pointed isomorphism classes. -/
theorem toLevelOneModularPolynomialNormalization_eq_iff_exists_iso [IsSepClosed K]
    (s : Spec (.of K) ⟶ Spec (.of k)) (E F : EllipticCurveGeom (Spec (.of K))) :
    toLevelOneModularPolynomialNormalization E s = toLevelOneModularPolynomialNormalization F s ↔
      ∃ e : E.carrier ≅ F.carrier, e.hom ≫ F.structureMap = E.structureMap ∧
        E.zero ≫ e.hom = F.zero := by
  rw [toLevelOneModularPolynomialNormalization_eq_iff, EllipticCurveGeom.j_eq_iff_exists_iso]

end TauCeti.ModularForm
