/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Plane.Projection
public import TauCeti.AlgebraicGeometry.Normalization.Normal
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Normalization of the diagonal modular equation

Over any integrally closed domain the level-one modular equation is a normal affine line.
Its normalization in its function field therefore maps isomorphically to the plane curve.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti.AlgebraicGeometry
open scoped Polynomial.Bivariate

namespace TauCeti.ModularForm

universe u

variable (K : Type u) [CommRing K] [IsDomain K] [IsIntegrallyClosed K]

local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 K)
  (genericPoint (modularPolynomialPlane 1 K))

/-- The diagonal over an integrally closed domain is normal. -/
instance : IsNormalScheme (modularPolynomialPlane 1 K) :=
  (isNormalScheme_Spec_iff _).mpr
    (.of_equiv (modularPolynomialCoordinateRingOneEquiv K).symm.toRingEquiv)

/-- The isomorphism from the j-line over `K` to the normalization of the level-one equation.
Its coordinate X corresponds to the common value of the two plane coordinates. -/
noncomputable def jLineNormalizationIso : Spec (.of K[X]) ≅ (η).normalization :=
  asIso (Spec.map (modularPolynomialCoordinateRingOneEquiv K).toRingEquiv.toCommRingCatIso.hom)
    ≪≫ (asIso (η).fromNormalization).symm

/-- The j-line isomorphism respects the canonical projection to the coefficient scheme. -/
@[reassoc (attr := simp)]
theorem jLineNormalizationIso_hom_fromNormalization_modularPolynomialPlaneToSpec :
    (jLineNormalizationIso K).hom ≫ (η).fromNormalization ≫ modularPolynomialPlaneToSpec 1 K =
      Spec.map (CommRingCat.ofHom (C : K →+* K[X])) := by
  simp only [jLineNormalizationIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id_assoc]
  rw [RingEquiv.toCommRingCatIso_hom, ← AlgEquiv.toRingEquiv_restrictScalars K,
    AlgEquiv.toRingEquiv_toRingHom, ← Polynomial.algebraMap_eq]
  exact Spec.map_algHom_comp_map_algebraMap
    ((modularPolynomialCoordinateRingOneEquiv K).restrictScalars K)

/-- The inverse isomorphism lies over the coefficient scheme. -/
@[reassoc (attr := simp)]
theorem jLineNormalizationIso_inv_comp_SpecMap_C :
    (jLineNormalizationIso K).inv ≫ Spec.map (CommRingCat.ofHom (C : K →+* K[X])) =
      (η).fromNormalization ≫ modularPolynomialPlaneToSpec 1 K := by
  rw [← jLineNormalizationIso_hom_fromNormalization_modularPolynomialPlaneToSpec,
    Iso.inv_hom_id_assoc]

variable {K}

local notation "A₁" => ModularPolynomialCoordinateRing 1 K

/-- The j-line isomorphism pulls a plane polynomial back to its diagonal restriction. -/
@[simp] theorem jLineNormalizationIso_hom_fromNormalization_appTop (p : K[X][Y]) :
    (jLineNormalizationIso K).hom.appTop ((η).fromNormalization.appTop
      ((Scheme.ΓSpecIso (.of A₁)).inv (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 K) p))) =
        (Scheme.ΓSpecIso (.of K[X])).inv (p.eval X) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  simp only [jLineNormalizationIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [Spec.map_appTop_ΓSpecIso_inv, RingEquiv.toCommRingCatIso_hom, CommRingCat.ofHom_apply,
    AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe, modularPolynomialCoordinateRingOneEquiv_mk]

-- Match before simp reduces the coercions in the nested applications of ring maps.
/-- Pulling a polynomial back along the inverse isomorphism evaluates it in the first
plane coordinate on the normalization. -/
@[simp↓]
theorem jLineNormalizationIso_inv_appTop (p : K[X]) :
    (jLineNormalizationIso K).inv.appTop ((Scheme.ΓSpecIso (.of K[X])).inv p) =
      (η).fromNormalization.appTop ((Scheme.ΓSpecIso (.of A₁)).inv
        (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 K) (C p))) := by
  have h := jLineNormalizationIso_hom_fromNormalization_appTop (C p)
  rw [eval_C] at h
  rw [← h, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]

end TauCeti.ModularForm
