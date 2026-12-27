/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Pointed

/-!
# Field points of a projective Weierstrass model

A pointed model of an elliptic curve over a field identifies its sections with affine points.
-/

public section

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry WeierstrassCurve

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

universe u

/-- An elliptic curve over a field admits a pointed projective Weierstrass model with the
same j-invariant. Its group of sections identifies with the affine point group, and the inverse
equivalence sends a point to its projective section followed by the model isomorphism. -/
theorem exists_iso_projModel_with_points {K : Type u} [Field K] [DecidableEq K]
    (E : EllipticCurveGeom (Spec (.of K))) :
    ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic) (e : W.projModel ≅ E.carrier)
        (b : (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap) ≃*
          Multiplicative W.toAffine.Point),
      e.hom ≫ E.structureMap = W.projModelOver ∧ W.projModelZero ≫ e.hom = E.zero ∧
      (Scheme.ΓSpecIso (.of K)).hom E.j = W.j ∧ ∀ p : W.toAffine.Point,
        (b.symm (Multiplicative.ofAdd p)).left = (W.projModelPointsEquiv.symm p).val ≫ e.hom := by
  obtain ⟨W, _, d, hd, h0⟩ := E.exists_iso_toEllipticCurveGeom
  let e := W.toEllipticCurveGeomIso.symm ≪≫ d
  let d' : Over.mk W.toEllipticCurveGeom.structureMap ≅ Over.mk E.structureMap := Over.isoMk d hd
  let _ : IsMonHom d'.hom := isMonHom_homMk_of_mapsZero d.hom hd h0
  let b := (Hom.mulEquivCongrRight d' (𝟙_ _)).symm.trans W.toEllipticCurveGeomPointsMulEquiv
  refine ⟨W, inferInstance, e, b, ?_, ?_, ?_, ?_⟩
  · simp [e, hd, ← toEllipticCurveGeomIso_hom_projModelOver]
  · dsimp only [e, Iso.trans_hom, Iso.symm_hom]
    rw [← W.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id_assoc, h0]
  · rw [← j_eq_of_iso d hd h0, j_toEllipticCurveGeom]
    exact (Scheme.ΓSpecIso (.of K)).inv_hom_id_apply W.j
  · intro p
    -- The forward map of mulEquivCongrRight occurs under two inverses in b.symm.
    -- Expose the composite before applying the projection lemmas for Over.
    have hb : b.symm (.ofAdd p) =
        W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd p) ≫ d'.hom := rfl
    rw [hb, Over.comp_left, W.toEllipticCurveGeomPointsMulEquiv_symm_apply_left,
      Category.assoc]
    simp [d', e]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
