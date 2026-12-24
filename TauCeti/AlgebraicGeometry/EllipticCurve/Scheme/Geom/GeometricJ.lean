/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ

/-!
# The geometric fibres of the j-invariant

Over a separably closed field the j-invariant classifies elliptic curves up to pointed
isomorphism. Every value is realized already over the field of definition.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {K : Type u} [Field K]

/-- Over any field every global section of the affine point occurs as the geometric
j-invariant of an elliptic curve. -/
theorem surjective_j : Function.Surjective (j (S := Spec (.of K))) := by
  classical
  intro x
  refine ⟨(WeierstrassCurve.ofJ ((Scheme.ΓSpecIso (.of K)).hom x)).toEllipticCurveGeom, ?_⟩
  simp [WeierstrassCurve.ofJ_j]

/-- Two elliptic curves over a separably closed field have equal j-invariants exactly when
their total spaces are isomorphic over the field by an isomorphism preserving their origins. -/
theorem j_eq_iff_exists_iso [IsSepClosed K] (E F : EllipticCurveGeom (Spec (.of K))) :
    E.j = F.j ↔ ∃ e : E.carrier ≅ F.carrier,
      e.hom ≫ F.structureMap = E.structureMap ∧ E.zero ≫ e.hom = F.zero := by
  refine ⟨?_, fun ⟨e, he, hz⟩ ↦ j_eq_of_iso e he hz⟩
  intro h
  obtain ⟨W, _, e, he, hz⟩ := E.exists_iso_toEllipticCurveGeom
  obtain ⟨U, _, f, hf, hw⟩ := F.exists_iso_toEllipticCurveGeom
  have hW : W.j = U.j := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).injective
    simpa only [WeierstrassCurve.j_toEllipticCurveGeom] using
      (j_eq_of_iso e he hz).trans (h.trans (j_eq_of_iso f hf hw).symm)
  obtain ⟨C, rfl⟩ := U.exists_variableChange_of_j_eq W hW.symm
  let m := (C • U).toEllipticCurveGeomIso ≪≫ U.projModelVariableChangeIso C ≪≫
    U.toEllipticCurveGeomIso.symm
  have hm : m.hom ≫ U.toEllipticCurveGeom.structureMap =
      (C • U).toEllipticCurveGeom.structureMap := by
    simp [m, ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]
  have h0 : (C • U).toEllipticCurveGeom.zero ≫ m.hom = U.toEllipticCurveGeom.zero := by
    apply (cancel_mono U.toEllipticCurveGeomIso.hom).mp
    simp [m, reassoc_of% WeierstrassCurve.projModelZero_projModelVariableChangeIso_hom]
  refine ⟨e.symm ≪≫ m ≪≫ f, ?_, ?_⟩
  · simp [hf, hm, ← he]
  · have hz' : E.zero ≫ e.inv = (C • U).toEllipticCurveGeom.zero := by rw [← hz]; simp
    simp [reassoc_of% hz', reassoc_of% h0, hw]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
