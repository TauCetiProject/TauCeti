/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GroupLaw
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.GroupLaw
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Geom
import TauCeti.AlgebraicGeometry.RationalPoint.Over
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ

/-!
# The geometric fibres of the j-invariant

Over a separably closed field the j-invariant classifies elliptic curves up to pointed
isomorphism. Every value is realized already over the field of definition. If the j-invariant is
different from `0` and `1728`, then the only automorphisms of the elliptic curve over the field are
the identity and the negation, `TauCeti.AlgebraicGeometry.EllipticCurveGeom.hom_eq_id_or_eq_neg`.

## References

* Mathlib's `AlgebraicGeometry.EllipticCurve.ModelsWithJ` supplies `WeierstrassCurve.ofJ`
  (Silverman, *The Arithmetic of Elliptic Curves*, III.1.4(c)).
* Mathlib's `AlgebraicGeometry.EllipticCurve.IsomOfJ` supplies
  `WeierstrassCurve.exists_variableChange_of_j_eq`.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Theorem III.10.1, for the
  automorphism group.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

open MonoidalCategory

/-- Translation by a section sends the origin to that section. -/
private theorem zero_comp_leftTranslation_hom_left {S : Scheme.{u}} (F : EllipticCurveGeom S)
    (P : 𝟙_ (Over S) ⟶ Over.mk F.structureMap) :
    F.zero ≫ (leftTranslation P).hom.left = P.left := by
  have h := congrArg Over.Hom.left (one_comp_leftTranslation_hom P)
  rw [Over.comp_left, hom_one_left, Over.tensorUnit_hom] at h
  -- The composite in h starts at (𝟙_ (Over S)).left, which is S by definition.
  exact (congrArg (· ≫ (leftTranslation P).hom.left) (Category.id_comp F.zero).symm).trans h

/-- Isomorphisms over the base preserve j even when the origins do not correspond. -/
theorem j_eq_of_unpointed_iso {S : Scheme.{u}} {E F : EllipticCurveGeom S}
    (e : E.carrier ≅ F.carrier) (he : e.hom ≫ F.structureMap = E.structureMap) :
    E.j = F.j := by
  let P : 𝟙_ (Over S) ⟶ Over.mk F.structureMap :=
    Over.homMk (E.zero ≫ e.hom) (by simp [he])
  let τ := (Over.forget S).mapIso (leftTranslation P)
  have hτ : F.zero ≫ τ.hom = E.zero ≫ e.hom := by
    dsimp only [τ, Functor.mapIso_hom, Over.forget_map]
    simpa only [P, Over.homMk_left] using zero_comp_leftTranslation_hom_left F P
  apply j_eq_of_iso (e ≪≫ τ.symm)
  · have hw : τ.inv ≫ F.structureMap = F.structureMap := by
      dsimp only [τ, Functor.mapIso_inv, Over.forget_map]
      simpa only [Over.mk_hom] using Over.w (leftTranslation P).inv
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hw, he]
  · rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← hτ, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

variable {K : Type u} [Field K]

/-- Over any field every global section of the affine point occurs as the geometric
j-invariant of an elliptic curve. -/
theorem j_surjective : Function.Surjective (j (S := Spec (.of K))) := by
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
  let m := WeierstrassCurve.toEllipticCurveGeomVariableChangeIso (W := U) (C := C) rfl
  refine ⟨e.symm ≪≫ m ≪≫ f, ?_, ?_⟩
  · simp [m, hf, ← he]
  · have hz' : E.zero ≫ e.inv = (C • U).toEllipticCurveGeom.zero := by rw [← hz]; simp
    simp [reassoc_of% hz', m, hw]

/-- **Automorphisms of a general elliptic curve.** The only automorphisms over a field of an
elliptic curve with j-invariant different from `0` and `1728` are the identity and the negation. -/
theorem hom_eq_id_or_eq_neg {E : EllipticCurveGeom (Spec (.of K))} (h0 : E.j ≠ 0) (h1 : E.j ≠ 1728)
    (e : E.carrier ≅ E.carrier) (he : e.hom ≫ E.structureMap = E.structureMap)
    (hz : E.zero ≫ e.hom = E.zero) : e.hom = 𝟙 _ ∨ e.hom = E.neg := by
  obtain ⟨W, _, d, hd, hdz⟩ := E.exists_iso_toEllipticCurveGeom
  have hj : (Scheme.ΓSpecIso (.of K)).inv W.j = E.j :=
    W.j_toEllipticCurveGeom.symm.trans (j_eq_of_iso d hd hdz)
  have hdz' : E.zero ≫ d.inv = W.toEllipticCurveGeom.zero := by rw [← hdz]; simp
  -- transported to the Weierstrass equation `W`, `e` is a change of variables fixing `W`
  obtain ⟨C, hC, h⟩ := WeierstrassCurve.exists_eq_toEllipticCurveGeomVariableChangeIso_hom
    (d ≪≫ e ≪≫ d.symm) (by simp [he, ← hd]) (by simp [reassoc_of% hdz, reassoc_of% hz, hdz'])
  obtain rfl | rfl := W.eq_one_or_eq_negVariableChange_of_smul_eq
    (fun h ↦ h0 (by rw [← hj, h, map_zero])) (fun h ↦ h1 (by rw [← hj, h, map_ofNat])) hC
  · left
    have h' : d.hom ≫ e.hom ≫ d.inv = 𝟙 _ := by
      rw [← cancel_mono W.toEllipticCurveGeomIso.hom]
      simpa using congr($h ≫ W.toEllipticCurveGeomIso.hom)
    rw [← cancel_epi d.hom, ← cancel_mono d.inv]
    simpa using h'
  · right
    have hneg : W.toEllipticCurveGeom.neg ≫ d.hom = d.hom ≫ E.neg :=
      neg_comp_of_isPullback (f := 𝟙 _) (.of_horiz_isIso ⟨by simp [hd]⟩) (by simp [hdz])
    rw [← cancel_epi d.hom, ← hneg,
      ← WeierstrassCurve.toEllipticCurveGeomVariableChangeIso_negVariableChange_hom, ← h]
    simp

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
