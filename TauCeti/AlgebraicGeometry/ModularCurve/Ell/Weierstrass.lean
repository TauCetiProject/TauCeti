/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic

/-!
# Weierstrass equations in the category of elliptic curves

An elliptic Weierstrass equation over `R` gives an object of `Ell/Spec R` over the identity
(`toEllObj`). Changes of variables induce isomorphisms of these objects
(`toEllObjVariableChangeIso`). Every arrow between them comes from a unique change of variables
(`EllObj.Hom.existsUnique_variableChange_of_toEllObj_hom`). The formulas for the isomorphism and
its inverse identify their maps on total spaces with the maps on projective models.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4, for `Ell`.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1,
  for changes of Weierstrass coordinates.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

-- Arrows below need the base and the total space to reduce to Spec R and the Weierstrass model.
/-- The elliptic curve of a Weierstrass equation over the identity of `Spec R`. -/
@[simps]
noncomputable abbrev toEllObj : EllObj (Spec (.of R)) :=
  ⟨_, 𝟙 _, W.toEllipticCurveGeom⟩

variable (C : VariableChange R)

/-- The pointed isomorphism from the transformed equation to the original in `Ell/Spec R`. -/
noncomputable def toEllObjVariableChangeIso : (C • W).toEllObj ≅ W.toEllObj :=
  let f : (C • W).toEllObj ⟶ W.toEllObj := {
    base := 𝟙 _
    base_structureMap := Category.id_comp _
    total := (C • W).toEllipticCurveGeomIso.hom ≫ (W.projModelVariableChangeIso C).hom ≫
      W.toEllipticCurveGeomIso.inv
    isPullback := IsPullback.of_horiz_isIso ⟨by
      simp only [toEllObj_curve, Category.assoc, Category.comp_id]
      rw [← W.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc,
        projModelVariableChangeIso_hom_projModelOver, toEllipticCurveGeomIso_hom_projModelOver]⟩
    zero_total := by
      simp only [toEllObj_curve, zero_toEllipticCurveGeomIso_hom_assoc,
        projModelZero_projModelVariableChangeIso_hom_assoc, Category.id_comp]
      rw [← W.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] }
  have : IsIso f := (EllObj.isIso_iff_isIso_base _ f).mpr (by simp only [f]; infer_instance)
  asIso f

/-- On projective models the isomorphism is the usual coordinate substitution. -/
@[reassoc (attr := simp)]
theorem toEllObjVariableChangeIso_hom_total :
    (W.toEllObjVariableChangeIso C).hom.total ≫ W.toEllipticCurveGeomIso.hom =
      (C • W).toEllipticCurveGeomIso.hom ≫ (W.projModelVariableChangeIso C).hom := by
  simp [toEllObjVariableChangeIso]

/-- On projective models the inverse isomorphism undoes the coordinate substitution. -/
@[reassoc (attr := simp)]
theorem toEllObjVariableChangeIso_inv_total :
    (W.toEllObjVariableChangeIso C).inv.total ≫ (C • W).toEllipticCurveGeomIso.hom =
      W.toEllipticCurveGeomIso.hom ≫ (W.projModelVariableChangeIso C).inv := by
  apply (cancel_mono (W.projModelVariableChangeIso C).hom).mp
  rw [Category.assoc, ← toEllObjVariableChangeIso_hom_total,
    ← Category.assoc, ← EllObj.comp_total]
  simp

end WeierstrassCurve

namespace TauCeti.AlgebraicGeometry.EllObj.Hom

open WeierstrassCurve

variable {R : Type u} [CommRing R] {W V : WeierstrassCurve R} [W.IsElliptic] [V.IsElliptic]

/-- An arrow between Weierstrass objects over the identity fixes the base. -/
@[simp]
theorem toEllObj_hom_base (f : V.toEllObj ⟶ W.toEllObj) : f.base = 𝟙 _ := by
  simpa only [toEllObj_structureMap, Category.comp_id] using f.base_structureMap

/-- Every arrow between elliptic Weierstrass equations over the identity of `Spec R`
is induced on projective models by a unique change of variables. -/
private theorem existsUnique_variableChange_of_toEllObj_hom_total (f : V.toEllObj ⟶ W.toEllObj) :
    ∃! C : VariableChange R, ∃ h : C • W = V,
      V.toEllipticCurveGeomIso.inv ≫ f.total ≫ W.toEllipticCurveGeomIso.hom =
        eqToHom (congrArg projModel h.symm) ≫ (W.projModelVariableChangeIso C).hom := by
  have hb := f.toEllObj_hom_base
  have := f.isPullback.isIso_fst_of_isIso (by rw [hb]; infer_instance)
  let e := V.toEllipticCurveGeomIso.symm ≪≫ asIso f.total ≪≫ W.toEllipticCurveGeomIso
  apply existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom e
  · simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
      toEllipticCurveGeomIso_hom_projModelOver]
    rw [f.total_structureMap, hb, Category.comp_id, ← V.toEllipticCurveGeomIso_hom_projModelOver,
      Iso.inv_hom_id_assoc]
  · rw [← V.zero_toEllipticCurveGeomIso_hom]
    simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [f.zero_total_assoc, hb, Category.id_comp, zero_toEllipticCurveGeomIso_hom]

/-- Every arrow over the identity between Weierstrass objects in `Ell/Spec R`
is the isomorphism induced by a unique change of variables. -/
theorem existsUnique_variableChange_of_toEllObj_hom (f : V.toEllObj ⟶ W.toEllObj) :
    ∃! C : VariableChange R, ∃ h : C • W = V,
      f = eqToHom (by clear f; subst V; rfl) ≫ (W.toEllObjVariableChangeIso C).hom := by
  refine (existsUnique_congr ?_).mp f.existsUnique_variableChange_of_toEllObj_hom_total
  intro C
  apply exists_congr
  intro h
  subst V
  simp only [eqToHom_refl, Category.id_comp]
  constructor
  · intro he
    apply EllObj.hom_ext
    apply (cancel_mono W.toEllipticCurveGeomIso.hom).mp
    rw [toEllObjVariableChangeIso_hom_total, ← he, Iso.hom_inv_id_assoc]
  · rintro rfl
    rw [toEllObjVariableChangeIso_hom_total, Iso.inv_hom_id_assoc]

end TauCeti.AlgebraicGeometry.EllObj.Hom
