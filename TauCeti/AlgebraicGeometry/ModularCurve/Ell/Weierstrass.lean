/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Geom

/-!
# Weierstrass equations in the category of elliptic curves

An elliptic Weierstrass equation over `R` gives an object of `Ell/Spec R` over the identity
(`toEllObj`). Over any base scheme, a ring homomorphism `φ` induces an arrow from the elliptic curve
of the equation `W.map φ` to that of `W` (`mapEllObjHom`).

Changes of variables induce isomorphisms of the objects over the identity
(`toEllObjVariableChangeIso`). Every arrow between them comes from a unique change of variables
(`EllObj.Hom.existsUnique_variableChange_of_toEllObj_hom`). The formulas for the isomorphism and
its inverse identify their maps on total spaces with the maps on projective models. In particular a
change of variables carrying an equation to itself induces the identity only if it is trivial
(`eqToHom_comp_toEllObjVariableChangeIso_hom_eq_id_iff`).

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

/-- Equal Weierstrass equations have equal objects of `Ell/Spec R`. -/
theorem toEllObj_congr {V W : WeierstrassCurve R} [V.IsElliptic] [W.IsElliptic] (h : V = W) :
    V.toEllObj = W.toEllObj := by
  subst h
  rfl

/-- **Base change of a Weierstrass equation in `Ell/B`.** For a ring homomorphism `φ : R →+* R'`,
the arrow of `Ell/B` over `Spec φ` from the elliptic curve of the equation `W.map φ` to that of `W`.
On projective models it is the base change morphism `W.projModelBaseChange φ`. -/
noncomputable def mapEllObjHom {B : Scheme.{u}} (b : Spec (.of R) ⟶ B) {R' : Type u} [CommRing R']
    (φ : R →+* R') :
    (⟨_, Spec.map (CommRingCat.ofHom φ) ≫ b, (W.map φ).toEllipticCurveGeom⟩ : EllObj B) ⟶
      ⟨_, b, W.toEllipticCurveGeom⟩ where
  base := Spec.map (CommRingCat.ofHom φ)
  base_structureMap := rfl
  total := (W.map φ).toEllipticCurveGeomIso.hom ≫ W.projModelBaseChange φ ≫
    W.toEllipticCurveGeomIso.inv
  isPullback := W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ
  zero_total := W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ

@[simp]
theorem mapEllObjHom_base {B : Scheme.{u}} (b : Spec (.of R) ⟶ B) {R' : Type u} [CommRing R']
    (φ : R →+* R') : (W.mapEllObjHom b φ).base = Spec.map (CommRingCat.ofHom φ) :=
  (rfl)

/-- On projective models, `mapEllObjHom` is the base change morphism. -/
@[reassoc (attr := simp)]
theorem mapEllObjHom_total {B : Scheme.{u}} (b : Spec (.of R) ⟶ B) {R' : Type u} [CommRing R']
    (φ : R →+* R') : (W.mapEllObjHom b φ).total ≫ W.toEllipticCurveGeomIso.hom =
      (W.map φ).toEllipticCurveGeomIso.hom ≫ W.projModelBaseChange φ := by
  simp [mapEllObjHom]

variable (C : VariableChange R)

/-- The pointed isomorphism from the transformed equation to the original in `Ell/Spec R`, given on
total spaces by `toEllipticCurveGeomVariableChangeIso`. -/
noncomputable def toEllObjVariableChangeIso : (C • W).toEllObj ≅ W.toEllObj :=
  EllObj.isoOfPointedIso (𝟙 _) (toEllipticCurveGeomVariableChangeIso rfl) (by simp) (by simp)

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

/-- On projective models, the identification of the objects of equal Weierstrass equations is the
identification of their models. -/
private theorem eqToHom_total_comp_toEllipticCurveGeomIso_hom {V W : WeierstrassCurve R}
    [V.IsElliptic] [W.IsElliptic] (h : V = W) :
    (eqToHom (toEllObj_congr h)).total ≫ W.toEllipticCurveGeomIso.hom =
      V.toEllipticCurveGeomIso.hom ≫ eqToHom (congrArg projModel h) := by
  subst h
  simp

/-- The identity change of variables induces the identity in `Ell/Spec R`, up to `1 • W = W`. -/
@[simp]
theorem toEllObjVariableChangeIso_one :
    W.toEllObjVariableChangeIso 1 = eqToIso (toEllObj_congr (one_smul _ W)) := by
  refine Iso.ext (EllObj.hom_ext ((cancel_mono W.toEllipticCurveGeomIso.hom).mp ?_))
  rw [toEllObjVariableChangeIso_hom_total, projModelVariableChangeIso_one, eqToIso.hom,
    eqToIso.hom, eqToHom_total_comp_toEllipticCurveGeomIso_hom (one_smul _ W)]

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
      f = eqToHom (toEllObj_congr h.symm) ≫ (W.toEllObjVariableChangeIso C).hom := by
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

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

/-- A change of variables `C` with `C • W = W` induces the identity of `W` in `Ell/Spec R` only if
it is trivial. -/
theorem eqToHom_comp_toEllObjVariableChangeIso_hom_eq_id_iff {C : VariableChange R}
    (h : C • W = W) :
    eqToHom (toEllObj_congr h.symm) ≫ (W.toEllObjVariableChangeIso C).hom = 𝟙 W.toEllObj ↔
      C = 1 := by
  refine ⟨fun hC ↦ ?_, ?_⟩
  · exact (EllObj.Hom.existsUnique_variableChange_of_toEllObj_hom (𝟙 W.toEllObj)).unique
      ⟨h, hC.symm⟩ ⟨one_smul _ W, by simp⟩
  · rintro rfl
    simp

end WeierstrassCurve
