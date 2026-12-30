/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AffineSection
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic

/-!
# The isomorphism of elliptic curves given by a change of variables

Let `W` and `W'` be elliptic Weierstrass curves over a commutative ring `R` and `C` a change of
variables with `C • W = W'`. This file gives the isomorphism from the elliptic curve
`W'.toEllipticCurveGeom` over `Spec R` to `W.toEllipticCurveGeom` that `C` induces,
`WeierstrassCurve.toEllipticCurveGeomVariableChangeIso`. On projective models it is the coordinate
substitution `WeierstrassCurve.projModelVariableChangeIso`. It lies over `Spec R`, preserves the
zero sections, commutes with multiplication by every integer, and, for `C = (u, r, s, t)`, carries
the section `[x : y : 1]` to `[u²x + r : u³y + u²sx + t : 1]`.

## Main definitions and results

* `WeierstrassCurve.toEllipticCurveGeomVariableChangeIso`: the isomorphism.
* `WeierstrassCurve.toEllipticCurveGeomVariableChangeIso_hom_structureMap` and
  `WeierstrassCurve.zero_toEllipticCurveGeomVariableChangeIso_hom`: it is an isomorphism of pointed
  schemes over `Spec R`.
* `WeierstrassCurve.exists_eq_toEllipticCurveGeomVariableChangeIso_hom`: every isomorphism of
  pointed schemes over `Spec R` is of this form.
* `WeierstrassCurve.mulBy_left_toEllipticCurveGeomVariableChangeIso_hom`: it commutes with
  multiplication by integers.
* `WeierstrassCurve.toEllipticCurveGeomVariableChangeIso_negVariableChange_hom`: for the change of
  variables `[-1]` it is the negation morphism.
* `WeierstrassCurve.affineSection_left_toEllipticCurveGeomVariableChangeIso_hom`: its effect on a
  section given by affine coordinates.
* `WeierstrassCurve.pointsPullback_affineSection_of_smul_eq`: the pullback along it of a section
  given by affine coordinates.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1,
  for changes of Weierstrass coordinates.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] {W W' : WeierstrassCurve R} [W.IsElliptic] [W'.IsElliptic]
  {C : VariableChange R}

/-- **The isomorphism of elliptic curves given by a change of variables** `C` with `C • W = W'`,
from the elliptic curve of `W'` over `Spec R` to that of `W`. -/
noncomputable def toEllipticCurveGeomVariableChangeIso (hC : C • W = W') :
    W'.toEllipticCurveGeom.carrier ≅ W.toEllipticCurveGeom.carrier :=
  W'.toEllipticCurveGeomIso ≪≫ eqToIso (congrArg projModel hC.symm) ≪≫
    W.projModelVariableChangeIso C ≪≫ W.toEllipticCurveGeomIso.symm

/-- On projective models, `toEllipticCurveGeomVariableChangeIso` is the coordinate substitution
`projModelVariableChangeIso`. -/
@[reassoc (attr := simp)]
theorem toEllipticCurveGeomVariableChangeIso_hom_toEllipticCurveGeomIso_hom (hC : C • W = W') :
    (toEllipticCurveGeomVariableChangeIso hC).hom ≫ W.toEllipticCurveGeomIso.hom =
      W'.toEllipticCurveGeomIso.hom ≫ eqToHom (congrArg projModel hC.symm) ≫
        (W.projModelVariableChangeIso C).hom := by
  simp [toEllipticCurveGeomVariableChangeIso]

/-- `toEllipticCurveGeomVariableChangeIso` lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem toEllipticCurveGeomVariableChangeIso_hom_structureMap (hC : C • W = W') :
    (toEllipticCurveGeomVariableChangeIso hC).hom ≫ W.toEllipticCurveGeom.structureMap =
      W'.toEllipticCurveGeom.structureMap := by
  rw [← toEllipticCurveGeomIso_hom_projModelOver,
    toEllipticCurveGeomVariableChangeIso_hom_toEllipticCurveGeomIso_hom_assoc,
    projModelVariableChangeIso_hom_projModelOver, eqToHom_projModelOver hC.symm,
    toEllipticCurveGeomIso_hom_projModelOver]

/-- `toEllipticCurveGeomVariableChangeIso` preserves the zero sections. -/
@[reassoc (attr := simp)]
theorem zero_toEllipticCurveGeomVariableChangeIso_hom (hC : C • W = W') :
    W'.toEllipticCurveGeom.zero ≫ (toEllipticCurveGeomVariableChangeIso hC).hom =
      W.toEllipticCurveGeom.zero := by
  rw [← cancel_mono W.toEllipticCurveGeomIso.hom, Category.assoc,
    toEllipticCurveGeomVariableChangeIso_hom_toEllipticCurveGeomIso_hom,
    zero_toEllipticCurveGeomIso_hom_assoc, projModelZero_eqToHom_assoc hC.symm,
    projModelZero_projModelVariableChangeIso_hom, zero_toEllipticCurveGeomIso_hom]

/-- **Pointed isomorphisms are changes of variables.** Every isomorphism over `Spec R` between the
elliptic curves of `W'` and `W` which preserves the zero sections is given by a change of variables
`C` with `C • W = W'`. -/
theorem exists_eq_toEllipticCurveGeomVariableChangeIso_hom
    (e : W'.toEllipticCurveGeom.carrier ≅ W.toEllipticCurveGeom.carrier)
    (he : e.hom ≫ W.toEllipticCurveGeom.structureMap = W'.toEllipticCurveGeom.structureMap)
    (h0 : W'.toEllipticCurveGeom.zero ≫ e.hom = W.toEllipticCurveGeom.zero) :
    ∃ (C : VariableChange R) (hC : C • W = W'),
      e.hom = (toEllipticCurveGeomVariableChangeIso hC).hom := by
  obtain ⟨C, ⟨hC, h⟩, -⟩ := existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom
    (W'.toEllipticCurveGeomIso.symm ≪≫ e ≪≫ W.toEllipticCurveGeomIso)
    (by rw [← cancel_epi W'.toEllipticCurveGeomIso.hom]; simp [he])
    (by
      rw [← W'.zero_toEllipticCurveGeomIso_hom, ← W.zero_toEllipticCurveGeomIso_hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
        reassoc_of% h0])
  refine ⟨C, hC, (cancel_mono W.toEllipticCurveGeomIso.hom).mp ?_⟩
  rw [toEllipticCurveGeomVariableChangeIso_hom_toEllipticCurveGeomIso_hom, ← h]
  simp

/-- `toEllipticCurveGeomVariableChangeIso` commutes with multiplication by every integer. -/
@[reassoc]
theorem mulBy_left_toEllipticCurveGeomVariableChangeIso_hom (hC : C • W = W') (m : ℤ) :
    (W'.toEllipticCurveGeom.mulBy m).left ≫ (toEllipticCurveGeomVariableChangeIso hC).hom =
      (toEllipticCurveGeomVariableChangeIso hC).hom ≫ (W.toEllipticCurveGeom.mulBy m).left :=
  EllipticCurveGeom.mulBy_left_comp_of_isPullback (f := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨by simp⟩) (by simp) m

/-- **The change of variables `[-1]` induces the negation morphism.** The isomorphism given by
`negVariableChange W`, which fixes `W`, is the negation morphism of the elliptic curve of `W`. -/
@[simp]
theorem toEllipticCurveGeomVariableChangeIso_negVariableChange_hom :
    (toEllipticCurveGeomVariableChangeIso W.negVariableChange_smul_self).hom =
      W.toEllipticCurveGeom.neg := by
  rw [← cancel_mono W.toEllipticCurveGeomIso.hom,
    toEllipticCurveGeomVariableChangeIso_hom_toEllipticCurveGeomIso_hom,
    neg_toEllipticCurveGeomIso_hom, projModelNeg_def]

-- Not `@[simp]`: `simp` rewrites its left side with `affineSection_left` first.
/-- For `C = (u, r, s, t)`, `toEllipticCurveGeomVariableChangeIso` carries the section
`[x : y : 1]` to the section `[u²x + r : u³y + u²sx + t : 1]`. -/
@[reassoc]
theorem affineSection_left_toEllipticCurveGeomVariableChangeIso_hom (hC : C • W = W') {x y : R}
    (h : W'.toAffine.Equation x y) :
    (W'.affineSection h).left ≫ (toEllipticCurveGeomVariableChangeIso hC).hom =
      (W.affineSection ((Affine.variableChange_equation W C x y).mpr (hC ▸ h))).left := by
  subst hC
  rw [← cancel_mono W.toEllipticCurveGeomIso.hom, Category.assoc,
    toEllipticCurveGeomVariableChangeIso_hom_toEllipticCurveGeomIso_hom]
  simp

/-- **Change of variables for a section given by coordinates.** If `C • W = W'` for
`C = (u, r, s, t)`, the section `[x : y : 1]` of `W` pulls back along
`toEllipticCurveGeomVariableChangeIso` to the section `[x' : y' : 1]` of `W'` with
`x = u²x' + r` and `y = u³y' + u²sx' + t`. -/
theorem pointsPullback_affineSection_of_smul_eq (hC : C • W = W') {x y x' y' : R}
    (h : W.toAffine.Equation x y) (h' : W'.toAffine.Equation x' y') (hx : C.u ^ 2 * x' + C.r = x)
    (hy : C.u ^ 3 * y' + C.u ^ 2 * C.s * x' + C.t = y) :
    EllipticCurveGeom.pointsPullback (f := 𝟙 _) (g := (toEllipticCurveGeomVariableChangeIso hC).hom)
      (.of_horiz_isIso ⟨by simp⟩) (by simp) (W.affineSection h) = W'.affineSection h' := by
  subst hx hy
  refine ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr ?_).symm
  rw [affineSection_left_toEllipticCurveGeomVariableChangeIso_hom, Category.id_comp]

end WeierstrassCurve
