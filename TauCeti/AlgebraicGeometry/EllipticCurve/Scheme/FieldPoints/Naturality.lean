/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Hom

/-!
# Naturality of the field-points dictionary

For an elliptic Weierstrass equation, the identification of sections of its projective model
with equation-level points commutes with field extension. The comparison uses the actual
base-change morphism of projective models, so it applies to arbitrary field embeddings,
including inseparable extensions and field endomorphisms.

For a curve `W` over a base ring `F` and an `F`-algebra homomorphism `σ : K → L`, the same holds for
the morphism from the model of `W⁄L` to that of `W⁄K` over `Spec σ` and the action of `σ` on
coordinates (`projModelPointsEquiv_symm_map_projModelHomOfAlgHom`). For `K = L` this is the Galois
action.

The corresponding comparison for the scheme-theoretic group of points and its torsion
identifies geometric base change with transport of affine coordinates. This lets constructions
on torsion points be compared over different fields without unfolding either dictionary.

The dictionary also commutes with changes of variables over a fixed field
(`projModelPointsEquiv_symm_projModelVariableChangeIso_hom`).

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {K L : Type u} [Field K] [Field L] (W : WeierstrassCurve K) [W.IsElliptic]
  (f : K →+* L)

/-- The section of a point on a transformed equation, followed by the change of variables
on projective models, is the section of the corresponding point on the original equation. -/
@[reassoc (attr := simp)]
theorem projModelPointsEquiv_symm_projModelVariableChangeIso_hom (C : VariableChange K)
    (P : (C • W).toAffine.Point) :
    ((C • W).projModelPointsEquiv.symm P).val ≫ (W.projModelVariableChangeIso C).hom =
      (W.projModelPointsEquiv.symm (Affine.Point.equivVariableChange W C P)).val := by
  cases P with
  | zero =>
    simp only [← Affine.Point.zero_def, Affine.Point.equivVariableChange_zero,
      projModelPointsEquiv_symm_zero]
    exact W.projModelZero_projModelVariableChangeIso_hom C
  | some x y h =>
    rw [Affine.Point.equivVariableChange_some,
      (C • W).projModelPointsEquiv.symm_apply_eq.mpr
        ((C • W).projModelPointsEquiv_projModelAffinePoint h).symm,
      W.projModelPointsEquiv.symm_apply_eq.mpr (W.projModelPointsEquiv_projModelAffinePoint
        ((Affine.variableChange_nonsingular W C x y).mpr h)).symm]
    exact W.projModelAffinePoint_projModelVariableChangeIso_hom C h.1

/-- The section associated to a field-valued point is natural under a field embedding:
transporting coordinates and then projecting to the original model agrees with extending
the original section along `Spec f`. -/
@[reassoc (attr := simp)]
theorem projModelPointsEquiv_symm_mapAlong_projModelBaseChange (P : W.toAffine.Point) :
    ((W.map f).projModelPointsEquiv.symm (P.mapAlong f f.injective)).val ≫
        W.projModelBaseChange f =
      Spec.map (CommRingCat.ofHom f) ≫ (W.projModelPointsEquiv.symm P).val := by
  classical
  cases P with
  | zero =>
    simp only [← Affine.Point.zero_def, Affine.Point.mapAlong_zero,
      projModelPointsEquiv_symm_zero]
    exact W.projModelZero_projModelBaseChange f
  | some x y h =>
    rw [Affine.Point.mapAlong_some,
      ← (W.map f).projModelPointsEquiv_projModelAffinePoint
        ((Affine.map_nonsingular W.toAffine f.injective x y).mpr h),
      ← W.projModelPointsEquiv_projModelAffinePoint h,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact W.projModelAffinePoint_projModelBaseChange f h.1

/-- Compatible sections of two projective Weierstrass models correspond to points whose
coordinates are carried along the field embedding. This is naturality of
`projModelPointsEquiv`, expressed without choosing a model for the pullback section. -/
theorem projModelPointsEquiv_eq_mapAlong_of_comp_eq
    (P : {p : Spec (.of K) ⟶ W.projModel // p ≫ W.projModelOver = 𝟙 _})
    (Q : {q : Spec (.of L) ⟶ (W.map f).projModel //
      q ≫ (W.map f).projModelOver = 𝟙 _})
    (hQ : Q.val ≫ W.projModelBaseChange f = Spec.map (CommRingCat.ofHom f) ≫ P.val) :
    (W.map f).projModelPointsEquiv Q =
      (W.projModelPointsEquiv P).mapAlong f f.injective := by
  apply (W.map f).projModelPointsEquiv.symm.injective
  simp only [Equiv.symm_apply_apply]
  apply Subtype.ext
  apply (W.isPullback_projModelBaseChange f).hom_ext
  · rw [hQ, projModelPointsEquiv_symm_mapAlong_projModelBaseChange, Equiv.symm_apply_apply]
  · exact Q.property.trans ((W.map f).projModelPointsEquiv.symm _).property.symm

variable [DecidableEq K] [DecidableEq L]

/-- **The section associated to a point is equivariant for algebra homomorphisms.** Let `W` be a
curve over a ring `F` and `σ : K →ₐ[F] L` a homomorphism of fields over `F`. The section of `σ P`,
followed by the morphism of projective models `projModel (W⁄L) ⟶ projModel (W⁄K)` over `Spec σ`, is
the section of `P` extended along `Spec σ`. For `K = L` this describes the Galois action. -/
@[reassoc (attr := simp)]
theorem projModelPointsEquiv_symm_map_projModelHomOfAlgHom {F : Type*} [CommRing F] [Algebra F K]
    [Algebra F L] (W : WeierstrassCurve F) [(W⁄K).IsElliptic] [(W⁄L).IsElliptic] (σ : K →ₐ[F] L)
    (P : (W⁄K).toAffine.Point) :
    ((W⁄L).projModelPointsEquiv.symm (Affine.Point.map σ P)).val ≫ W.projModelHomOfAlgHom σ =
      Spec.map (CommRingCat.ofHom (σ : K →+* L)) ≫ ((W⁄K).projModelPointsEquiv.symm P).val := by
  -- Generalise the curve `W⁄L = (W⁄K).map σ`, so that the identification can be eliminated.
  have key (V : WeierstrassCurve L) [V.IsElliptic] (h : (W⁄K).map (σ : K →+* L) = V) :
      (V.projModelPointsEquiv.symm (cast (congrArg (fun V : WeierstrassCurve L ↦
        V.toAffine.Point) h) (P.mapAlong (σ : K →+* L) (σ : K →+* L).injective))).val ≫
          projModelHom (σ : K →+* L) 1 ((one_smul _ _).trans h) =
        Spec.map (CommRingCat.ofHom (σ : K →+* L)) ≫
          ((W⁄K).projModelPointsEquiv.symm P).val := by
    subst h
    rw [projModelHom_one, cast_eq, projModelPointsEquiv_symm_mapAlong_projModelBaseChange]
  rw [Affine.Point.map_eq_cast_mapAlong, projModelHomOfAlgHom_def]
  exact key _ (W.map_baseChange σ)

/-- For compatible points on the geometric elliptic curves attached to two equations,
the group-valued dictionary commutes with the field embedding. -/
theorem toAdd_toEllipticCurveGeomPointsMulEquiv_eq_mapAlong_of_comp_eq
    (P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (toEllipticCurveGeom W).structureMap)
    (Q : 𝟙_ (Over (Spec (.of L))) ⟶ Over.mk (toEllipticCurveGeom (W.map f)).structureMap)
    (hQ : Q.left ≫ (toEllipticCurveGeomIso (W.map f)).hom ≫ W.projModelBaseChange f ≫
        (toEllipticCurveGeomIso W).inv = Spec.map (CommRingCat.ofHom f) ≫ P.left) :
    ((W.map f).toEllipticCurveGeomPointsMulEquiv Q).toAdd =
      (W.toEllipticCurveGeomPointsMulEquiv P).toAdd.mapAlong f f.injective := by
  rw [toAdd_toEllipticCurveGeomPointsMulEquiv, toAdd_toEllipticCurveGeomPointsMulEquiv]
  apply W.projModelPointsEquiv_eq_mapAlong_of_comp_eq f
  simpa using congrArg (fun g ↦ g ≫ (toEllipticCurveGeomIso W).hom) hQ

/-- Base change of the group of points corresponds to transport of affine coordinates
under `toEllipticCurveGeomPointsMulEquiv`. -/
@[simp]
theorem toEllipticCurveGeomPointsMulEquiv_pointsPullback
    (P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (toEllipticCurveGeom W).structureMap) :
    (W.map f).toEllipticCurveGeomPointsMulEquiv
      (EllipticCurveGeom.pointsPullback
        (W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange f)
        (W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange f) P) =
      .ofAdd ((W.toEllipticCurveGeomPointsMulEquiv P).toAdd.mapAlong f f.injective) := by
  apply Multiplicative.toAdd.injective
  exact W.toAdd_toEllipticCurveGeomPointsMulEquiv_eq_mapAlong_of_comp_eq f P _
    (EllipticCurveGeom.pointsPullback_left_comp _ _ P)

/-- On scheme-theoretic torsion, compatible field-valued points correspond to torsion
points with coordinates carried along the field embedding. This holds for every integer
level, without any invertibility or separability hypothesis. -/
theorem coe_toAdd_toEllipticCurveGeomTorsionPointsMulEquiv_eq_mapAlong_of_comp_eq
    (n : ℤ)
    (P : 𝟙_ (Over (Spec (.of K))) ⟶ ((toEllipticCurveGeom W).torsion n).X)
    (Q : 𝟙_ (Over (Spec (.of L))) ⟶ ((toEllipticCurveGeom (W.map f)).torsion n).X)
    (hQ : Q.left ≫ EllipticCurveGeom.torsionMap n
        (W.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange f)
        (W.zero_toEllipticCurveGeomIso_hom_projModelBaseChange f) =
      Spec.map (CommRingCat.ofHom f) ≫ P.left) :
    (((W.map f).toEllipticCurveGeomTorsionPointsMulEquiv n Q).toAdd :
        (W.map f).toAffine.Point) =
      ((W.toEllipticCurveGeomTorsionPointsMulEquiv n P).toAdd : W.toAffine.Point).mapAlong
        f f.injective := by
  simp only [toAdd_toEllipticCurveGeomTorsionPointsMulEquiv]
  apply W.toAdd_toEllipticCurveGeomPointsMulEquiv_eq_mapAlong_of_comp_eq f
  simpa only [Over.comp_left, Category.assoc,
    EllipticCurveGeom.torsionMap_torsionι] using
    congrArg (fun g ↦ g ≫ ((toEllipticCurveGeom W).torsionι n).left) hQ

end WeierstrassCurve
