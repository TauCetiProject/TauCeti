/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.Naturality
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Picard.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.RationalPoint.IdealSheaf

/-!
# Base change of line bundles on an elliptic Weierstrass curve

Let `W` be an elliptic Weierstrass curve over a field `K`, with projective model `E`. The class of a
line bundle on `E` is determined by its degree `d` and a point `P` of `W`, through
`WeierstrassCurve.projModelPicardAddEquiv : Pic(E) ≃ ℤ × W(K)`, where `𝒪(P)` has coordinates
`(1, P)`. This file computes pullback along morphisms of projective models in these coordinates.

Let `g : E' ⟶ E` exhibit the projective model of an elliptic curve `V` over `L` as the base change
of `E` along `Spec L ⟶ Spec K`, and let `e : W(K) → V(L)` be the corresponding map of points, with
`e O = O`. Then `g^* 𝒪(P) = 𝒪(e P)`, so **`g^*` sends the class `(d, P)` to `(d, e P)`**
(`WeierstrassCurve.projModelPicardAddEquiv_pullback_of_isPullback`): degrees are preserved and
points move by `e`. There are two cases of interest.

* For a homomorphism `f : K →+* L`, pullback along `E_L ⟶ E` sends `(d, P)` to `(d, f P)`
  (`WeierstrassCurve.projModelPicardAddEquiv_pullback_projModelBaseChange`). In particular it is
  injective, and a class on `E_L` comes from `E` exactly when its point does.
* For a curve `W` over a ring `F` and `σ : K →ₐ[F] L`, pullback along the morphism
  `E_L ⟶ E_K` over `Spec σ` sends `(d, P)` to `(d, σ P)`
  (`WeierstrassCurve.projModelPicardAddEquiv_pullback_projModelHomOfAlgHom`). For `K = L` this is
  the Galois action on `Pic(E_K)`.

On `Pic⁰` this says that `P ↦ [𝒪(P - O)]` commutes with base change and with the Galois action
(`WeierstrassCurve.pullback_pointAddEquivPicZero_projModelBaseChange`,
`WeierstrassCurve.pullback_pointAddEquivPicZero_projModelHomOfAlgHom`).

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.3 and III.3.4.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.WeilDivisor

universe u

noncomputable section

attribute [local instance high] Scheme.functionFieldBaseAlgebra

namespace WeierstrassCurve

section Cartesian

variable {K L : Type u} [Field K] [Field L] {W : WeierstrassCurve K} [W.IsElliptic]
  {V : WeierstrassCurve L} [V.IsElliptic] {t : Spec (.of L) ⟶ Spec (.of K)}
  {g : V.projModel ⟶ W.projModel}

/-- **Pullback of the line bundle of a point.** Let `g` exhibit the projective model of `V` as the
base change of that of `W` along `t : Spec L ⟶ Spec K`. If the section of `Q ∈ V(L)` lies over the
section of `P ∈ W(K)`, then `g^* 𝒪(P) = 𝒪(Q)`. -/
theorem pullback_toLineBundleClass_ofPoint_projModelDegreeOnePoint
    (H : IsPullback g V.projModelOver W.projModelOver t) {P : W.toAffine.Point}
    {Q : V.toAffine.Point}
    (h : (V.projModelPointsEquiv.symm Q).val ≫ g = t ≫ (W.projModelPointsEquiv.symm P).val) :
    LineBundleClass.pullback g (SchemeWeilDivisor.toLineBundleClass Fact.out
        (ofPoint (W.projModelDegreeOnePoint P).val)) =
      SchemeWeilDivisor.toLineBundleClass Fact.out (ofPoint (V.projModelDegreeOnePoint Q).val) := by
  obtain ⟨z⟩ : Nonempty (Spec (.of L)) := inferInstance
  refine SchemeWeilDivisor.pullback_toLineBundleClass_ofPoint _ _ H
    (W.projModelPointsEquiv.symm P).property (W.coe_projModelPointsEquiv_symm_apply P _).symm ?_
  rw [← V.coe_projModelPointsEquiv_symm_apply Q z, ← Scheme.Hom.comp_apply, h,
    Scheme.Hom.comp_apply, coe_projModelPointsEquiv_symm_apply]

open scoped Classical in
/-- **Base change in the coordinates `ℤ × W(K)` of the Picard group.** Let `g` exhibit the
projective model of `V` as the base change of that of `W` along `t : Spec L ⟶ Spec K`, and let `e`
be the corresponding map from the points of `W` to those of `V`, with `e O = O`. Then pullback along
`g` sends the class with coordinates `(d, P)` to the one with coordinates `(d, e P)`. -/
theorem projModelPicardAddEquiv_pullback_of_isPullback
    (H : IsPullback g V.projModelOver W.projModelOver t)
    {e : W.toAffine.Point → V.toAffine.Point} (h₀ : e 0 = 0)
    (h : ∀ P, (V.projModelPointsEquiv.symm (e P)).val ≫ g =
      t ≫ (W.projModelPointsEquiv.symm P).val) (c : LineBundleClass W.projModel) :
    V.projModelPicardAddEquiv (.ofMul (LineBundleClass.pullback g c)) =
      ((W.projModelPicardAddEquiv (.ofMul c)).1, e (W.projModelPicardAddEquiv (.ofMul c)).2) := by
  -- The class with coordinates `(n, P)` is `𝒪(P) ⊗ 𝒪(O)^(n - 1)`.
  obtain ⟨⟨n, P⟩, hc⟩ := W.projModelPicardAddEquiv.symm.surjective (.ofMul c)
  rw [← hc, AddEquiv.apply_symm_apply, ← AddEquiv.eq_symm_apply,
    projModelPicardAddEquiv_symm_eq_ofPoint_add, ← h₀]
  rw [projModelPicardAddEquiv_symm_eq_ofPoint_add] at hc
  obtain rfl := Additive.ofMul.symm_apply_eq.2 hc.symm
  simp [LineBundleClass.pullback_mul,
    ← pullback_toLineBundleClass_ofPoint_projModelDegreeOnePoint H (h _)]

/-- **Base change of the class of `𝒪(P - O)`.** In the situation of
`projModelPicardAddEquiv_pullback_of_isPullback`, pullback along `g` sends the class of
`𝒪(P - O)` to that of `𝒪(e P - O)`. -/
theorem pullback_pointAddEquivPicZero_of_isPullback [hK : DecidableEq K] [hL : DecidableEq L]
    (H : IsPullback g V.projModelOver W.projModelOver t)
    {e : W.toAffine.Point → V.toAffine.Point} (h₀ : e 0 = 0)
    (h : ∀ P, (V.projModelPointsEquiv.symm (e P)).val ≫ g =
      t ≫ (W.projModelPointsEquiv.symm P).val) (P : W.toAffine.Point) :
    Additive.ofMul (LineBundleClass.pullback g
        (W.pointAddEquivPicZero P : Additive (LineBundleClass W.projModel)).toMul) =
      V.pointAddEquivPicZero (e P) := by
  obtain rfl : hK = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim _ _
  obtain rfl : hL = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim _ _
  classical
  apply V.projModelPicardAddEquiv.injective
  rw [projModelPicardAddEquiv_pullback_of_isPullback H h₀ h, ofMul_toMul,
    projModelPicardAddEquiv_pointAddEquivPicZero, projModelPicardAddEquiv_pointAddEquivPicZero]

end Cartesian

section BaseChange

variable {K L : Type u} [Field K] [Field L] (W : WeierstrassCurve K) [W.IsElliptic] (f : K →+* L)

open scoped Classical in
/-- **Extension of the base field in the coordinates `ℤ × W(K)`.** Pullback along `E_L ⟶ E` sends
the class with coordinates `(d, P)` to the one with coordinates `(d, f P)`. -/
@[simp]
theorem projModelPicardAddEquiv_pullback_projModelBaseChange (c : LineBundleClass W.projModel) :
    (W.map f).projModelPicardAddEquiv
        (.ofMul (LineBundleClass.pullback (W.projModelBaseChange f) c)) =
      ((W.projModelPicardAddEquiv (.ofMul c)).1,
        (W.projModelPicardAddEquiv (.ofMul c)).2.mapAlong f f.injective) :=
  projModelPicardAddEquiv_pullback_of_isPullback (W.isPullback_projModelBaseChange f)
    (Affine.Point.mapAlong_zero f f.injective)
    (W.projModelPointsEquiv_symm_mapAlong_projModelBaseChange f) c

/-- Pullback along `E_L ⟶ E` sends the class of `𝒪(P - O)` to that of `𝒪(f P - O)`. -/
@[simp]
theorem pullback_pointAddEquivPicZero_projModelBaseChange [DecidableEq K] [DecidableEq L]
    (P : W.toAffine.Point) :
    Additive.ofMul (LineBundleClass.pullback (W.projModelBaseChange f)
        (W.pointAddEquivPicZero P : Additive (LineBundleClass W.projModel)).toMul) =
      (W.map f).pointAddEquivPicZero (P.mapAlong f f.injective) :=
  pullback_pointAddEquivPicZero_of_isPullback (W.isPullback_projModelBaseChange f)
    (Affine.Point.mapAlong_zero f f.injective)
    (W.projModelPointsEquiv_symm_mapAlong_projModelBaseChange f) P

omit [W.IsElliptic] in
/-- **Line bundles on `E` that become isomorphic over an extension field are isomorphic.** This
holds for every Weierstrass curve, elliptic or not. -/
theorem pullback_projModelBaseChange_injective :
    Function.Injective (LineBundleClass.pullback (W.projModelBaseChange f)) :=
  LineBundleClass.pullback_injective (W.isPullback_projModelBaseChange f)

open scoped Classical in
/-- **A line-bundle class on `E_L` comes from `E` exactly when its point comes from `W(K)`.** -/
theorem mem_range_pullback_projModelBaseChange_iff {c : LineBundleClass (W.map f).projModel} :
    c ∈ Set.range (LineBundleClass.pullback (W.projModelBaseChange f)) ↔
      ((W.map f).projModelPicardAddEquiv (.ofMul c)).2 ∈
        Set.range (Affine.Point.mapAlong (W := W) f f.injective) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, congrArg Prod.snd (W.projModelPicardAddEquiv_pullback_projModelBaseChange f a).symm⟩
  · rintro ⟨P, hP⟩
    refine ⟨(W.projModelPicardAddEquiv.symm
      (((W.map f).projModelPicardAddEquiv (.ofMul c)).1, P)).toMul,
      Additive.ofMul.injective ((W.map f).projModelPicardAddEquiv.injective ?_)⟩
    rw [projModelPicardAddEquiv_pullback_projModelBaseChange, ofMul_toMul,
      AddEquiv.apply_symm_apply, hP]

end BaseChange

section AlgHom

/-- **Classes pulled back from the base are invariant.** For a curve `W` over a ring `F` and a
homomorphism `σ : R →ₐ[F] R'` of commutative `F`-algebras, pullback along the morphism
`E_{R'} ⟶ E_R` over `Spec σ` sends the pullback to `E_R` of a class on `E` to its pullback to
`E_{R'}`. For `R = R'` this says that the pullback of a class to `E_R` is fixed by every `σ`. -/
@[simp]
theorem pullback_projModelHomOfAlgHom_pullback_projModelBaseChange {F R R' : Type u} [CommRing F]
    [CommRing R] [CommRing R'] [Algebra F R] [Algebra F R'] (W : WeierstrassCurve F)
    (σ : R →ₐ[F] R') (a : LineBundleClass W.projModel) :
    LineBundleClass.pullback (W.projModelHomOfAlgHom σ)
        (LineBundleClass.pullback (W.projModelBaseChange (algebraMap F R)) a) =
      LineBundleClass.pullback (X := (W⁄R').projModel)
        (W.projModelBaseChange (algebraMap F R')) a :=
  -- `W⁄R` is by definition the curve `W.map (algebraMap F R)` on which base change is defined. The
  -- right side names the scheme as `(W⁄R').projModel`, so that `simp` can apply the lemma again.
  (LineBundleClass.pullback_comp _ _ a).trans
    (congrArg (LineBundleClass.pullback · a) (W.projModelHomOfAlgHom_projModelBaseChange σ))

variable {F : Type*} [CommRing F] {K L : Type u} [Field K] [Field L] [Algebra F K] [Algebra F L]
  (W : WeierstrassCurve F) [(W⁄K).IsElliptic] [(W⁄L).IsElliptic] (σ : K →ₐ[F] L)

open scoped Classical in
/-- **The action of field homomorphisms in the coordinates `ℤ × W(K)`.** For a curve `W` over a ring
`F` and `σ : K →ₐ[F] L`, pullback along the morphism `E_L ⟶ E_K` over `Spec σ` sends the class with
coordinates `(d, P)` to the one with coordinates `(d, σ P)`. For `K = L` this is the Galois action
on `Pic(E_K)`. -/
@[simp]
theorem projModelPicardAddEquiv_pullback_projModelHomOfAlgHom
    (c : LineBundleClass (W⁄K).projModel) :
    (W⁄L).projModelPicardAddEquiv
        (.ofMul (LineBundleClass.pullback (W.projModelHomOfAlgHom σ) c)) =
      (((W⁄K).projModelPicardAddEquiv (.ofMul c)).1,
        Affine.Point.map σ ((W⁄K).projModelPicardAddEquiv (.ofMul c)).2) :=
  projModelPicardAddEquiv_pullback_of_isPullback (W.isPullback_projModelHomOfAlgHom σ) (map_zero _)
    (projModelPointsEquiv_symm_map_projModelHomOfAlgHom W σ) c

/-- **The class of `𝒪(P - O)` is equivariant**: pullback along the morphism `E_L ⟶ E_K` over
`Spec σ` sends it to the class of `𝒪(σ P - O)`. -/
@[simp]
theorem pullback_pointAddEquivPicZero_projModelHomOfAlgHom [DecidableEq K] [DecidableEq L]
    (P : (W⁄K).toAffine.Point) :
    Additive.ofMul (LineBundleClass.pullback (W.projModelHomOfAlgHom σ)
        ((W⁄K).pointAddEquivPicZero P : Additive (LineBundleClass (W⁄K).projModel)).toMul) =
      ((W⁄L).pointAddEquivPicZero (Affine.Point.map σ P) :
        Additive (LineBundleClass (W⁄L).projModel)) :=
  pullback_pointAddEquivPicZero_of_isPullback (W.isPullback_projModelHomOfAlgHom σ) (map_zero _)
    (projModelPointsEquiv_symm_map_projModelHomOfAlgHom W σ) P

end AlgHom

end WeierstrassCurve
