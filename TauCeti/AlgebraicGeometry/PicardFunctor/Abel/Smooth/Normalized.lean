/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Smooth.Birational
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Smooth.HighDegree
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# Smoothness and birationality of the normalized Abel–Jacobi maps

A section `x₀` of a smooth proper family of geometrically connected curves `f : X ⟶ S` identifies
the degree-zero part of the Picard functor with the degree-`d` part, by adding the class of
`d • x₀`. Hence an object `J` representing the degree-zero part also represents the degree-`d`
part, and under this identification the normalized Abel–Jacobi morphism `E ↦ 𝒪(E - d • x₀)` from
`Divᵈ` to `J` is the Abel morphism `E ↦ 𝒪(E)`. The smoothness and birationality theorems for the
Abel morphism therefore hold for the normalized Abel–Jacobi morphism to the Jacobian.

## Main results

* `TauCeti.AlgebraicGeometry.exists_representableBy_abelMorphismOfDegree_eq`: the normalized
  Abel–Jacobi morphism is an Abel morphism.
* `TauCeti.AlgebraicGeometry.smooth_abelJacobiMorphismOfDegree_left_of_field`: for a pointed curve
  of genus `g` over a field, the normalized map is smooth for `d ≥ 2g - 1`.
* `TauCeti.AlgebraicGeometry.isModification_abelJacobiMorphismOfDegree_genus`: it is a
  modification for `d = g`.

## References

* [Stacks Project, Lemma 44.6.7](https://stacks.math.columbia.edu/tag/0BA0).
* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman,
  eds.), Springer, 1986, Section 5.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace TauCeti.AlgebraicGeometry

section Family

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (d : ℕ)

/-- The degree-`d` Picard class of `d • x₀_T`. -/
private noncomputable def basePointClass (T : (Over S)ᵒᵖ) :
    (relativePicardDegreeFppfSubfunctor f d).toFunctor.obj T :=
  (abelMapOfDegreeToPicardDegreeFppf f d).app T (ULift.up
    ⟨_, graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj f hx₀ d T⟩)

private theorem basePointClass_val (T : (Over S)ᵒᵖ) :
    (basePointClass f hx₀ d T).val = (relativePicardToFppfSheafOfMul f).app T
      ((abelMap f).app T (ULift.up ((graphDivisor f).app T (basePoint hx₀ T.unop))) ^ d) := by
  rw [basePointClass, abelMapOfDegreeToPicardDegreeFppf_app_val]
  simp only [← abelMapMonoidHom_apply, map_pow]

private theorem map_basePointClass_val {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T') :
    ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).map φ (basePointClass f hx₀ d T).val =
      (basePointClass f hx₀ d T').val := by
  rw [basePointClass_val, basePointClass_val]
  refine (NatTrans.naturality_apply (relativePicardToFppfSheafOfMul f) φ _).symm.trans
    (congrArg _ ?_)
  have h := relativePicardPresheaf_map_abelMap_app f φ.unop
    ((graphDivisor f).app T (basePoint hx₀ T.unop))
  refine (map_pow ((relativePicardPresheaf f).map φ).hom _ d).trans (congrArg (· ^ d) ?_)
  refine h.trans ?_
  rw [← comp_basePoint hx₀ φ.unop, graphDivisor_app_comp]
  rfl

/-- A section `x₀` of `f` turns a representing object `J` of the degree-zero part of the Picard
functor into a representing object of the degree-`d` part, in such a way that the normalized
Abel–Jacobi morphism `E ↦ 𝒪(E - d • x₀)` becomes the Abel morphism `E ↦ 𝒪(E)`. -/
theorem exists_representableBy_abelMorphismOfDegree_eq {J : Over S}
    (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J) :
    ∃ rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy J,
      ∀ {D : Over S}
        (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D),
        abelMorphismOfDegree f rD rP = abelJacobiMorphismOfDegree f hx₀ hPic rD := by
  let e := relativePicardDegreeZeroFppfSheafIso f ≪≫ relativePicardDegreeTranslateIso f 0 d
    (zero_add _) (basePointClass f hx₀ d (op (Over.mk (𝟙 S))))
  refine ⟨hPic.ofIso e, fun {D} rD ↦ (hPic.ofIso e).homEquiv.injective <| Subtype.ext ?_⟩
  rw [homEquiv_abelMorphismOfDegree]
  -- The representation `hPic.ofIso e` is `hPic` followed by the translation `e`.
  change _ = ((relativePicardDegreeTranslateIso f 0 d (zero_add _) _).hom.app (op D)
    ((relativePicardDegreeZeroFppfSheafIso f).hom.app (op D)
      (hPic.homEquiv (abelJacobiMorphismOfDegree f hx₀ hPic rD)))).val
  rw [relativePicardDegreeTranslateIso_hom_app_val,
    relativePicardDegreeZeroFppfSheafIso_hom_app_val, homEquiv_abelJacobiMorphismOfDegree,
    map_basePointClass_val]
  exact eq_add_of_sub_eq
    (relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app f hx₀
      _).symm

end Family

section Field

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))] {x₀ : Spec (.of k) ⟶ C}
  (hx₀ : x₀ ≫ (C ↘ Spec (.of k)) = 𝟙 _) {d : ℕ} {D J : Over (Spec (.of k))}
  (rD : (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of k)) d).toFunctor.RepresentableBy
    D)
  (hPic : ((relativePicardDegreeZeroFppfSheaf (C ↘ Spec (.of k))).obj ⋙
    forget AddCommGrpCat).RepresentableBy J)

/-- For a pointed smooth proper geometrically connected curve of genus `g` over a field and
`d > 2g - 2`, equivalently `d ≥ 2g - 1`, the normalized Abel–Jacobi map `E ↦ 𝒪(E - d • x₀)` from
effective divisors of degree `d` to the Jacobian is smooth. -/
theorem smooth_abelJacobiMorphismOfDegree_left_of_field
    (hd : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 < d) :
    Smooth (abelJacobiMorphismOfDegree (C ↘ Spec (.of k)) hx₀ hPic rD).left := by
  obtain ⟨rP, h⟩ := exists_representableBy_abelMorphismOfDegree_eq _ hx₀ d hPic
  rw [← h rD]
  exact smooth_abelMorphismOfDegree_left_of_field k rD rP hd

variable {k} in
/-- For a pointed smooth proper geometrically connected curve of genus `g` over a field, with
Jacobian `J`, the normalized Abel–Jacobi map `E ↦ 𝒪(E - g • x₀)` from effective divisors of
degree `g` to `J` is a modification: proper, and an isomorphism over a dense open of `J` with
dense preimage. -/
theorem isModification_abelJacobiMorphismOfDegree_genus (hd : C.genus k = d) :
    IsModification (abelJacobiMorphismOfDegree (C ↘ Spec (.of k)) hx₀ hPic rD).left := by
  obtain ⟨rP, h⟩ := exists_representableBy_abelMorphismOfDegree_eq _ hx₀ d hPic
  let := CommGrpObj.ofRepresentableBy J _ hPic.toMultiplicative
  have : IsSeparated J.hom := isSeparated_of_grpObj J
  rw [← h rD]
  exact isModification_abelMorphismOfDegree_genus rD rP hd

end Field

end TauCeti.AlgebraicGeometry
