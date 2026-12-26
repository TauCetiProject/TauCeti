/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Trivialization
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Subfunctor.Representable
import TauCeti.CategoryTheory.Yoneda

/-!
# Translating Picard components to degree zero by a base point

Let `f : X ⟶ S` be a smooth proper geometrically connected family of curves with a section `x₀`.
The class of `𝒪(d x₀)` is a section of `Picᵈ_{X/S}`, and translation by it identifies `Picᵈ_{X/S}`
with any scheme `J` representing the degree-zero Picard sheaf, such as the Jacobian:
`L ↦ L(-d x₀)`. This isomorphism carries the Abel morphism `D ↦ 𝒪(D)` to the normalized
Abel–Jacobi morphism `D ↦ 𝒪(D - d x₀)`.

The normalized morphism is also described in low degrees: on divisors of degree zero it is trivial,
and on divisors of degree one, represented by the curve, it is the Abel–Jacobi morphism
`x ↦ 𝒪(x - x₀)` of the curve.

## Main declarations

* `TauCeti.AlgebraicGeometry.picardComponentBasePoint`: the section of `Picᵈ_{X/S}` given by the
  class of `𝒪(d x₀)`;
* `TauCeti.AlgebraicGeometry.picardComponentIsoOfBasePoint`: the isomorphism `L ↦ L(-d x₀)` from
  `Picᵈ_{X/S}` to a scheme representing the degree-zero Picard sheaf, described on points by
  `relativePicardDegreeZeroFppfSheafι_app_homEquiv_comp_picardComponentIsoOfBasePoint_hom`;
* `TauCeti.AlgebraicGeometry.abelMorphismOfDegree_comp_picardComponentIsoOfBasePoint_hom`: this
  isomorphism carries the Abel morphism to the normalized Abel–Jacobi morphism;
* `TauCeti.AlgebraicGeometry.abelJacobiMorphismOfDegree_curveDegreeOneRepresentableBy`: in degree
  one the normalized Abel–Jacobi morphism is the Abel–Jacobi morphism of the curve.

## References

* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman,
  eds.), Springer, 1986, Sections 4 and 5 (the maps `D ↦ 𝒪(D - d P)` from `Symᵈ X` to the
  Jacobian).
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

section BasePoint

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (d : ℕ) [HasPicardComponent f d]

/-- The section of `Picᵈ_{X/S}` given by the class of `𝒪(d x₀)`, for a section `x₀` of the
curve. -/
def picardComponentBasePoint : 𝟙_ (Over S) ⟶ picardComponent f d :=
  (picardComponentRepresentableBy f d).homEquiv.symm
    ((abelMapOfDegreeToPicardDegreeFppf f d).app (op (𝟙_ (Over S))) (ULift.up
      ⟨_, graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj f hx₀ d
        (op (𝟙_ (Over S)))⟩))

/-- Over a test scheme `T`, the section `picardComponentBasePoint` is the class of `d` times the
divisor of the base point on `X_T`. -/
theorem homEquiv_toUnit_comp_picardComponentBasePoint_val (T : Over S) :
    ((picardComponentRepresentableBy f d).homEquiv
        (toUnit T ≫ picardComponentBasePoint f hx₀ d)).val =
      ((abelMapOfDegreeToPicardDegreeFppf f d).app (op T) (ULift.up
        ⟨_, graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj f hx₀ d
          (op T)⟩)).val := by
  rw [(picardComponentRepresentableBy f d).homEquiv_comp_val, picardComponentBasePoint,
    Equiv.apply_symm_apply]
  refine (relativePicardFppfSheaf_map_abelMapOfDegreeToPicardDegreeFppf_app f (toUnit T).op
    _).trans ?_
  rw [relativeEffectiveCartierDegreeSubfunctor_map_pow_basePoint]

variable [HasPicardComponent f 0] {J : Over S}
  (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)

/-- **Translation to degree zero by a base point.** For a section `x₀` of the curve, the
isomorphism `L ↦ L(-d x₀)` from `Picᵈ_{X/S}` to a scheme `J` representing the degree-zero Picard
sheaf, such as the Jacobian. -/
def picardComponentIsoOfBasePoint : picardComponent f d ≅ J :=
  (picardComponentTrivialization (picardComponentBasePoint f hx₀ d)).symm ≪≫
    (picardComponentZeroRepresentableBy f).uniqueUpToIso hPic

/-- On points, `picardComponentIsoOfBasePoint` subtracts the class of `d x₀`. -/
theorem relativePicardDegreeZeroFppfSheafι_app_homEquiv_comp_picardComponentIsoOfBasePoint_hom
    {T : Over S} (a : T ⟶ picardComponent f d) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app (op T)
        (hPic.homEquiv (a ≫ (picardComponentIsoOfBasePoint f hx₀ d hPic).hom)) =
      ((picardComponentRepresentableBy f d).homEquiv a).val -
        ((picardComponentRepresentableBy f d).homEquiv
          (toUnit T ≫ picardComponentBasePoint f hx₀ d)).val := by
  let t := picardComponentTrivialization (picardComponentBasePoint f hx₀ d)
  have h : a ≫ (picardComponentIsoOfBasePoint f hx₀ d hPic).hom =
      (a ≫ t.inv) ≫ ((picardComponentZeroRepresentableBy f).uniqueUpToIso hPic).hom := by
    simp only [picardComponentIsoOfBasePoint, Iso.trans_hom, Iso.symm_hom, Category.assoc, t]
  have ht := picardComponentRepresentableBy_homEquiv_comp_picardComponentTrivialization_hom_val
    (picardComponentBasePoint f hx₀ d) (a ≫ t.inv)
  rw [Category.assoc, t.inv_hom_id, Category.comp_id] at ht
  rw [h, hPic.homEquiv_comp, Functor.RepresentableBy.homEquiv_uniqueUpToIso_hom,
    ← (picardComponentZeroRepresentableBy f).homEquiv_eq]
  exact (relativePicardDegreeZeroFppfSheafι_hom_app_picardComponentZeroRepresentableBy_homEquiv
    f _).trans (eq_sub_of_add_eq ht.symm)

/-- **Translation by the base point normalizes the Abel morphism.** The class of `𝒪(D)`, translated
to degree zero by `L ↦ L(-d x₀)`, is the normalized class of `𝒪(D - d x₀)`. -/
@[reassoc (attr := simp)]
theorem abelMorphismOfDegree_comp_picardComponentIsoOfBasePoint_hom {D : Over S}
    (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D) :
    abelMorphismOfDegree f rD (picardComponentRepresentableBy f d) ≫
        (picardComponentIsoOfBasePoint f hx₀ d hPic).hom =
      abelJacobiMorphismOfDegree f hx₀ hPic rD := by
  apply hPic.homEquiv.injective
  apply Sheaf.injective_app_of_mono (relativePicardDegreeZeroFppfSheafι f) (op D)
  refine (relativePicardDegreeZeroFppfSheafι_app_homEquiv_comp_picardComponentIsoOfBasePoint_hom
    f hx₀ d hPic _).trans ?_
  rw [homEquiv_abelJacobiMorphismOfDegree, homEquiv_toUnit_comp_picardComponentBasePoint_val,
    homEquiv_abelMorphismOfDegree]
  exact (relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app f hx₀
    (rD.homEquiv (𝟙 D))).symm

omit [HasPicardComponent f 0] in
/-- The normalized Abel–Jacobi morphism does not depend on the representation of the divisors,
up to the unique isomorphism. -/
theorem uniqueUpToIso_hom_comp_abelJacobiMorphismOfDegree {d : ℕ} {D D' : Over S}
    (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)
    (rD' : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D') :
    (rD.uniqueUpToIso rD').hom ≫ abelJacobiMorphismOfDegree f hx₀ hPic rD' =
      abelJacobiMorphismOfDegree f hx₀ hPic rD := by
  apply hPic.homEquiv.injective
  rw [homEquiv_comp_abelJacobiMorphismOfDegree, homEquiv_abelJacobiMorphismOfDegree]
  congr 1
  exact congrArg ULift.up (rD.homEquiv_uniqueUpToIso_hom rD')

omit [HasPicardComponent f 0] in
/-- The normalized Abel–Jacobi morphism on divisors of degree one, represented by the curve, is the
Abel–Jacobi morphism of the curve. -/
theorem abelJacobiMorphismOfDegree_curveDegreeOneRepresentableBy :
    abelJacobiMorphismOfDegree f hx₀ hPic (curveDegreeOneRepresentableBy f) =
      abelJacobi f hx₀ hPic := by
  apply hPic.homEquiv.injective
  rw [homEquiv_abelJacobiMorphismOfDegree, homEquiv_abelJacobi,
    ← abelJacobiMapOfDegreeToPicZeroFppf_one_app_graphDivisorDegreeOne]
  exact congrArg (fun D ↦ (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ 1).app _ (ULift.up D))
    (curveDegreeOneRepresentableBy_homEquiv f (𝟙 _))

omit [HasPicardComponent f 0] in
/-- The normalized Abel–Jacobi morphism on divisors of degree zero is trivial: the only such divisor
is empty. -/
theorem homEquiv_abelJacobiMorphismOfDegree_zero {D : Over S}
    (rD : (relativeEffectiveCartierDegreeSubfunctor f 0).toFunctor.RepresentableBy D) :
    hPic.homEquiv (abelJacobiMorphismOfDegree f hx₀ hPic rD) = 0 := by
  apply Sheaf.injective_app_of_mono (relativePicardDegreeZeroFppfSheafι f) (op D)
  rw [homEquiv_abelJacobiMorphismOfDegree]
  refine (relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app f hx₀
    (rD.homEquiv (𝟙 D))).trans ?_
  rw [Subsingleton.elim (rD.homEquiv (𝟙 D)) ⟨_,
    graphDivisor_basePoint_pow_mem_relativeEffectiveCartierDegreeSubfunctor_obj f hx₀ 0 (op D)⟩,
    sub_self]
  exact (map_zero ((relativePicardDegreeZeroFppfSheafι f).hom.app (op D)).hom).symm

end BasePoint

end

end TauCeti.AlgebraicGeometry
