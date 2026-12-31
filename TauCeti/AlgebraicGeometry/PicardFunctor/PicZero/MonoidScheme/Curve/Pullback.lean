/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.Pullback
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.LocallyConstant
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Degree-zero Picard pullback along curve morphisms

Suppose the translation-invariant rigidified Picard functor of a monoid scheme is
represented by a preconnected locally Noetherian scheme. A morphism from a smooth
proper geometrically connected curve family pulls these classes back to classes of degree
zero by `mem_relativePicardDegreeZeroSubfunctor_of_representableBy`.

The map `picardZeroPullback` comes with its inclusion and test-scheme evaluation laws,
including the formula for a pointed morphism in terms of rigidified pullback. When the
degree-zero fppf Picard sheaf is represented by a scheme,
`Functor.RepresentableBy.picardZeroPullbackMap` is the
induced morphism to that scheme, characterized by its `homEquiv` formulas at arbitrary
test schemes and at the universal class. Pullback is compatible with composition by
monoid homomorphisms, and the represented map preserves the monoid laws.

## References

* J. S. Milne, *Jacobian Varieties*, Lemmas 6.8 and 6.9.
-/

public section

open CategoryTheory Limits MonoidalCategory MonObj Opposite Over.Hom
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

noncomputable section

variable {S X : Scheme.{u}} {G P : Over S} [MonObj G]
  {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]
  [IsLocallyNoetherian P.left] [PreconnectedSpace P.left]
  (hRep : Nonempty ((rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P))
  (g : Over.mk f ⟶ G)

private abbrev relativePullback :
    rigidifiedPicardZeroFunctor G ⟶ relativePicardPresheaf f :=
  rigidifiedPicardZeroFunctorι G ≫
    (rigidifiedPicardFunctorIso G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)).hom ≫
    relativePicardPresheafPullback g

/-- A morphism to the monoid scheme pulls its translation-invariant rigidified Picard
classes back to degree-zero relative classes when their representing scheme is preconnected
and locally Noetherian. -/
def picardZeroPullback :
    rigidifiedPicardZeroFunctor G ⟶ relativePicardDegreeZeroFunctor f :=
  have := SmoothOfRelativeDimension.smooth 1 f
  relativePicardDegreeZeroFunctor.lift f (H := 𝟭 _) (relativePullback g)
    (mem_relativePicardDegreeZeroSubfunctor_of_representableBy f hRep.some
      (relativePullback g))

/-- Including the degree-zero pullback into the relative Picard presheaf recovers the
pullback of the relative class associated to each translation-invariant rigidified class. -/
@[reassoc (attr := simp)]
theorem picardZeroPullback_comp_relativePicardDegreeZeroFunctorι :
    picardZeroPullback hRep g ≫ relativePicardDegreeZeroFunctorι f =
      rigidifiedPicardZeroFunctorι G ≫
        (rigidifiedPicardFunctorIso G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)).hom ≫
        relativePicardPresheafPullback g :=
  relativePicardDegreeZeroFunctor.lift_comp_ι' f _ _

/-- The degree-zero map pulls back the relative class of a rigidified class on every test scheme. -/
@[simp]
theorem relativePicardDegreeZeroFunctorι_app_picardZeroPullback
    (T : (Over S)ᵒᵖ) (a : (rigidifiedPicardZeroFunctor G).obj T) :
    (relativePicardDegreeZeroFunctorι f).app T
        ((picardZeroPullback hRep g).app T a) =
      (relativePicardPresheafPullback g).app T
        ((rigidifiedPicardFunctorIso G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)).hom.app T
          ((rigidifiedPicardZeroFunctorι G).app T a)) :=
  relativePicardDegreeZeroFunctorι_app_lift_app f (H := 𝟭 _) _ _ T a

/-- For a pointed morphism, the relative class is also computed by pulling back the
rigidification before passing to the relative Picard group. -/
theorem relativePicardDegreeZeroFunctorι_app_picardZeroPullback_of_pointed
    {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (hg : x₀ ≫ g.left = η[G].left)
    (T : (Over S)ᵒᵖ) (a : (rigidifiedPicardZeroFunctor G).obj T) :
    (relativePicardDegreeZeroFunctorι f).app T
        ((picardZeroPullback hRep g).app T a) =
      (rigidifiedPicardFunctorIso f x₀ hx₀).hom.app T
        ((rigidifiedPicardFunctorPullback hx₀ (η[G].w.trans Over.tensorUnit_hom) g hg).app T
          ((rigidifiedPicardZeroFunctorι G).app T a)) := by
  rw [relativePicardDegreeZeroFunctorι_app_picardZeroPullback]
  have h := rigidifiedPicardFunctorPullback_comp_rigidifiedPicardFunctorIso_hom
    hx₀ (η[G].w.trans Over.tensorUnit_hom) g hg
  exact (congrArg (fun α ↦ α.app T ((rigidifiedPicardZeroFunctorι G).app T a)) h).symm

/-- Pullback to the curve is compatible with pullback along monoid homomorphisms. -/
theorem picardZeroPullback_comp {H Q : Over S} [MonObj H]
    [IsLocallyNoetherian Q.left] [PreconnectedSpace Q.left]
    (hQ : Nonempty ((rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q))
    (h : G ⟶ H) [IsMonHom h] :
    picardZeroPullback hQ (g ≫ h) = rigidifiedPicardZeroFunctorPullback h ≫
      picardZeroPullback hRep g := by
  apply relativePicardDegreeZeroFunctor.hom_ext' f
  simp only [Category.assoc, picardZeroPullback_comp_relativePicardDegreeZeroFunctorι,
    rigidifiedPicardZeroFunctorPullback_comp_ι_assoc,
    rigidifiedPicardFunctorPullback_comp_rigidifiedPicardFunctorIso_hom_assoc,
    relativePicardPresheafPullback_comp]

end

end TauCeti.GroupScheme

namespace CategoryTheory.Functor.RepresentableBy

open TauCeti.GroupScheme

noncomputable section

variable {S X : Scheme.{u}} {G P J : Over S} [MonObj G]
  {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]
  [IsLocallyNoetherian P.left] [PreconnectedSpace P.left]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (g : Over.mk f ⟶ G)
  (hJ : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)

/-- The morphism from the scheme representing translation-invariant rigidified Picard classes of `G`
to the scheme representing the degree-zero fppf Picard sheaf of `f`, induced by a morphism `g`
from the curve family to `G`. -/
def picardZeroPullbackMap : P ⟶ J :=
  hP.homOfNatTrans hJ (Functor.whiskerRight (picardZeroPullback ⟨hP⟩ g) (forget CommGrpCat) ≫
    relativePicardDegreeZeroToFppfSheafOfMul f)

/-- The represented morphism acts on every test point by pulling back the relative class. -/
-- Match the represented point before simplification descends into its components.
@[simp↓]
theorem homEquiv_comp_picardZeroPullbackMap {T : Over S} (a : T ⟶ P) :
    hJ.homEquiv (a ≫ hP.picardZeroPullbackMap g hJ) =
      (relativePicardDegreeZeroToFppfSheafOfMul f).app (op T)
        ((picardZeroPullback ⟨hP⟩ g).app (op T) (hP.homEquiv a)) :=
  hP.homEquiv_comp_homOfNatTrans hJ
    (Functor.whiskerRight (picardZeroPullback ⟨hP⟩ g) (forget CommGrpCat) ≫
      relativePicardDegreeZeroToFppfSheafOfMul f) a

/-- The pullback morphism classifies the image of the universal translation-invariant
rigidified class in the relative degree-zero fppf Picard sheaf. -/
@[simp↓]
theorem homEquiv_picardZeroPullbackMap :
    hJ.homEquiv (hP.picardZeroPullbackMap g hJ) =
      (relativePicardDegreeZeroToFppfSheafOfMul f).app (op P)
        ((picardZeroPullback ⟨hP⟩ g).app (op P) (hP.homEquiv (𝟙 P))) :=
  hP.homEquiv_homOfNatTrans hJ
    (Functor.whiskerRight (picardZeroPullback ⟨hP⟩ g) (forget CommGrpCat) ≫
      relativePicardDegreeZeroToFppfSheafOfMul f)

/-- The represented pullback preserves the monoid structures transported from the
two representing presheaves. -/
theorem isMonHom_picardZeroPullbackMap :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy J _ hJ.toMultiplicative
    IsMonHom (hP.picardZeroPullbackMap g hJ) := by
  let α : ((rigidifiedPicardZeroFunctor G ⋙ forget₂ CommGrpCat GrpCat) ⋙
      forget₂ GrpCat MonCat) ⟶ (((relativePicardDegreeZeroFppfSheaf f).obj ⋙
        AddCommGrpCat.toCommGrp) ⋙ forget₂ CommGrpCat GrpCat ⋙ forget₂ GrpCat MonCat) :=
    Functor.whiskerRight
    (Functor.whiskerRight (picardZeroPullback ⟨hP⟩ g) CommGrpCat.toAddCommGrp ≫
      eqToHom (relativePicardDegreeZeroAddPresheaf_eq f).symm ≫
        relativePicardDegreeZeroToFppfSheaf f)
    (AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat ⋙ forget₂ GrpCat MonCat)
  have heq : hP.homOfNatTrans hJ.toMultiplicative (Functor.whiskerRight α (forget MonCat)) =
      hP.picardZeroPullbackMap g hJ := by
    have hα : Functor.whiskerRight α (forget MonCat) =
        Functor.whiskerRight (picardZeroPullback ⟨hP⟩ g) (forget CommGrpCat) ≫
          relativePicardDegreeZeroToFppfSheafOfMul f :=
      whiskerRight_relativePicardDegreeZeroToFppfSheaf_eq f (picardZeroPullback ⟨hP⟩ g)
    apply hJ.toMultiplicative.homEquiv.injective
    rw [hP.homEquiv_homOfNatTrans]
    have heval : hJ.toMultiplicative.homEquiv (hP.picardZeroPullbackMap g hJ) =
        Multiplicative.ofAdd (hJ.homEquiv (hP.picardZeroPullbackMap g hJ)) :=
      hJ.toMultiplicative_homEquiv' _
    rw [heval, homEquiv_picardZeroPullbackMap]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hα (op P)) (hP.homEquiv (𝟙 P))
  rw [← heq]
  exact Functor.RepresentableBy.isMonHom_homOfNatTrans hP hJ.toMultiplicative α

/-- Composition of represented pullbacks agrees with pullback along the composite
of the curve morphism and the monoid homomorphism. -/
@[reassoc]
theorem rigidifiedPicardZeroPullbackMap_comp_picardZeroPullbackMap {H Q : Over S} [MonObj H]
    [IsLocallyNoetherian Q.left] [PreconnectedSpace Q.left]
    (hQ : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy Q)
    (h : G ⟶ H) [IsMonHom h] :
    hP.rigidifiedPicardZeroPullbackMap hQ h ≫ hP.picardZeroPullbackMap g hJ =
      hQ.picardZeroPullbackMap (g ≫ h) hJ := by
  rw [rigidifiedPicardZeroPullbackMap_def, picardZeroPullbackMap, picardZeroPullbackMap,
    picardZeroPullback_comp ⟨hP⟩ g ⟨hQ⟩ h, Functor.whiskerRight_comp, Category.assoc]
  exact (hQ.homOfNatTrans_comp hP hJ _ _).symm

end

end CategoryTheory.Functor.RepresentableBy
