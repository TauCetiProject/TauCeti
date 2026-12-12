/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.LocallyConstant

/-!
# Degree-zero Picard pullback along pointed curve morphisms

Suppose the translation-invariant rigidified Picard functor of a monoid scheme is
represented by a preconnected locally Noetherian scheme. A pointed morphism from a smooth
proper geometrically connected curve family pulls these classes back to classes of degree
zero. The pullback of the universal class has locally constant degree on the representing
scheme. Its value at the point representing the trivial class is zero.

## References

* J. S. Milne, *Jacobian Varieties*, Lemmas 6.8 and 6.9.
-/

public section

open CategoryTheory Limits MonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- On a preconnected locally Noetherian test scheme, the relative Picard degree at one
field-valued point determines the degree at every other field-valued point. -/
theorem relativePicardFiberDegree_eq_of_preconnected {T : Over S}
    [IsLocallyNoetherian T.left] [PreconnectedSpace T.left]
    (c : (relativePicardPresheaf f).obj (op T)) {K L : Type u} [Field K] [Field L]
    (x : Spec (.of K) ⟶ T.left) (y : Spec (.of L) ⟶ T.left) :
    relativePicardFiberDegree f x c = relativePicardFiberDegree f y c := by
  obtain ⟨d, hd⟩ := exists_locallyConstant_relativePicardFiberDegree_of_isLocallyNoetherian f T c
  rw [hd K x (IsLocalRing.closedPoint K), hd L y (IsLocalRing.closedPoint L)]
  exact d.apply_eq_of_preconnectedSpace _ _

/-- A group-valued presheaf represented by a preconnected locally Noetherian test scheme maps
into degree zero under any morphism to the relative Picard presheaf of a smooth proper curve
family. -/
theorem mem_relativePicardDegreeZeroSubfunctor_of_representableBy
    {F : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1}} {P : Over S}
    [IsLocallyNoetherian P.left] [PreconnectedSpace P.left]
    (hP : (F ⋙ forget CommGrpCat).RepresentableBy P)
    (α : F ⟶ relativePicardPresheaf f) (T : (Over S)ᵒᵖ) (a : F.obj T) :
    α.app T a ∈ (relativePicardDegreeZeroSubfunctor f).obj T := by
  let U : Over S := Over.mk (𝟙 S)
  let e : U ⟶ P := hP.homEquiv.symm (1 : F.obj (op U))
  let c : F.obj (op P) := hP.homEquiv (𝟙 P)
  have hmap (V : Over S) (g : V ⟶ P) :
      F.map g.op c = hP.homEquiv g :=
    (hP.homEquiv_eq g).symm
  have htrivial : (relativePicardPresheaf f).map e.op (α.app (op P) c) = 1 := by
    rw [← NatTrans.naturality_apply α e.op, hmap]
    exact (congrArg (α.app (op U)) (hP.homEquiv.apply_symm_apply _)).trans (map_one _)
  rw [mem_relativePicardDegreeZeroSubfunctor_obj_iff]
  intro L _ _ y
  let s : Spec (.of L) ⟶ U.left := y ≫ T.unop.hom
  have hzero : relativePicardFiberDegree f (s ≫ e.left) (α.app (op P) c) = 0 := by
    have h := relativePicardFiberDegree_map f (T := op P) (T' := op U)
      e.op s (α.app (op P) c)
    simpa only [Quiver.Hom.unop_op, htrivial, relativePicardFiberDegree_one] using h.symm
  let g : T.unop ⟶ P := hP.homEquiv.symm a
  have ha : F.map g.op c = a := (hmap T.unop g).trans (hP.homEquiv.apply_symm_apply a)
  rw [← ha, NatTrans.naturality_apply α g.op, relativePicardFiberDegree_map, Quiver.Hom.unop_op]
  exact (relativePicardFiberDegree_eq_of_preconnected f (α.app (op P) c)
    (y ≫ g.left) (s ≫ e.left)).trans hzero

end

end TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} {G P : Over (Spec (.of k))} [MonObj G]
  {f : X ⟶ Spec (.of k)} [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 _)
  [IsLocallyNoetherian P.left] [PreconnectedSpace P.left]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (g : Over.mk f ⟶ G) (hg : x₀ ≫ g.left = η[G].left)

private abbrev pointedRelativePullback :
    rigidifiedPicardZeroFunctor G ⟶ relativePicardPresheaf f :=
  rigidifiedPicardZeroFunctorι G ≫
    rigidifiedPicardFunctorPullback hx₀ (η[G].w.trans Over.tensorUnit_hom) g hg ≫
    (rigidifiedPicardFunctorIso f x₀ hx₀).hom

/-- A pointed morphism to the monoid scheme pulls its translation-invariant rigidified Picard
classes back to degree-zero relative classes when their representing scheme is preconnected
and locally Noetherian. -/
def pointedPicardZeroPullback :
    rigidifiedPicardZeroFunctor G ⟶ relativePicardDegreeZeroFunctor f :=
  relativePicardDegreeZeroFunctor.lift f (H := 𝟭 _) (pointedRelativePullback hx₀ g hg)
    (mem_relativePicardDegreeZeroSubfunctor_of_representableBy f hP
      (pointedRelativePullback hx₀ g hg))

/-- On every test scheme the degree-zero map is pullback of the rigidified class followed by
the comparison with the relative Picard group. -/
theorem relativePicardDegreeZeroFunctorι_app_pointedPicardZeroPullback
    (T : (Over (Spec (.of k)))ᵒᵖ) (a : (rigidifiedPicardZeroFunctor G).obj T) :
    (relativePicardDegreeZeroFunctorι f).app T ((pointedPicardZeroPullback hx₀ hP g hg).app T a) =
      (rigidifiedPicardFunctorIso f x₀ hx₀).hom.app T
        ((rigidifiedPicardFunctorPullback hx₀ (η[G].w.trans Over.tensorUnit_hom) g hg).app T
          ((rigidifiedPicardZeroFunctorι G).app T a)) :=
  relativePicardDegreeZeroFunctorι_app_lift_app f (H := 𝟭 _) _ _ T a

variable {J : Over (Spec (.of k))}
  (hJ : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)

/-- The represented morphism from the translation-invariant Picard scheme to the Jacobian
induced by a pointed morphism of the curve. -/
def pointedPicardZeroPullbackMap : P ⟶ J :=
  hJ.homEquiv.symm ((relativePicardDegreeZeroToFppfSheafOfMul f).app (op P)
    ((pointedPicardZeroPullback hx₀ hP g hg).app (op P) (hP.homEquiv (𝟙 P))))

/-- The represented morphism acts on every test point by the pointed pullback of classes. -/
theorem homEquiv_comp_pointedPicardZeroPullbackMap {T : Over (Spec (.of k))} (a : T ⟶ P) :
    hJ.homEquiv (a ≫ pointedPicardZeroPullbackMap hx₀ hP g hg hJ) =
      (relativePicardDegreeZeroToFppfSheafOfMul f).app (op T)
        ((pointedPicardZeroPullback hx₀ hP g hg).app (op T) (hP.homEquiv a)) := by
  rw [hJ.homEquiv_comp, pointedPicardZeroPullbackMap, Equiv.apply_symm_apply]
  rw [← NatTrans.naturality_apply (relativePicardDegreeZeroToFppfSheafOfMul f) a.op]
  exact congrArg ((relativePicardDegreeZeroToFppfSheafOfMul f).app (op T)) <|
    (NatTrans.naturality_apply (pointedPicardZeroPullback hx₀ hP g hg) a.op _).symm.trans
      (congrArg ((pointedPicardZeroPullback hx₀ hP g hg).app (op T))
        (hP.homEquiv_eq a).symm)

end

end TauCeti.GroupScheme
