/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Bidual.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Finite

/-!
# The bidual morphism and the Mumford family

For a commutative group scheme, the Mumford morphism of a class with trivial cube
class factors through the bidual map. With proper source, separated representatives
and an ample class this proves finiteness, used in the field isogeny theorem.
See Milne, *Abelian Varieties*, I, §8 for the switched family and the Mumford morphism.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
  TauCeti.AlgebraicGeometry TauCeti.GroupScheme Over.Hom

namespace CategoryTheory.Functor.RepresentableBy

universe u

variable {S : Scheme.{u}} {G P Q : Over S} [GrpObj G] [IsCommMonObj G]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : letI := CommGrpObj.ofRepresentableBy P _ hP
    (rigidifiedPicardZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Q)
  {L : InvertibleSheaf G.left} (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1)

/-- The symmetry of the Mumford family identifies the original Mumford morphism with the
composite of the bidual morphism and the dual of the Mumford morphism. -/
@[reassoc]
theorem
    rigidifiedPicardZeroBidualMap_comp_rigidifiedPicardZeroPullbackMap_mumfordPicardZeroMorphism :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := hP.isMonHom_mumfordPicardZeroMorphism hc
    hP.rigidifiedPicardZeroBidualMap hQ ≫
      hP.rigidifiedPicardZeroPullbackMap hQ (hP.mumfordPicardZeroMorphism hc) =
      hP.mumfordPicardZeroMorphism hc := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := hP.isMonHom_mumfordPicardZeroMorphism hc
  let f := hP.mumfordPicardZeroMorphism hc
  let M := mumfordClass G (LineBundleClass.mk L)
  have hf : RigidifiedLineBundleClass.toLineBundleClass
      ((rigidifiedPicardZeroFunctorι G).app (op G) (hP.homEquiv' f)) = M := by
    rw [homEquiv'_mumfordPicardZeroMorphism, mumfordPicardZeroHom_apply,
      rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app,
      toLineBundleClass_mumfordPicardMap_app_eq_pullback, id_whiskerRight, Over.id_left,
      LineBundleClass.pullback_id]
  apply hP.homEquiv'.injective
  apply toLineBundleClass_ι_injective G G
  -- Evaluate the composite used in the injectivity lemma at both represented points.
  change RigidifiedLineBundleClass.toLineBundleClass ((rigidifiedPicardZeroFunctorι G).app (op G)
      (hP.homEquiv' (hP.rigidifiedPicardZeroBidualMap hQ ≫
        hP.rigidifiedPicardZeroPullbackMap hQ f))) =
    RigidifiedLineBundleClass.toLineBundleClass ((rigidifiedPicardZeroFunctorι G).app (op G)
      (hP.homEquiv' f))
  rw [hP.toLineBundleClass_homEquiv'_comp_rigidifiedPicardZeroBidualMap_pullback hQ hP f,
    hf, ← LineBundleClass.pullback_comp, ← hP.toLineBundleClass_homEquiv' f, hf]
  exact pullback_pullbackSymmetry_hom_mumfordClass G (LineBundleClass.mk L)

include hc in
/-- The bidual morphism is finite when the source has an ample line bundle with trivial cube
class, is proper over the base, and the two representatives are separated over the base. -/
theorem isFinite_rigidifiedPicardZeroBidualMap [IsProper G.hom] [IsSeparated P.hom]
    [IsSeparated Q.hom] (ha : (LineBundleClass.mk L).IsAmple) :
    IsFinite (hP.rigidifiedPicardZeroBidualMap hQ).left := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := hP.isMonHom_mumfordPicardZeroMorphism hc
  let g := hP.rigidifiedPicardZeroPullbackMap hQ (hP.mumfordPicardZeroMorphism hc)
  have : IsSeparated (g.left ≫ P.hom) := by
    rw [g.w]
    infer_instance
  have : IsSeparated g.left := IsSeparated.of_comp g.left P.hom
  have : IsFinite ((hP.rigidifiedPicardZeroBidualMap hQ).left ≫ g.left) := by
    rw [← Over.comp_left,
     hP.rigidifiedPicardZeroBidualMap_comp_rigidifiedPicardZeroPullbackMap_mumfordPicardZeroMorphism
        hQ hc]
    exact hP.isFinite_mumfordPicardZeroMorphism hc ha
  exact IsFinite.of_comp _ g.left

end CategoryTheory.Functor.RepresentableBy
