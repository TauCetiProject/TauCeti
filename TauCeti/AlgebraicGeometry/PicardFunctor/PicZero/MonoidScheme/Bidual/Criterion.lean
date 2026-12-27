/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.UniversalBundle

/-!
# A representability criterion for Picard biduality

The switched family gives a bijection on points precisely when the bidual map is an
isomorphism. This criterion needs only representability of the two Picard-zero functors.
It also gives biduality for a monoid scheme isomorphic to its base.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
  TauCeti.AlgebraicGeometry TauCeti.GroupScheme

namespace CategoryTheory.Functor.RepresentableBy

universe u

variable {S : Scheme.{u}} {G P Q : Over S} [MonObj G]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hQ : letI := CommGrpObj.ofRepresentableBy P _ hP
    (rigidifiedPicardZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Q)

/-- The Picard bidual morphism is invertible exactly when restriction of the switched family
classifies the rigidified Picard-zero classes of the dual on every test scheme. -/
theorem isIso_rigidifiedPicardZeroBidualMap_iff :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    IsIso (hP.rigidifiedPicardZeroBidualMap hQ) ↔ ∀ T : Over S,
      Function.Bijective (fun a : T ⟶ G ↦ (rigidifiedPicardZeroFunctor P).map a.op
        (rigidifiedPicardZeroFunctor.mk P
          (RigidifiedLineBundleClass.mk (hP.universalRigidifiedLineBundleSwap
            (rigidifiedPicardZeroFunctorι G) hP.rigidifiedPicardZeroUniversalBundle
            hP.mk_rigidifiedPicardZeroUniversalBundle))
          (hP.mk_universalRigidifiedLineBundleSwap_mem (rigidifiedPicardZeroFunctorι G)
            hP.rigidifiedPicardZeroUniversalBundle
            hP.mk_rigidifiedPicardZeroUniversalBundle))) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  rw [isIso_iff_yoneda_map_bijective]
  congr! 1 with T
  simpa only [Function.comp_def, homEquiv'_comp_rigidifiedPicardZeroBidualMap] using
    (Function.Bijective.of_comp_iff' hQ.homEquiv'.bijective
      (fun a : T ⟶ G ↦ a ≫ hP.rigidifiedPicardZeroBidualMap hQ)).symm

private theorem subsingleton_rigidifiedPicardZero_of_isIso (A T : Over S) [MonObj A]
    [IsIso A.hom] : Subsingleton ((rigidifiedPicardZeroFunctor A).obj (op T)) := by
  let hη : η[A].left ≫ A.hom = 𝟙 S := η[A].w.trans Over.tensorUnit_hom
  let s := baseChangeSection A.hom η[A].left hη T
  have hs : s ≫ pullback.fst T.hom A.hom = 𝟙 T.left :=
    baseChangeSection_fst A.hom η[A].left hη T
  have : IsIso s := IsIso.of_isIso_fac_right hs
  refine ⟨fun x y ↦ toLineBundleClass_ι_injective A T ?_⟩
  apply (LineBundleClass.pullbackEquiv (asIso s)).injective
  simp only [LineBundleClass.pullbackEquiv_apply, asIso_hom]
  exact (RigidifiedLineBundleClass.lineBundleClassPullback_toLineBundleClass_eq_one
    ((rigidifiedPicardZeroFunctorι A).app (op T) x)).trans
    (RigidifiedLineBundleClass.lineBundleClassPullback_toLineBundleClass_eq_one
      ((rigidifiedPicardZeroFunctorι A).app (op T) y)).symm

private theorem isIso_hom_of_representableBy_of_isIso {A D : Over S} [MonObj A]
    (hD : (rigidifiedPicardZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy D)
    [IsIso A.hom] : IsIso D.hom := by
  let e : (𝟙_ (Over S)) ⟶ D := hD.homEquiv'.symm 1
  have he : e.left ≫ D.hom = 𝟙 S := e.w.trans Over.tensorUnit_hom
  have h : CartesianMonoidalCategory.toUnit D ≫ e = 𝟙 D := by
    apply hD.homEquiv'.injective
    exact (subsingleton_rigidifiedPicardZero_of_isIso A D).elim _ _
  refine ⟨e.left, ?_, he⟩
  simpa only [Over.comp_left, Over.toUnit_left, Over.id_left] using congrArg Over.Hom.left h

/-- A monoid scheme whose structure morphism is an isomorphism has an invertible bidual map. -/
theorem isIso_rigidifiedPicardZeroBidualMap_of_isIso_hom [IsIso G.hom] :
    IsIso (hP.rigidifiedPicardZeroBidualMap hQ) := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  have : IsIso P.hom := isIso_hom_of_representableBy_of_isIso hP
  have : IsIso Q.hom := isIso_hom_of_representableBy_of_isIso hQ
  let δ := hP.rigidifiedPicardZeroBidualMap hQ
  have : IsIso ((Over.forget S).map δ) := IsIso.of_isIso_fac_right (Over.w δ)
  exact isIso_of_reflects_iso δ (Over.forget S)

end CategoryTheory.Functor.RepresentableBy
