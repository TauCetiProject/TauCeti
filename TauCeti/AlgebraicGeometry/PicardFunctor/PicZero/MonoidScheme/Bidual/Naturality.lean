/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Bidual.Basic

/-!
# Naturality of the Picard bidual morphism

Pullback of the universal family along a monoid homomorphism agrees with pullback along
its represented dual on the other factor. Interchanging the factors proves naturality
of the bidual morphism, even when only representability of the Picard functors is given.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
  TauCeti.AlgebraicGeometry TauCeti.GroupScheme Over.Hom

namespace CategoryTheory.Functor.RepresentableBy

universe u

noncomputable section

variable {S : Scheme.{u}} {G H P R Q U : Over S} [MonObj G] [MonObj H]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (hR : (rigidifiedPicardZeroFunctor H ⋙ forget CommGrpCat).RepresentableBy R)
  (hQ : letI := CommGrpObj.ofRepresentableBy P _ hP
    (rigidifiedPicardZeroFunctor P ⋙ forget CommGrpCat).RepresentableBy Q)
  (hU : letI := CommGrpObj.ofRepresentableBy R _ hR
    (rigidifiedPicardZeroFunctor R ⋙ forget CommGrpCat).RepresentableBy U)

/-- Biduality is covariantly natural in the original monoid scheme. The induced map of
biduals is pullback along the represented dual of `f`. -/
@[reassoc]
theorem rigidifiedPicardZeroBidualMap_naturality (f : G ⟶ H) [IsMonHom f] :
    letI := CommGrpObj.ofRepresentableBy P _ hP
    letI := CommGrpObj.ofRepresentableBy R _ hR
    let d := hP.rigidifiedPicardZeroPullbackMap hR f
    letI := hP.isMonHom_rigidifiedPicardZeroPullbackMap hR f
    hP.rigidifiedPicardZeroBidualMap hQ ≫ hU.rigidifiedPicardZeroPullbackMap hQ d =
      f ≫ hR.rigidifiedPicardZeroBidualMap hU := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let := CommGrpObj.ofRepresentableBy R _ hR
  let d := hP.rigidifiedPicardZeroPullbackMap hR f
  let := hP.isMonHom_rigidifiedPicardZeroPullbackMap hR f
  apply hU.homEquiv'.injective
  apply toLineBundleClass_ι_injective R G
  -- Evaluate the composite used in the injectivity lemma at both represented points.
  change RigidifiedLineBundleClass.toLineBundleClass ((rigidifiedPicardZeroFunctorι R).app (op G)
      (hU.homEquiv' (hP.rigidifiedPicardZeroBidualMap hQ ≫
        hU.rigidifiedPicardZeroPullbackMap hQ d))) =
    RigidifiedLineBundleClass.toLineBundleClass ((rigidifiedPicardZeroFunctorι R).app (op G)
      (hU.homEquiv' (f ≫ hR.rigidifiedPicardZeroBidualMap hU)))
  rw [hP.toLineBundleClass_homEquiv'_comp_rigidifiedPicardZeroBidualMap_pullback hQ hU d,
    hR.toLineBundleClass_homEquiv'_comp_rigidifiedPicardZeroBidualMap hU,
    baseChangeMap_comp_pullbackSymmetry_hom R f, ← LineBundleClass.pullback_comp,
    ← LineBundleClass.pullback_comp]
  exact congrArg (LineBundleClass.pullback (pullbackSymmetry G.hom R.hom).hom)
    (pullback_universalClass_dual hP hR f)

end

end CategoryTheory.Functor.RepresentableBy
