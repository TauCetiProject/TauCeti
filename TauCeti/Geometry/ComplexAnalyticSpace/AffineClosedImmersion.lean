/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.AffineScheme

/-!
# Affine analytic closed inclusions

Adding polynomial equations to an affine analytic model gives a map of the local models over
`ℂ`. On stalks it is the quotient factor map for the two extended germ ideals, retaining the
actual ideals and their nilpotents.

## References

* SGA 1, Exposé XII, §3.
* Axiom Math, `MMP`,
  [`exists_stalk_ringEquiv_quotient_of_isClosedImmersion`](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/AlgebraicGeometry/AnalytificationClosedImmersion.lean#L166-L187)
  (statement reference for the local comparison).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti

variable {n : ℕ}
local notation "𝒫" => MvPolynomial (Fin n) ℂ

/-- The inclusion of the affine complex analytic space of `J` into that of `I`, for nested
polynomial ideals in the same ambient affine space. -/
def affineClosedInclusion {I J : Ideal 𝒫} (h : I ≤ J) :
    J.toComplexAnalyticSpace.{u} ⟶ I.toComplexAnalyticSpace.{u} :=
  ObjectProperty.homMk (eqToHom (Ideal.toComplexAnalyticSpace_obj.{u} J) ≫
    closedAnalyticSubspace.inclusion (Ideal.toHolomorphic_mono h) ≫
    eqToHom (Ideal.toComplexAnalyticSpace_obj.{u} I).symm)

/-- The morphism over the complex base, expressed in the closed analytic local models. -/
theorem affineClosedInclusion_hom {I J : Ideal 𝒫} (h : I ≤ J) :
    (affineClosedInclusion.{u} h).hom = eqToHom (Ideal.toComplexAnalyticSpace_obj.{u} J) ≫
      closedAnalyticSubspace.inclusion (Ideal.toHolomorphic_mono h) ≫
      eqToHom (Ideal.toComplexAnalyticSpace_obj.{u} I).symm := (rfl)

/-- The underlying morphism of locally ringed spaces is the inclusion of the local models
transported along the canonical identifications. -/
theorem affineClosedInclusion_hom_left {I J : Ideal 𝒫} (h : I ≤ J) :
    (affineClosedInclusion.{u} h).hom.left =
      eqToHom (congrArg Over.left (Ideal.toComplexAnalyticSpace_obj.{u} J)) ≫
        (closedAnalyticSubspace.inclusion (Ideal.toHolomorphic_mono h)).left ≫
        eqToHom (congrArg Over.left (Ideal.toComplexAnalyticSpace_obj.{u} I)).symm := by
  simp only [affineClosedInclusion_hom, Over.comp_left, Over.eqToHom_left]

/-- In zero-locus coordinates the affine closed inclusion acts by subset inclusion. -/
@[simp]
theorem toComplexAnalyticSpaceHomeomorph_affineClosedInclusion {I J : Ideal 𝒫} (h : I ≤ J)
    (x : (J.toComplexAnalyticSpace.{u}).obj.left) :
    Ideal.toComplexAnalyticSpaceHomeomorph I ((affineClosedInclusion h).hom.left.base x) =
      ULift.up (Set.inclusion (closedAnalyticSubspace.zeroLocus_anti_mono
        (Ideal.toHolomorphic_mono h)) (Ideal.toComplexAnalyticSpaceHomeomorph J x).down) := by
  have hcoord (K : Ideal 𝒫) (y : (K.toComplexAnalyticSpace.{u}).obj.left) :
      Ideal.toComplexAnalyticSpaceHomeomorph K y =
        (eqToHom (congrArg Over.left (Ideal.toComplexAnalyticSpace_obj.{u} K))).base y :=
    Ideal.toComplexAnalyticSpaceHomeomorph_apply K y
  rw [hcoord, hcoord,
    ← ConcreteCategory.comp_apply, ← LocallyRingedSpace.comp_base]
  rw [affineClosedInclusion_hom_left, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, LocallyRingedSpace.comp_base, ConcreteCategory.comp_apply]
  obtain ⟨z⟩ := (eqToHom (congrArg Over.left (Ideal.toComplexAnalyticSpace_obj.{u} J))).base x
  exact closedAnalyticSubspace.inclusion_base _ z

/-- The affine closed inclusion is a closed embedding on points. -/
theorem isClosedEmbedding_affineClosedInclusion_base {I J : Ideal 𝒫} (h : I ≤ J) :
    Topology.IsClosedEmbedding ((affineClosedInclusion.{u} h).hom.left.base : _ → _) := by
  rw [affineClosedInclusion_hom_left]
  simp only [LocallyRingedSpace.comp_base, TopCat.coe_comp]
  let eJ := LocallyRingedSpace.forgetToTop.mapIso
    (eqToIso (congrArg Over.left (Ideal.toComplexAnalyticSpace_obj.{u} J)))
  let eI := LocallyRingedSpace.forgetToTop.mapIso
    (eqToIso (congrArg Over.left (Ideal.toComplexAnalyticSpace_obj.{u} I)).symm)
  exact ((TopCat.homeoOfIso eI).isClosedEmbedding.comp
    (closedAnalyticSubspace.isClosedEmbedding_inclusion_base (Ideal.toHolomorphic_mono h))).comp
      (TopCat.homeoOfIso eJ).isClosedEmbedding

/-- The stalk maps of the affine closed inclusion are surjective at every point. -/
theorem affineClosedInclusion_stalkMap_surjective {I J : Ideal 𝒫} (h : I ≤ J)
    (x : (J.toComplexAnalyticSpace.{u}).obj.left) :
    Function.Surjective (((affineClosedInclusion.{u} h).hom.left.stalkMap x).hom) := by
  rw [affineClosedInclusion_hom_left, LocallyRingedSpace.stalkMap_comp,
    LocallyRingedSpace.stalkMap_comp]
  let eJ := eqToIso (congrArg Over.left (Ideal.toComplexAnalyticSpace_obj.{u} J))
  let eI := eqToIso (congrArg Over.left (Ideal.toComplexAnalyticSpace_obj.{u} I)).symm
  exact (ConcreteCategory.bijective_of_isIso (eJ.hom.stalkMap x)).2.comp
    ((closedAnalyticSubspace.inclusion_stalkMap_surjective (Ideal.toHolomorphic_mono h) _).comp
      (ConcreteCategory.bijective_of_isIso (eI.hom.stalkMap _)).2)

end TauCeti
