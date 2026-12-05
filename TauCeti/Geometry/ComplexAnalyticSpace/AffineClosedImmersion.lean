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

private theorem affineClosedInclusion_comp_eqToHom {I J : Ideal 𝒫} (h : I ≤ J) :
    (affineClosedInclusion.{u} h).hom.left ≫
        eqToHom (congrArg Over.left (Ideal.toComplexAnalyticSpace_obj.{u} I)) =
      eqToHom (congrArg Over.left (Ideal.toComplexAnalyticSpace_obj.{u} J)) ≫
        (closedAnalyticSubspace.inclusion (Ideal.toHolomorphic_mono h)).left := by
  simp only [affineClosedInclusion_hom_left, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- In zero-locus coordinates the affine closed inclusion acts by subset inclusion. -/
@[simp]
theorem toComplexAnalyticSpaceHomeomorph_affineClosedInclusion {I J : Ideal 𝒫} (h : I ≤ J)
    (x : (J.toComplexAnalyticSpace.{u}).obj.left) :
    Ideal.toComplexAnalyticSpaceHomeomorph I ((affineClosedInclusion h).hom.left.base x) =
      ULift.up (Set.inclusion (closedAnalyticSubspace.zeroLocus_anti_mono
        (Ideal.toHolomorphic_mono h)) (Ideal.toComplexAnalyticSpaceHomeomorph J x).down) := by
  rw [Ideal.toComplexAnalyticSpaceHomeomorph_apply, Ideal.toComplexAnalyticSpaceHomeomorph_apply]
  have hbase := congrArg (fun m : (J.toComplexAnalyticSpace.{u}).obj.left ⟶
    (closedAnalyticSubspace.toOver.{u} I.toHolomorphic).left ↦ m.base x)
    (affineClosedInclusion_comp_eqToHom h)
  simp only [LocallyRingedSpace.comp_base, ConcreteCategory.comp_apply] at hbase
  exact hbase.trans (closedAnalyticSubspace.inclusion_base _ _)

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

/-- In the canonical local-model stalk coordinates, the affine closed inclusion sends a germ
class to its class modulo the larger extended ideal. The stalk maps of the affine identifications
transport the input and output, using the zero-locus point formula to align the input stalk. -/
theorem affineClosedInclusion_stalkMap {I J : Ideal 𝒫} (h : I ≤ J)
    (x : (J.toComplexAnalyticSpace.{u}).obj.left) :
    let eI := eqToIso (congrArg Over.left (Ideal.toComplexAnalyticSpace_obj.{u} I))
    let eJ := eqToIso (congrArg Over.left (Ideal.toComplexAnalyticSpace_obj.{u} J))
    let f := (affineClosedInclusion h).hom.left
    let z : closedAnalyticSubspace.zeroLocus J.toHolomorphic := (eJ.hom.base x).down
    let w := Set.inclusion (closedAnalyticSubspace.zeroLocus_anti_mono
      (Ideal.toHolomorphic_mono h)) z
    let P := (closedAnalyticSubspace.toOver.{u} I.toHolomorphic).left.presheaf
    let hw : eI.hom.base (f.base x) = ULift.up w :=
      (Ideal.toComplexAnalyticSpaceHomeomorph_apply I (f.base x)).symm.trans
        ((toComplexAnalyticSpaceHomeomorph_affineClosedInclusion h x).trans
          (congrArg (fun y ↦ ULift.up (Set.inclusion
            (closedAnalyticSubspace.zeroLocus_anti_mono (Ideal.toHolomorphic_mono h))
            y.down)) (Ideal.toComplexAnalyticSpaceHomeomorph_apply J x)))
    ∀ s : P.stalk (ULift.up w),
      closedAnalyticSubspace.toOverStalkEquiv J.toHolomorphic z
        ((asIso (eJ.hom.stalkMap x)).inv (f.stalkMap x (eI.hom.stalkMap (f.base x)
          (P.stalkSpecializes (specializes_of_eq hw) s)))) =
      Ideal.Quotient.factor (TopCat.Presheaf.stalkIdeal_mono (Ideal.toHolomorphic_mono h) z.val)
        (closedAnalyticSubspace.toOverStalkEquiv I.toHolomorphic w s) := by
  intro eI eJ f z w P _ s
  let g := LocallyRingedSpace.uliftMap.{u} (closedAnalyticSubspace.map contMDiff_id
    (closedAnalyticSubspace.map_precompTop_id_le (Ideal.toHolomorphic_mono h)))
  have heq : eJ.hom ≫ g = f ≫ eI.hom := by
    dsimp only [g]
    rw [← closedAnalyticSubspace.inclusion_left]
    exact (affineClosedInclusion_comp_eqToHom h).symm
  have hstalk := (LocallyRingedSpace.stalkMap_comp eJ.hom g x).symm.trans
    ((LocallyRingedSpace.stalkMap_congr_hom _ _ heq x).trans
      (congrArg (_ ≫ ·) (LocallyRingedSpace.stalkMap_comp f eI.hom x)))
  have hs := ConcreteCategory.congr_hom hstalk s
  let e := asIso (eJ.hom.stalkMap x)
  let q := closedAnalyticSubspace.toOverStalkEquiv J.toHolomorphic z
  exact (congrArg (fun t ↦ q (e.inv t)) hs.symm).trans
    ((congrArg q (CommRingCat.inv_hom_apply e _)).trans
      (closedAnalyticSubspace.toOverStalkEquiv_stalkMap_inclusion (Ideal.toHolomorphic_mono h) z s))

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
