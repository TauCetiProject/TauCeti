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

/-- The affine closed inclusion for equal defining ideals is the identity. -/
@[simp]
theorem affineClosedInclusion_refl (I : Ideal 𝒫) :
    affineClosedInclusion.{u} (le_rfl : I ≤ I) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  simp [affineClosedInclusion_hom]

/-- Composing affine closed inclusions gives the inclusion for transitive containment. -/
@[simp]
theorem affineClosedInclusion_comp {I J K : Ideal 𝒫} (hIJ : I ≤ J) (hJK : J ≤ K) :
    affineClosedInclusion.{u} hJK ≫ affineClosedInclusion.{u} hIJ =
      affineClosedInclusion.{u} (hIJ.trans hJK) := by
  apply ObjectProperty.hom_ext
  simp [affineClosedInclusion_hom, Category.assoc]

/-- The underlying morphism of locally ringed spaces is the inclusion of the local models
transported along the canonical identifications. -/
theorem affineClosedInclusion_hom_left {I J : Ideal 𝒫} (h : I ≤ J) :
    (affineClosedInclusion.{u} h).hom.left =
      (J.toComplexAnalyticSpaceLeftIso.{u}).hom ≫
        (closedAnalyticSubspace.inclusion (Ideal.toHolomorphic_mono h)).left ≫
        (I.toComplexAnalyticSpaceLeftIso.{u}).inv := by
  simp only [affineClosedInclusion_hom, Over.comp_left, Over.eqToHom_left,
    Ideal.toComplexAnalyticSpaceLeftIso_hom, Ideal.toComplexAnalyticSpaceLeftIso_inv]
  -- The transports use equalities of the same locally ringed spaces by proof irrelevance.
  rfl

private theorem affineClosedInclusion_comp_modelIso_hom {I J : Ideal 𝒫} (h : I ≤ J) :
    (affineClosedInclusion.{u} h).hom.left ≫ (I.toComplexAnalyticSpaceLeftIso.{u}).hom =
      (J.toComplexAnalyticSpaceLeftIso.{u}).hom ≫
        (closedAnalyticSubspace.inclusion (Ideal.toHolomorphic_mono h)).left := by
  rw [affineClosedInclusion_hom_left]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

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
    (affineClosedInclusion_comp_modelIso_hom h)
  simp only [Ideal.toComplexAnalyticSpaceLeftIso_hom] at hbase
  exact hbase.trans (closedAnalyticSubspace.inclusion_base _ _)

/-- The point formula in the local model identifies the base points of the two input stalks
in the affine stalk comparison. -/
theorem toComplexAnalyticSpaceLeftIso_hom_base_affineClosedInclusion {I J : Ideal 𝒫} (h : I ≤ J)
    (x : (J.toComplexAnalyticSpace.{u}).obj.left) :
    I.toComplexAnalyticSpaceLeftIso.hom.base ((affineClosedInclusion h).hom.left.base x) =
      ULift.up (Set.inclusion (closedAnalyticSubspace.zeroLocus_anti_mono
        (Ideal.toHolomorphic_mono h)) (J.toComplexAnalyticSpaceLeftIso.hom.base x).down) := by
  have hpoint := toComplexAnalyticSpaceHomeomorph_affineClosedInclusion h x
  simp only [Ideal.toComplexAnalyticSpaceHomeomorph_apply] at hpoint
  rw [Ideal.toComplexAnalyticSpaceLeftIso_hom, Ideal.toComplexAnalyticSpaceLeftIso_hom]
  exact hpoint

/-- The affine closed inclusion is a closed embedding on points. -/
theorem isClosedEmbedding_affineClosedInclusion_base {I J : Ideal 𝒫} (h : I ≤ J) :
    Topology.IsClosedEmbedding ((affineClosedInclusion.{u} h).hom.left.base : _ → _) := by
  rw [affineClosedInclusion_hom_left]
  simp only [LocallyRingedSpace.comp_base, TopCat.coe_comp]
  let eJ := LocallyRingedSpace.forgetToTop.mapIso J.toComplexAnalyticSpaceLeftIso.{u}
  let eI := LocallyRingedSpace.forgetToTop.mapIso I.toComplexAnalyticSpaceLeftIso.{u}
  exact ((TopCat.homeoOfIso eI).symm.isClosedEmbedding.comp
    (closedAnalyticSubspace.isClosedEmbedding_inclusion_base (Ideal.toHolomorphic_mono h))).comp
      (TopCat.homeoOfIso eJ).isClosedEmbedding

/-- In the canonical local-model stalk coordinates, the affine closed inclusion sends a germ
class to its class modulo the larger extended ideal. The stalk maps of the affine identifications
transport the input and output. The equality `hw` aligns the input stalk using
`toComplexAnalyticSpaceLeftIso_hom_base_affineClosedInclusion`. -/
theorem toOverStalkEquiv_stalkMap_affineClosedInclusion {I J : Ideal 𝒫} (h : I ≤ J)
    (x : (J.toComplexAnalyticSpace.{u}).obj.left) :
    let eI := I.toComplexAnalyticSpaceLeftIso.{u}
    let eJ := J.toComplexAnalyticSpaceLeftIso.{u}
    let f := (affineClosedInclusion h).hom.left
    let z : closedAnalyticSubspace.zeroLocus J.toHolomorphic := (eJ.hom.base x).down
    let w := Set.inclusion (closedAnalyticSubspace.zeroLocus_anti_mono
      (Ideal.toHolomorphic_mono h)) z
    let P := (closedAnalyticSubspace.toOver.{u} I.toHolomorphic).left.presheaf
    ∀ (hw : eI.hom.base (f.base x) = ULift.up w) (s : P.stalk (ULift.up w)),
      closedAnalyticSubspace.toOverStalkEquiv J.toHolomorphic z
        ((asIso (eJ.hom.stalkMap x)).inv (f.stalkMap x (eI.hom.stalkMap (f.base x)
          (P.stalkSpecializes (specializes_of_eq hw) s)))) =
      Ideal.Quotient.factor (TopCat.Presheaf.stalkIdeal_mono (Ideal.toHolomorphic_mono h) z.val)
        (closedAnalyticSubspace.toOverStalkEquiv I.toHolomorphic w s) := by
  intro eI eJ f z w P hw s
  let g : (closedAnalyticSubspace.toOver.{u} J.toHolomorphic).left ⟶
      (closedAnalyticSubspace.toOver.{u} I.toHolomorphic).left :=
    LocallyRingedSpace.uliftMap.{u} (closedAnalyticSubspace.map contMDiff_id
      (closedAnalyticSubspace.map_precompTop_id_le (Ideal.toHolomorphic_mono h)))
  have heq : eJ.hom ≫ g = f ≫ eI.hom := by
    dsimp only [g]
    rw [← closedAnalyticSubspace.inclusion_left]
    exact (affineClosedInclusion_comp_modelIso_hom h).symm
  have hstalk : g.stalkMap (eJ.hom.base x) ≫ eJ.hom.stalkMap x =
      P.stalkSpecializes (specializes_of_eq hw) ≫ eI.hom.stalkMap (f.base x) ≫ f.stalkMap x := by
    have hsquare := LocallyRingedSpace.stalkMap_congr_hom _ _ heq x
    simp only [LocallyRingedSpace.stalkMap_comp] at hsquare
    exact hsquare
  have hs : eJ.hom.stalkMap x (g.stalkMap (eJ.hom.base x) s) =
      f.stalkMap x (eI.hom.stalkMap (f.base x) (P.stalkSpecializes (specializes_of_eq hw) s)) :=
    ConcreteCategory.congr_hom hstalk s
  have hcancel : (asIso (eJ.hom.stalkMap x)).inv (eJ.hom.stalkMap x
      (g.stalkMap (eJ.hom.base x) s)) = g.stalkMap (eJ.hom.base x) s :=
    CommRingCat.inv_hom_apply (asIso (eJ.hom.stalkMap x)) _
  rw [← hs, hcancel]
  exact closedAnalyticSubspace.toOverStalkEquiv_stalkMap_inclusion (Ideal.toHolomorphic_mono h) z s

/-- The stalk maps of the affine closed inclusion are surjective at every point. -/
theorem affineClosedInclusion_stalkMap_surjective {I J : Ideal 𝒫} (h : I ≤ J)
    (x : (J.toComplexAnalyticSpace.{u}).obj.left) :
    Function.Surjective (((affineClosedInclusion.{u} h).hom.left.stalkMap x).hom) := by
  rw [affineClosedInclusion_hom_left, LocallyRingedSpace.stalkMap_comp,
    LocallyRingedSpace.stalkMap_comp]
  exact (ConcreteCategory.bijective_of_isIso
    (J.toComplexAnalyticSpaceLeftIso.hom.stalkMap x)).2.comp
    ((closedAnalyticSubspace.inclusion_stalkMap_surjective (Ideal.toHolomorphic_mono h) _).comp
      (ConcreteCategory.bijective_of_isIso (I.toComplexAnalyticSpaceLeftIso.inv.stalkMap _)).2)

end TauCeti
