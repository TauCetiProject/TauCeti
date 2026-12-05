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

open AlgebraicGeometry CategoryTheory Opposite TauCeti TopologicalSpace TopCat.Presheaf
open scoped Manifold

universe u

namespace TauCeti

variable {n : ℕ}
local notation "𝒫" => MvPolynomial (Fin n) ℂ
local notation "𝒰" => (⊤ : Opens (Fin n → ℂ))
local notation "𝒪" => TopCat.Sheaf.presheaf (C := CommRingCat)
  (holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) 𝒰)
local notation "𝒵" I => closedAnalyticSubspace.zeroLocus (Ideal.toHolomorphic I)

/-- Pulling back the smaller ideal by the ambient identity gives a subideal of the larger one. -/
theorem affineAnalyticInclusion_map_le {I J : Ideal 𝒫} (h : I ≤ J) :
    (I.toHolomorphic).map
      (holomorphicStructureSheaf.precompTop 𝓘(ℂ, Fin n → ℂ) 𝒰 id contMDiff_id) ≤
        J.toHolomorphic := by
  have hid : holomorphicStructureSheaf.precompTop 𝓘(ℂ, Fin n → ℂ) 𝒰 id contMDiff_id =
      RingHom.id _ := by
    apply RingHom.ext
    intro g
    apply holomorphicStructureSheaf.ext
    intro x
    rw [holomorphicStructureSheaf.precompTop_apply, RingHom.id_apply]
    congr
  rw [hid, Ideal.map_id, Ideal.toHolomorphic_def, Ideal.toHolomorphic_def]
  exact Ideal.map_mono h

/-- The inclusion of the affine analytic model of `J` into that of `I` for nested polynomial
ideals in the same ambient affine space, over the complex base. -/
@[expose] def affineAnalyticInclusion {I J : Ideal 𝒫} (h : I ≤ J) :
    closedAnalyticSubspace.toOver.{u} J.toHolomorphic ⟶
      closedAnalyticSubspace.toOver.{u} I.toHolomorphic :=
  Over.homMk (LocallyRingedSpace.uliftMap.{u}
      (closedAnalyticSubspace.map contMDiff_id (affineAnalyticInclusion_map_le h)))
    (closedAnalyticSubspace.uliftMap_comp_toOver_hom _
      (closedAnalyticSubspace.map_c_app_top_constRingHom contMDiff_id
        (affineAnalyticInclusion_map_le h)))

/-- The same inclusion on the native affine complex analytic spaces. -/
def affineClosedInclusion {I J : Ideal 𝒫} (h : I ≤ J) :
    J.toComplexAnalyticSpace.{u} ⟶ I.toComplexAnalyticSpace.{u} :=
  ObjectProperty.homMk (eqToHom (Ideal.toComplexAnalyticSpace_obj.{u} J) ≫
    affineAnalyticInclusion h ≫ eqToHom (Ideal.toComplexAnalyticSpace_obj.{u} I).symm)

/-- The underlying morphism of the affine closed inclusion in the quotient-chart models. -/
theorem affineClosedInclusion_hom {I J : Ideal 𝒫} (h : I ≤ J) :
    (affineClosedInclusion.{u} h).hom = eqToHom (Ideal.toComplexAnalyticSpace_obj.{u} J) ≫
      affineAnalyticInclusion h ≫ eqToHom (Ideal.toComplexAnalyticSpace_obj.{u} I).symm := (rfl)

/-- Extension from polynomial equations to holomorphic equations is monotone. -/
theorem toHolomorphic_le {I J : Ideal 𝒫} (h : I ≤ J) :
    I.toHolomorphic ≤ J.toHolomorphic := by
  simpa only [Ideal.toHolomorphic_def] using Ideal.map_mono (f :=
    (TauCeti.ComplexAnalyticSpace.polynomialToHolomorphic n).toRingHom) h

/-- The point of the smaller set of equations underlying a point of the larger one. -/
@[expose] def affineAnalyticInclusionPoint {I J : Ideal 𝒫} (h : I ≤ J) (z : 𝒵 J) : 𝒵 I :=
  ⟨z.val, closedAnalyticSubspace.zeroLocus_anti_mono (toHolomorphic_le h) z.property⟩

/-- The affine analytic inclusion is the inclusion of zero loci on points. -/
@[simp] theorem affineAnalyticInclusion_base {I J : Ideal 𝒫} (h : I ≤ J) (z : 𝒵 J) :
    (affineAnalyticInclusion.{u} h).left.base (ULift.up z) =
      ULift.up (affineAnalyticInclusionPoint h z) := by
  apply ULift.ext
  apply Subtype.ext
  exact congrArg (fun w : ULift (𝒵 I) ↦ w.down.val)
    (LocallyRingedSpace.uliftMap_base_apply
      (closedAnalyticSubspace.map contMDiff_id (affineAnalyticInclusion_map_le h)) z)

/-- The underlying point map of the affine analytic inclusion is a closed embedding. -/
theorem isClosedEmbedding_affineAnalyticInclusion_base {I J : Ideal 𝒫} (h : I ≤ J) :
    Topology.IsClosedEmbedding ((affineAnalyticInclusion.{u} h).left.base : _ → _) := by
  have hpoint : Topology.IsClosedEmbedding (affineAnalyticInclusionPoint h) :=
    Topology.IsClosedEmbedding.of_comp Topology.IsEmbedding.subtypeVal
      ((closedAnalyticSubspace.isClosed_zeroLocus J.toHolomorphic).isClosedEmbedding_subtypeVal)
  have he : ((affineAnalyticInclusion.{u} h).left.base : _ → _) =
      Homeomorph.ulift.symm ∘ affineAnalyticInclusionPoint h ∘ Homeomorph.ulift := by
    funext x
    rcases x with ⟨z⟩
    exact affineAnalyticInclusion_base h z
  rw [he]
  exact Homeomorph.ulift.symm.isClosedEmbedding.comp
    (hpoint.comp Homeomorph.ulift.isClosedEmbedding)

private theorem quotientMap_stalkPrecomp_id_eq_factor {I J : Ideal 𝒫}
    (h : I ≤ J) (z : 𝒵 J) :
    Ideal.quotientMap _
      (holomorphicStructureSheaf.stalkPrecomp 𝓘(ℂ, Fin n → ℂ) 𝒰 id contMDiff_id z.val)
      (closedAnalyticSubspace.stalkIdeal_le_comap_stalkPrecomp contMDiff_id
        (affineAnalyticInclusion_map_le h) z.val) =
    Ideal.Quotient.factor ((𝒪).stalkIdeal_mono (toHolomorphic_le h) z.val) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro s
  simp only [RingHom.comp_apply, Ideal.quotientMap_mk, id_eq, Ideal.Quotient.factor_mk,
    holomorphicStructureSheaf.stalkPrecomp_id, RingHom.id_apply]

/-- On stalks the affine analytic inclusion sends classes of germs to their classes modulo the
larger ideal. The two sides use the canonical stalk isomorphisms of the affine analytic models. -/
theorem affineAnalyticInclusion_stalkMap {I J : Ideal 𝒫} (h : I ≤ J) (z : 𝒵 J)
    (s : (closedAnalyticSubspace.toOver.{u} I.toHolomorphic).left.presheaf.stalk
      (ULift.up (affineAnalyticInclusionPoint h z))) :
    closedAnalyticSubspace.toOverStalkEquiv J.toHolomorphic z
      (((affineAnalyticInclusion.{u} h).left.stalkMap (ULift.up z)).hom s) =
    Ideal.Quotient.factor ((𝒪).stalkIdeal_mono (toHolomorphic_le h) z.val)
      (closedAnalyticSubspace.toOverStalkEquiv I.toHolomorphic
        (affineAnalyticInclusionPoint h z) s) := by
  let m := closedAnalyticSubspace.map contMDiff_id (affineAnalyticInclusion_map_le h)
  rw [closedAnalyticSubspace.toOverStalkEquiv_apply]
  change closedAnalyticSubspace.stalkEquiv J.toHolomorphic z
    ((closedAnalyticSubspace J.toHolomorphic).uliftStalkRingEquiv.{u} z
      (((LocallyRingedSpace.uliftMap.{u} m).stalkMap (ULift.up z)).hom s)) = _
  have hlift := LocallyRingedSpace.uliftStalkRingEquiv_stalkMap.{u} m z s
  refine (congrArg (closedAnalyticSubspace.stalkEquiv J.toHolomorphic z) hlift).trans ?_
  refine (closedAnalyticSubspace.stalkEquiv_stalkMap_map contMDiff_id
    (affineAnalyticInclusion_map_le h) z _).trans ?_
  rw [quotientMap_stalkPrecomp_id_eq_factor h, closedAnalyticSubspace.toOverStalkEquiv_apply]
  rfl

/-- The affine analytic inclusion is surjective on each of its stalk maps. -/
theorem affineAnalyticInclusion_stalkMap_surjective {I J : Ideal 𝒫} (h : I ≤ J) (z : 𝒵 J) :
    Function.Surjective (((affineAnalyticInclusion.{u} h).left.stalkMap (ULift.up z)).hom) := by
  intro t
  let eJ := closedAnalyticSubspace.toOverStalkEquiv.{u} J.toHolomorphic z
  let eI := closedAnalyticSubspace.toOverStalkEquiv.{u} I.toHolomorphic
    (affineAnalyticInclusionPoint h z)
  obtain ⟨g, hg⟩ := Ideal.Quotient.factor_surjective
    ((𝒪).stalkIdeal_mono (toHolomorphic_le h) z.val) (eJ t)
  obtain ⟨s, hs⟩ := eI.surjective g
  refine ⟨s, eJ.injective ?_⟩
  calc
    eJ _ = Ideal.Quotient.factor ((𝒪).stalkIdeal_mono (toHolomorphic_le h) z.val) (eI s) :=
      affineAnalyticInclusion_stalkMap h z s
    _ = eJ t := by rw [hs, hg]

end TauCeti
