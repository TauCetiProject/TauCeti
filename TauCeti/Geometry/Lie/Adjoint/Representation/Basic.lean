/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Geometry.Lie.Adjoint.Derivation
public import TauCeti.Geometry.Lie.Adjoint.Smooth
public import TauCeti.RepresentationTheory.Continuous.Transport
public import TauCeti.Topology.Algebra.Lie.Automorphism
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# The group adjoint representation

This file bundles the group adjoint `Ad` as a continuous representation on
left-invariant derivations. It transports operator-valued smoothness across the canonical
isometric identification between left-invariant derivations and the tangent space at the identity,
then derives joint smoothness of the action by evaluation.

## Main definitions

* `TauCeti.Lie.continuousAdjointRepresentation`: the group adjoint as a continuous representation.

## Main results

* `TauCeti.Lie.contMDiff_Ad_apply`: the joint action `(g, X) ↦ Ad g X` is smooth.
* `TauCeti.Lie.continuous_Ad`: `Ad : G → Aut(𝔤)` is continuous for the topology of `Aut(𝔤)` as a
  subgroup of `GL(𝔤)`.
* `TauCeti.Lie.continuous_det_Ad`: `det (Ad g)` is continuous in `g`.
* `TauCeti.Lie.det_Ad_pos`: `det (Ad g) > 0` for `g` in a connected subgroup.
* `TauCeti.Lie.det_tangentAd`: the adjoint actions on the tangent space at the identity and on
  left-invariant derivations have the same determinant.
* `TauCeti.Lie.continuous_repr_Ad`: the coordinates of `Ad g Y` in a real basis of the Lie algebra
  are continuous in `g`.
* `TauCeti.Lie.continuous_continuousAdjointRepresentation_apply`: the joint action, read through
  the adjoint representation, is continuous.
* `TauCeti.Lie.contMDiff_continuousAdjointRepresentation`: the bounded-operator-valued
  representation is smooth.

-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

local instance : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

private noncomputable def derivationModelEquiv :
    LeftInvariantDerivation I G ≃L[ℝ] E :=
  (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := I) (G := G)).toContinuousLinearEquiv

private noncomputable def modelAdjointRepresentation : ContRepresentation ℝ G E :=
  .ofMonoidHom
    { toFun := fun g ↦ show E →L[ℝ] E from adjointContinuousLinearMap (I := I) g
      map_one' := by
        -- `GroupLieAlgebra I G` is definitionally `E`; expose both it and the operator-space unit.
        change (adjointContinuousLinearMap (I := I) (1 : G) : E →L[ℝ] E) =
          ContinuousLinearMap.id ℝ E
        exact adjointContinuousLinearMap_one (I := I) (G := G)
      map_mul' := by
        intro g h
        -- `GroupLieAlgebra I G` is definitionally the model space `E`; expose it before using the
        -- operator-composition form of the adjoint multiplication law.
        change (adjointContinuousLinearMap (I := I) (g * h) : E →L[ℝ] E) =
          (adjointContinuousLinearMap (I := I) g).comp
            (adjointContinuousLinearMap (I := I) h)
        exact adjointContinuousLinearMap_mul (I := I) g h }

/-- The adjoint representation valued in bounded operators. -/
def continuousAdjointRepresentation : ContRepresentation ℝ G (LeftInvariantDerivation I G) :=
  ContinuousLinearEquiv.congr (derivationModelEquiv (I := I) (G := G)).symm
    (modelAdjointRepresentation (I := I) (G := G))

private theorem continuousAdjointRepresentation_coe :
    ⇑(continuousAdjointRepresentation (I := I) (G := G)) = fun g ↦
      (derivationModelEquiv (I := I) (G := G)).symm.conjContinuousAlgEquiv
        (show E →L[ℝ] E from adjointContinuousLinearMap (I := I) g) :=
  by
    rw [continuousAdjointRepresentation, ContinuousLinearEquiv.coe_congr,
      modelAdjointRepresentation]
    rfl

/-- The packaged continuous adjoint representation acts by the derivation adjoint action. -/
@[simp]
theorem continuousAdjointRepresentation_apply (g : G) (D : LeftInvariantDerivation I G) :
    continuousAdjointRepresentation (I := I) g D = Ad (I := I) g D := by
  rw [continuousAdjointRepresentation, ContinuousLinearEquiv.congr_apply]
  apply (derivationModelEquiv (I := I) (G := G)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  -- `GroupLieAlgebra I G` is definitionally `E`; expose the conjugated model-space operator.
  change (adjointContinuousLinearMap (I := I) g : E →L[ℝ] E)
      (derivationModelEquiv (I := I) (G := G) D) =
    derivationModelEquiv (I := I) (G := G) (Ad (I := I) g D)
  dsimp only [derivationModelEquiv]
  -- The tangent adjoint is stated on `GroupLieAlgebra I G`, definitionally the model space `E`;
  -- cast its equation back to `E` to compose it with the isometric intertwining identity.
  have htangent := tangentAd_apply (I := I) g
    ((leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := I) (G := G) D : E) : GroupLieAlgebra I G)
  have htangentE := congrArg (fun X : GroupLieAlgebra I G ↦ show E from X) htangent
  have h := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_Ad (I := I) g D
  dsimp only at h
  exact htangentE.symm.trans h.symm

/-- The bounded-operator-valued adjoint representation is smooth. -/
theorem contMDiff_continuousAdjointRepresentation :
    ContMDiff I
      𝓘(ℝ, LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) ∞
      (continuousAdjointRepresentation (I := I) (G := G)) := by
  rw [continuousAdjointRepresentation_coe]
  exact (derivationModelEquiv (I := I) (G := G)).symm.conjContinuousAlgEquiv
    |>.toContinuousLinearEquiv.contDiff.contMDiff.comp
    (contMDiff_adjointContinuousLinearMap (I := I) (G := G))

/-- The group adjoint action on left-invariant derivations is jointly smooth. -/
theorem contMDiff_Ad_apply :
    ContMDiff (I.prod 𝓘(ℝ, LeftInvariantDerivation I G))
      𝓘(ℝ, LeftInvariantDerivation I G) ∞
      (fun p : G × LeftInvariantDerivation I G ↦ Ad (I := I) p.1 p.2) := by
  rw [show (fun p : G × LeftInvariantDerivation I G ↦ Ad (I := I) p.1 p.2) =
      fun p ↦ continuousAdjointRepresentation (I := I) p.1 p.2 by
    funext p
    exact (continuousAdjointRepresentation_apply (I := I) p.1 p.2).symm]
  exact ((contMDiff_continuousAdjointRepresentation (I := I) (G := G)).comp
    contMDiff_fst).clm_apply contMDiff_snd

/-- The coordinates of `Ad g Y` in a real basis of the Lie algebra are continuous in `g`. -/
theorem continuous_repr_Ad {ι : Type*} (b : Module.Basis ι ℝ (LeftInvariantDerivation I G))
    (Y : LeftInvariantDerivation I G) (i : ι) :
    Continuous fun g : G ↦ b.repr (Ad (I := I) g Y) i :=
  (b.coord i).continuous_of_finiteDimensional.comp
    ((contMDiff_Ad_apply (I := I) (G := G)).continuous.comp (continuous_id.prodMk continuous_const))

/-- The adjoint action `(g, X) ↦ Ad_g X`, read through the adjoint representation, is jointly
continuous. -/
theorem continuous_continuousAdjointRepresentation_apply :
    Continuous fun p : G × LeftInvariantDerivation I G ↦
      ContRepresentation.toRepresentation ℝ G _ (continuousAdjointRepresentation (I := I) (G := G))
        p.1 p.2 := by
  simpa only [ContRepresentation.toRepresentation_apply, continuousAdjointRepresentation_apply]
    using (contMDiff_Ad_apply (I := I) (G := G)).continuous

omit [T2Space G] in
/-- **The adjoint representation is continuous** as a map to the automorphism group of the Lie
algebra. -/
@[fun_prop]
theorem continuous_Ad : Continuous (Ad (I := I) (G := G)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsModuleTopology ℝ (LeftInvariantDerivation I G) := isModuleTopologyOfFiniteDimensional
  have h : Continuous fun g : G ↦ (Ad (I := I) g : Module.End ℝ (LeftInvariantDerivation I G)) :=
    ((Module.finBasis ℝ _).continuous_iff_apply _).mpr fun _ ↦
      (contMDiff_Ad_apply (I := I) (G := G)).continuous.comp (continuous_id.prodMk continuous_const)
  refine continuous_lieEquiv_iff.mpr ⟨h, (h.comp continuous_inv).congr fun g ↦ ?_⟩
  simp [map_inv, LieEquiv.inv_eq_symm]

omit [T2Space G] in
/-- The determinant of the adjoint action depends continuously on the group element. -/
theorem continuous_det_Ad :
    Continuous fun g : G ↦ LinearMap.det (Ad (I := I) g).toLinearEquiv.toLinearMap := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have h : Continuous fun g : G ↦
      LinearMap.toContinuousLinearMap (Ad (I := I) g).toLinearEquiv.toLinearMap := by
    rw [continuous_clm_apply]
    exact fun X ↦ (contMDiff_Ad_apply (I := I) (G := G)).continuous.comp
      (continuous_id.prodMk continuous_const)
  exact ContinuousLinearMap.continuous_det.comp h

omit [T2Space G] in
/-- The adjoint action of an element of a connected subgroup has positive determinant. -/
theorem det_Ad_pos {K : Subgroup G} (hK : IsPreconnected (K : Set G)) {g : G} (hg : g ∈ K) :
    0 < LinearMap.det (Ad (I := I) g).toLinearEquiv.toLinearMap := by
  by_contra! hle
  have h1 : LinearMap.det (Ad (I := I) (1 : G)).toLinearEquiv.toLinearMap = 1 := by
    rw [map_one]
    exact LinearMap.det_id
  obtain ⟨x, -, hx⟩ := hK.intermediate_value hg K.one_mem
    (continuous_det_Ad (I := I)).continuousOn ⟨hle, h1 ▸ zero_le_one⟩
  exact (Ad (I := I) x).toLinearEquiv.isUnit_det'.ne_zero hx

omit [T2Space G] in
/-- The adjoint actions on the tangent space at the identity and on left-invariant derivations have
the same determinant. -/
theorem det_tangentAd (g : G) :
    LinearMap.det (tangentAd (I := I) g).toLinearEquiv.toLinearMap =
      LinearMap.det (Ad (I := I) g).toLinearEquiv.toLinearMap :=
  (LinearMap.det_eq_of_comp_eq (leftInvariantDerivationLieEquivGroupLieAlgebra
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))).toLinearEquiv
    (LinearMap.ext fun D ↦ leftInvariantDerivationLieEquivGroupLieAlgebra_Ad g D)).symm

end TauCeti.Lie
