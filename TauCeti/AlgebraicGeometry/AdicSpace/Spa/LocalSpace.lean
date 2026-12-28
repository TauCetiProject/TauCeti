/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization
public import TauCeti.Topology.Spectral.WLocal.Basic

/-! # Locality of the adic spectrum of a Tate field

For a Tate field with nontrivial topology and a valuation ring of integral elements,
`isLocalSpace_spa_of_forall_mem_or_inv_mem` gives a common specialization of all points.
Under the same hypotheses, `existsUnique_isClosed_singleton_spa_of_forall_mem_or_inv_mem`
gives the unique closed point. The theorem
`isClosed_singleton_spa_iff_specialization_eq_closedPoint` identifies this point by its
specialization, and `closedPoint_mem_reductionSpectrum` gives the required membership.
The theorem
`connectedSpace_spa_of_forall_mem_or_inv_mem` gives connectedness and
`openCoversSplit_spa_of_forall_mem_or_inv_mem` gives splitting.

## References

* Scholze, Étale cohomology of diamonds, §7, Definition 7.1.
* Gleason, §4.1, via `specializationHomeomorph`.
-/

public section

open Topology IsLocalRing

namespace TauCeti.ValuationSpectrum

/-- The closed point of a local subring of power-bounded elements lies in its reduction spectrum. -/
theorem closedPoint_mem_reductionSpectrum {A : Type*} [CommRing A] [TopologicalSpace A]
    [SeparatelyContinuousAdd A] [SeparatelyContinuousMul A] [NontrivialTopology A]
    {Aplus : Subring A}
    (h : ∀ x ∈ Aplus, Huber.IsPowerBounded x) [IsLocalRing Aplus] :
    closedPoint Aplus ∈ reductionSpectrum Aplus := by
  refine mem_reductionSpectrum_iff.mpr fun a ha ↦ ?_
  simp only [IsLocalRing.closedPoint, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact Aplus.not_isUnit_of_isTopologicallyNilpotent h ha

/-- A local subring of power-bounded elements gives a local reduction spectrum. -/
theorem isLocalSpace_reductionSpectrum {A : Type*} [CommRing A] [TopologicalSpace A]
    [SeparatelyContinuousAdd A] [SeparatelyContinuousMul A] [NontrivialTopology A]
    {Aplus : Subring A}
    (h : ∀ x ∈ Aplus, Huber.IsPowerBounded x) [IsLocalRing Aplus] :
    IsLocalSpace (reductionSpectrum Aplus) := by
  have hc := closedPoint_mem_reductionSpectrum h
  exact (isLocalSpace_iff _).mpr ⟨⟨closedPoint Aplus, hc⟩, fun x ↦
    IsInducing.subtypeVal.specializes_iff.mp (specializes_closedPoint x.val)⟩

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [Huber.IsTateRing K] [NontrivialTopology K]

/-- For a Tate field with nontrivial topology whose ring of integral elements contains
each field element or its inverse, all points specialize to a common point. -/
theorem isLocalSpace_spa_of_forall_mem_or_inv_mem (P : Huber.Pair K)
    (hK : ∀ t : K, t ∈ P.plus ∨ t⁻¹ ∈ P.plus) : IsLocalSpace (spa P.plus) := by
  let V : ValuationSubring K := ⟨P.plus, hK⟩
  have : IsLocalRing P.plus := V.isLocalRing
  exact (specializationHomeomorph P hK).isLocalSpace_iff.mpr
    (isLocalSpace_reductionSpectrum P.isRingOfIntegralElements.isPowerBounded_of_mem)

/-- A point is closed exactly when its specialization is the closed point of the valuation ring. -/
theorem isClosed_singleton_spa_iff_specialization_eq_closedPoint
    {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [Huber.IsHuberRing K]
    {Kplus : Subring K} (hK : ∀ t : K, t ∈ Kplus ∨ t⁻¹ ∈ Kplus) (x : spa Kplus) :
    letI : IsLocalRing Kplus := (⟨Kplus, hK⟩ : ValuationSubring K).isLocalRing
    IsClosed ({x} : Set (spa Kplus)) ↔ (specialization x).val = closedPoint Kplus := by
  let : IsLocalRing Kplus := (⟨Kplus, hK⟩ : ValuationSubring K).isLocalRing
  have he : IsClosedEmbedding (specialization (Aplus := Kplus)) :=
    .of_continuous_injective_isClosedMap (continuous_specialization Kplus)
      (specialization_injective_of_forall_mem_or_inv_mem hK) (isClosedMap_specialization Kplus)
  rw [he.isClosed_iff_image_isClosed, Set.image_singleton,
    (isClosed_reductionSpectrum Kplus).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    Set.image_singleton, PrimeSpectrum.isClosed_singleton_iff_isMaximal, IsLocalRing.isMaximal_iff,
    PrimeSpectrum.ext_iff]
  rfl

/-- Under the hypotheses of `isLocalSpace_spa_of_forall_mem_or_inv_mem`, the adic spectrum has
a unique closed point. -/
theorem existsUnique_isClosed_singleton_spa_of_forall_mem_or_inv_mem (P : Huber.Pair K)
    (hK : ∀ t : K, t ∈ P.plus ∨ t⁻¹ ∈ P.plus) :
    ∃! x : spa P.plus, IsClosed ({x} : Set (spa P.plus)) :=
  (isLocalSpace_iff_existsUnique_isClosed_singleton _).mp
    (isLocalSpace_spa_of_forall_mem_or_inv_mem P hK)

/-- Under the hypotheses of `isLocalSpace_spa_of_forall_mem_or_inv_mem`, the adic spectrum
is connected. -/
theorem connectedSpace_spa_of_forall_mem_or_inv_mem (P : Huber.Pair K)
    (hK : ∀ t : K, t ∈ P.plus ∨ t⁻¹ ∈ P.plus) : ConnectedSpace (spa P.plus) := by
  have := isLocalSpace_spa_of_forall_mem_or_inv_mem P hK
  exact IsLocalSpace.connectedSpace

/-- Under the hypotheses of `isLocalSpace_spa_of_forall_mem_or_inv_mem`, every open cover splits. -/
theorem openCoversSplit_spa_of_forall_mem_or_inv_mem (P : Huber.Pair K)
    (hK : ∀ t : K, t ∈ P.plus ∨ t⁻¹ ∈ P.plus) : OpenCoversSplit (spa P.plus) := by
  have := isLocalSpace_spa_of_forall_mem_or_inv_mem P hK
  exact IsLocalSpace.openCoversSplit

end TauCeti.ValuationSpectrum
