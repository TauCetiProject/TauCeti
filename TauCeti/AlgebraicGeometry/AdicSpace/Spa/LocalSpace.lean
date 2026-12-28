/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization
public import TauCeti.Topology.Spectral.WLocal.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness

/-! # Locality of the adic spectrum of a Huber field

For a Huber field with nontrivial topology and a valuation ring of integral elements,
`isLocalSpace_spa_of_forall_mem_or_inv_mem` gives a common specialization of all points.
Under the same hypotheses, `existsUnique_isClosed_singleton_spa_of_forall_mem_or_inv_mem`
gives the unique closed point. The theorem
`isClosed_singleton_spa_iff_specialization_eq_closedPoint` identifies this point by its
specialization even for a valuation subring of a field with separately continuous addition.
For a local subring of power-bounded elements in a ring with separately continuous addition
and multiplication and nontrivial topology, `closedPoint_mem_reductionSpectrum` gives the
required membership and `isLocalSpace_reductionSpectrum` gives locality.
Under the hypotheses of `isLocalSpace_spa_of_forall_mem_or_inv_mem`,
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
  [Huber.IsHuberRing K] [NontrivialTopology K]

/-- For a Huber field with nontrivial topology whose ring of integral elements contains
each field element or its inverse, all points specialize to a common point. -/
theorem isLocalSpace_spa_of_forall_mem_or_inv_mem (P : Huber.Pair K)
    (hK : ∀ t : K, t ∈ P.plus ∨ t⁻¹ ∈ P.plus) : IsLocalSpace (spa P.plus) := by
  let V : ValuationSubring K := ⟨P.plus, hK⟩
  have : IsLocalRing P.plus := V.isLocalRing
  have hne : (spa P.plus).Nonempty := by
    refine Set.ne_empty_iff_nonempty.mp fun he ↦ not_isTopologicallyNilpotent_one K ?_
    have h := one_mem_closure_zero_of_spa_eq_empty _ P.isRingOfIntegralElements he
    rw [← specializes_iff_mem_closure, specializes_comm, specializes_iff_pure] at h
    simpa only [IsTopologicallyNilpotent, one_pow, Filter.Tendsto, Filter.map_const] using h
  obtain ⟨x⟩ := Set.nonempty_coe_sort.mpr hne
  obtain ⟨p, hp⟩ := (isLocalSpace_iff _).mp
    (isLocalSpace_reductionSpectrum P.isRingOfIntegralElements.isPowerBounded_of_mem)
  have hlift := specializingMap_specialization P.plus
  obtain ⟨z, _, hz⟩ := hlift (hp (specialization x))
  refine (isLocalSpace_iff _).mpr ⟨z, fun y ↦ ?_⟩
  obtain ⟨w, hy, hw⟩ := hlift (hp (specialization y))
  exact (specialization_injective_of_forall_mem_or_inv_mem hK (hw.trans hz.symm)) ▸ hy

/-- A point is closed exactly when its specialization is the closed point of the valuation ring. -/
theorem isClosed_singleton_spa_iff_specialization_eq_closedPoint
    {K : Type*} [Field K] [TopologicalSpace K] [SeparatelyContinuousAdd K]
    {Kplus : Subring K} (hK : ∀ t : K, t ∈ Kplus ∨ t⁻¹ ∈ Kplus) (x : spa Kplus) :
    letI : IsLocalRing Kplus := (⟨Kplus, hK⟩ : ValuationSubring K).isLocalRing
    IsClosed ({x} : Set (spa Kplus)) ↔ (specialization x).val = closedPoint Kplus := by
  let : IsLocalRing Kplus := (⟨Kplus, hK⟩ : ValuationSubring K).isLocalRing
  have hinj := specialization_injective_of_forall_mem_or_inv_mem hK
  have hcl := (specializingMap_iff_closure_singleton (continuous_specialization Kplus)).mp
    (specializingMap_specialization Kplus) x
  rw [← closure_eq_iff_isClosed, ← hinj.image_injective.eq_iff, hcl, Set.image_singleton,
    closure_eq_iff_isClosed]
  rw [(isClosed_reductionSpectrum Kplus).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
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
