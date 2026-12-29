/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization
public import TauCeti.Topology.LocalSpace
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness

/-! # Locality of the adic spectrum of a Huber field

Locality gives connectedness via `IsLocalSpace.connectedSpace`. It also implies that every
open cover splits via `IsLocalSpace.openCoversSplit`, the splitting condition in Definition 7.1.

For a valuation subring of a field with separately continuous addition,
`isLocalSpace_spa_of_nonempty` proves locality when the adic spectrum is nonempty.
For a Huber field with nontrivial topology and a valuation subring of power-bounded elements,
`isLocalSpace_spa_of_forall_mem_or_inv_mem` gives a common specialization of all points.
For a local subring, `isLocalSpace_reductionSpectrum_of_nonempty` proves locality whenever
the reduction spectrum is nonempty. For a local subring of power-bounded elements
in a commutative ring with separately continuous addition and multiplication and a nontrivial
topology, `isLocalSpace_reductionSpectrum` gives locality of the reduction spectrum.

## References

* Scholze, Étale cohomology of diamonds, §7, Definition 7.1.
-/

public section

open Topology IsLocalRing

namespace TauCeti.ValuationSpectrum

/-- The nonempty reduction spectrum of a local subring is local. -/
theorem isLocalSpace_reductionSpectrum_of_nonempty {A : Type*} [CommRing A] [TopologicalSpace A]
    {Aplus : Subring A} [IsLocalRing Aplus] (hne : (reductionSpectrum Aplus).Nonempty) :
    IsLocalSpace (reductionSpectrum Aplus) := by
  have : Nonempty (reductionSpectrum Aplus) := Set.nonempty_coe_sort.mpr hne
  have hf := (isClosed_reductionSpectrum Aplus).isClosedEmbedding_subtypeVal.isClosedMap
  exact hf.specializingMap.isLocalSpace (fun x ↦ specializes_closedPoint x)
    (Set.subsingleton_singleton.preimage Subtype.val_injective)

/-- If the ambient topology is nontrivial and addition and multiplication are separately
continuous, a local subring of power-bounded elements has a local reduction spectrum. -/
theorem isLocalSpace_reductionSpectrum {A : Type*} [CommRing A] [TopologicalSpace A]
    [SeparatelyContinuousAdd A] [SeparatelyContinuousMul A] [NontrivialTopology A]
    {Aplus : Subring A}
    (h : ∀ x ∈ Aplus, Huber.IsPowerBounded x) [IsLocalRing Aplus] :
    IsLocalSpace (reductionSpectrum Aplus) :=
  isLocalSpace_reductionSpectrum_of_nonempty ⟨_, closedPoint_mem_reductionSpectrum h⟩

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- If the plus ring is a valuation subring, all points of a nonempty adic spectrum
specialize to a common point. -/
theorem isLocalSpace_spa_of_nonempty [SeparatelyContinuousAdd K] {Kplus : Subring K}
    (hK : ∀ t : K, t ∈ Kplus ∨ t⁻¹ ∈ Kplus) (hne : (spa Kplus).Nonempty) :
    IsLocalSpace (spa Kplus) := by
  let : IsLocalRing Kplus := (⟨Kplus, hK⟩ : ValuationSubring K).isLocalRing
  have hspa : Nonempty (spa Kplus) := Set.nonempty_coe_sort.mpr hne
  let x := hspa.some
  have hl := isLocalSpace_reductionSpectrum_of_nonempty (Aplus := Kplus)
    ⟨_, (specialization x).property⟩
  obtain ⟨p, hp⟩ := (isLocalSpace_iff _).mp hl
  exact (specializingMap_specialization Kplus).isLocalSpace hp
    (Set.subsingleton_singleton.preimage (specialization_injective_of_forall_mem_or_inv_mem hK))

variable [IsTopologicalRing K] [Huber.IsHuberRing K] [NontrivialTopology K]

/-- For a Huber field with nontrivial topology and a valuation subring of power-bounded
elements, all points of the adic spectrum specialize to a common point. -/
theorem isLocalSpace_spa_of_forall_mem_or_inv_mem {Kplus : Subring K}
    (hplus : Kplus ≤ Huber.powerBoundedSubring K)
    (hK : ∀ t : K, t ∈ Kplus ∨ t⁻¹ ∈ Kplus) : IsLocalSpace (spa Kplus) := by
  apply isLocalSpace_spa_of_nonempty hK
  apply Set.Nonempty.mono (spa_antitone hplus)
  refine Set.ne_empty_iff_nonempty.mp fun he ↦ not_isTopologicallyNilpotent_one K ?_
  rw [← Huber.Pair.powerBounded_plus] at he
  have h := one_mem_closure_zero_of_spa_eq_empty _
    (Huber.Pair.powerBounded K).isRingOfIntegralElements he
  rw [← specializes_iff_mem_closure, specializes_comm] at h
  exact isTopologicallyNilpotent_one_iff_specializes.mpr h

end TauCeti.ValuationSpectrum
