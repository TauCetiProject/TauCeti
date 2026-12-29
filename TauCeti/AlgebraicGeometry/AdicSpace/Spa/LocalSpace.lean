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

For a Huber field with nontrivial topology and a valuation ring of integral elements,
`isLocalSpace_spa_of_forall_mem_or_inv_mem` gives a common specialization of all points.
For a local subring of power-bounded elements in a commutative ring with separately
continuous addition and multiplication and nontrivial topology,
`isLocalSpace_reductionSpectrum` gives locality of the reduction spectrum.

## References

* Scholze, Étale cohomology of diamonds, §7, Definition 7.1.
* Gleason, §4.1, via `specializationHomeomorph`.
-/

public section

open Topology IsLocalRing

namespace TauCeti.ValuationSpectrum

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

end TauCeti.ValuationSpectrum
