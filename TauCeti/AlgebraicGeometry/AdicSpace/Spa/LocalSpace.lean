/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization
public import TauCeti.Topology.LocalSpace
public import TauCeti.Topology.Spectral.WLocal.Basic
import TauCeti.RingTheory.Huber.Pair.Complete
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Locality of the adic spectrum of a Tate field

For a Tate field with nontrivial topology and a valuation ring of integral elements,
`isLocalSpace_spa_of_forall_mem_or_inv_mem` gives a common specialization of all points.
Under the same hypotheses, `existsUnique_isClosed_singleton_spa_of_forall_mem_or_inv_mem`
gives the unique closed point,
`connectedSpace_spa_of_forall_mem_or_inv_mem` gives connectedness and
`openCoversSplit_spa_of_forall_mem_or_inv_mem` gives splitting.

## References

* Scholze, Étale cohomology of diamonds, §7, Definition 7.1.
* Gleason, §4.1, via `specializationHomeomorph`.
-/

public section

open Topology IsLocalRing

namespace TauCeti.ValuationSpectrum

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [Huber.IsTateRing K] [NontrivialTopology K]

/-- For a Tate field with nontrivial topology whose ring of integral elements contains
each field element or its inverse, all points specialize to a common point. -/
theorem isLocalSpace_spa_of_forall_mem_or_inv_mem (P : Huber.Pair K)
    (hK : ∀ t : K, t ∈ P.plus ∨ t⁻¹ ∈ P.plus) : IsLocalSpace (spa P.plus) := by
  let V : ValuationSubring K := ⟨P.plus, hK⟩
  have : IsLocalRing P.plus := V.isLocalRing
  have hc : closedPoint P.plus ∈ reductionSpectrum P.plus := by
    refine mem_reductionSpectrum_iff.mpr fun a ha ↦ ?_
    exact mem_nonunits_iff.mpr
      (P.isRingOfIntegralElements.not_isUnit_of_isTopologicallyNilpotent ha)
  let e := specializationHomeomorph P hK
  refine (isLocalSpace_iff _).mpr ⟨e.symm ⟨closedPoint P.plus, hc⟩, fun x ↦ ?_⟩
  have h : e x ⤳ (⟨closedPoint P.plus, hc⟩ : reductionSpectrum P.plus) :=
    IsInducing.subtypeVal.specializes_iff.mp (specializes_closedPoint (e x).val)
  simpa only [e.symm_apply_apply] using h.map e.symm.continuous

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
  obtain ⟨s, hs⟩ := IsLocalSpace.exists_forall_specializes (X := spa P.plus)
  refine { toNonempty := ⟨s⟩, isPreconnected_univ := ?_ }
  intro U V hU hV hcover hUs hVs
  rcases hcover (Set.mem_univ s) with hu | hv
  · obtain ⟨x, _, hx⟩ := hVs
    exact ⟨x, Set.mem_univ _, (hs x).mem_open hU hu, hx⟩
  · obtain ⟨x, _, hx⟩ := hUs
    exact ⟨x, Set.mem_univ _, hx, (hs x).mem_open hV hv⟩

/-- Under the hypotheses of `isLocalSpace_spa_of_forall_mem_or_inv_mem`, every open cover splits. -/
theorem openCoversSplit_spa_of_forall_mem_or_inv_mem (P : Huber.Pair K)
    (hK : ∀ t : K, t ∈ P.plus ∨ t⁻¹ ∈ P.plus) : OpenCoversSplit (spa P.plus) := by
  have h := (isLocalSpace_iff_forall_univ_mem _).mp (isLocalSpace_spa_of_forall_mem_or_inv_mem P hK)
  refine (openCoversSplit_def _).mpr fun 𝒰 ho hc ↦ ⟨fun _ ↦ Set.univ, fun x ↦
    ⟨h 𝒰 ho hc, Set.mem_univ x⟩, fun U ↦ ?_⟩
  by_cases hU : Set.univ = U
  · subst U
    simp
  · simp [hU]

end TauCeti.ValuationSpectrum
