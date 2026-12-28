/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization
public import TauCeti.Topology.LocalSpace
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

/-- The closed point of a local ring of integral elements belongs to its reduction spectrum. -/
theorem closedPoint_mem_reductionSpectrum {A : Type*} [CommRing A] [TopologicalSpace A]
    [NonarchimedeanRing A] [NontrivialTopology A] {Aplus : Subring A}
    (h : Huber.IsRingOfIntegralElements Aplus) [IsLocalRing Aplus] :
    closedPoint Aplus ∈ reductionSpectrum Aplus := by
  refine mem_reductionSpectrum_iff.mpr fun a ha ↦ ?_
  simp only [IsLocalRing.closedPoint, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact Aplus.not_isUnit_of_isTopologicallyNilpotent h.isPowerBounded_of_mem ha

/-- A local ring of integral elements gives a local reduction spectrum. -/
theorem isLocalSpace_reductionSpectrum {A : Type*} [CommRing A] [TopologicalSpace A]
    [NonarchimedeanRing A] [NontrivialTopology A] {Aplus : Subring A}
    (h : Huber.IsRingOfIntegralElements Aplus) [IsLocalRing Aplus] :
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
    (isLocalSpace_reductionSpectrum P.isRingOfIntegralElements)

/-- A point is closed exactly when its specialization is the closed point of the ring of
integral elements. -/
theorem isClosed_singleton_spa_iff_specialization_eq_closedPoint (P : Huber.Pair K)
    (hK : ∀ t : K, t ∈ P.plus ∨ t⁻¹ ∈ P.plus) (x : spa P.plus) :
    letI : IsLocalRing P.plus := (⟨P.plus, hK⟩ : ValuationSubring K).isLocalRing
    IsClosed ({x} : Set (spa P.plus)) ↔ (specialization x).val = closedPoint P.plus := by
  let : IsLocalRing P.plus := (⟨P.plus, hK⟩ : ValuationSubring K).isLocalRing
  let := isLocalSpace_spa_of_forall_mem_or_inv_mem P hK
  let e := specializationHomeomorph P hK
  let s : reductionSpectrum P.plus := ⟨closedPoint P.plus,
    closedPoint_mem_reductionSpectrum P.isRingOfIntegralElements⟩
  have hs (y : spa P.plus) : e y ⤳ s :=
    IsInducing.subtypeVal.specializes_iff.mp (specializes_closedPoint (e y).val)
  have hspec : e x = specialization x := congrFun (coe_specializationHomeomorph P hK) x
  rw [← hspec, IsLocalSpace.isClosed_singleton_iff]
  constructor
  · intro hx
    have h := (hx (e.symm s)).map e.continuous
    rw [e.apply_symm_apply] at h
    exact congrArg Subtype.val ((hs x).antisymm h).eq
  · intro hx y
    have he : e x = s := Subtype.ext hx
    have h := (hs y).map e.symm.continuous
    rw [← he, e.symm_apply_apply, e.symm_apply_apply] at h
    exact h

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
