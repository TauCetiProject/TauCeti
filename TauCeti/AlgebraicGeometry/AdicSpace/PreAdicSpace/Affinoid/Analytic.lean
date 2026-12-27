/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyTate
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Discreteness

/-!
# Tate charts on the analytic locus of an affinoid

The analytic open subspace of a spectrum is quasi-compact and is empty exactly when the
separated quotient of the ring is discrete. Finite generators of an ideal
of definition give an explicit cover by Tate affinoids, even over a non-Tate ring.
The results take any open immersion with image the analytic points, so they apply to both
the pre-adic and the adic analytic-locus inclusions.

We transport the rational cover of `ValuationSpectrum.spaAnalytic` and the Tate charts of
`PreAdicSpace.LocallyTate` to this open subspace. See Wedhorn, *Adic Spaces*,
arXiv:1910.05934v1, Remarks 7.40 and 7.50 and Proposition 7.49(2).
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.ValuationSpectrum

open Huber PreAdicSpace

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} {Aplus : Subring A}
  {hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a} {hP : P.ringOfDefinition ≤ Aplus}
  {U : PreAdicSpace.{u}} (i : U ⟶ presentationLimitPreAdicSpace P Aplus hAplus hP)
  (hi : Set.range i.base = (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints)

include hi

/-- The analytic open subspace of an adic spectrum is quasi-compact. -/
theorem compactSpace_of_range_eq_analyticPoints [IsOpenImmersion i] : CompactSpace U := by
  rw [← isCompact_univ_iff, i.isOpenEmbedding.isInducing.isCompact_iff, Set.image_univ,
    hi, analyticPoints_presentationLimitPreAdicSpace]
  exact isCompact_val_preimage_spaAnalytic P Aplus

private theorem isEmpty_iff_spaAnalytic_eq_empty_of_range_eq_analyticPoints :
    IsEmpty U ↔ spaAnalytic Aplus = ∅ := by
  have hempty : (Subtype.val ⁻¹' spaAnalytic Aplus : Set (spa Aplus)) = ∅ ↔
      spaAnalytic Aplus = ∅ := by
    rw [Subtype.preimage_coe_eq_empty, Set.inter_eq_right.mpr (spaAnalytic_subset_spa Aplus)]
  rw [← Set.range_eq_empty_iff (f := i.base), hi, analyticPoints_presentationLimitPreAdicSpace]
  exact hempty

/-- The analytic locus is empty exactly when the separated quotient is discrete. -/
theorem isEmpty_iff_discrete_separationQuotient_of_range_eq_analyticPoints :
    IsEmpty U ↔ DiscreteTopology (SeparationQuotient A) := by
  have : IsHuberRing A := ⟨⟨P⟩⟩
  have hle : Aplus ≤ powerBoundedSubring A := fun _ ha ↦ mem_powerBoundedSubring.mpr (hAplus ha)
  exact (isEmpty_iff_spaAnalytic_eq_empty_of_range_eq_analyticPoints i hi).trans
    (spaAnalytic_eq_empty_iff_discrete_separationQuotient Aplus hle)

/-- For a separated ring, the analytic locus is empty exactly when the topology is discrete. -/
theorem isEmpty_iff_discreteTopology_of_range_eq_analyticPoints [T0Space A] :
    IsEmpty U ↔ DiscreteTopology A := by
  have : IsHuberRing A := ⟨⟨P⟩⟩
  have hle : Aplus ≤ powerBoundedSubring A := fun _ ha ↦ mem_powerBoundedSubring.mpr (hAplus ha)
  exact (isEmpty_iff_spaAnalytic_eq_empty_of_range_eq_analyticPoints i hi).trans
    (spaAnalytic_eq_empty_iff_discreteTopology Aplus hle)

omit hi

variable (T : Finset A)

/-- A finite family spanning an open ideal covers any space mapping
into the analytic locus by the inverse images of the rational domains `R(T/t)`. -/
theorem iSup_map_spaBasicOpen_eq_top_of_range_subset_analyticPoints
    (hi : Set.range i.base ⊆ (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    (⨆ t ∈ T, (Opens.map i.base).obj (spaBasicOpen Aplus T t)) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have hx := hi (Set.mem_range_self x)
  rw [analyticPoints_presentationLimitPreAdicSpace] at hx
  obtain ⟨t, ht, h⟩ := Set.mem_iUnion₂.mp
    (spaAnalytic_subset_biUnion_rationalSubset Aplus T hT (Set.mem_preimage.mp hx))
  exact Opens.mem_iSup.mpr ⟨t, Opens.mem_iSup.mpr ⟨ht, mem_spaBasicOpen.mpr h⟩⟩

/-- Rational domains with topologically nilpotent denominator remain Tate affinoids on
any open subspace containing the analytic locus. This applies to every denominator in a
generating set of the ideal of definition in the ring of definition. -/
theorem map_spaBasicOpen_mem_tateAffinoidOpens_of_analyticPoints_subset_range
    [IsOpenImmersion i]
    (hi : (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints ⊆ Set.range i.base)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) {s : A} (hs : IsTopologicallyNilpotent s) :
    (Opens.map i.base).obj (spaBasicOpen Aplus T s) ∈ U.tateAffinoidOpens := by
  have hV := spaBasicOpen_mem_tateAffinoidOpens_of_isTopologicallyNilpotent
    P Aplus hAplus hP hT hs
  exact (map_base_mem_propOpens_iff isTateAffinoid i
    ((subset_analyticPoints_of_mem_tateAffinoidOpens hV).trans hi)).mpr hV

end TauCeti.ValuationSpectrum
