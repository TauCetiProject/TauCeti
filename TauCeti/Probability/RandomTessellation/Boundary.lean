/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomTessellation.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.NonemptyCompacts
import TauCeti.Probability.RandomClosedSet.Operations

/-!
# The boundary of a random tessellation

The union of the cell frontiers of a locally finite tessellation is closed. It can be recovered
measurably from the cell counting measure: it hits an open set exactly when a positive number
of cells have a frontier hitting that open set. Translation of the cell measure translates the
boundary, so stationarity of a random tessellation gives a stationary random closed boundary.
For a tessellation of a finite-dimensional real normed space this boundary has Haar measure zero.

The cell and face process conventions follow R. Schneider and W. Weil,
*Stochastic and Integral Geometry*, Springer, 2008, Chapter 10, pp. 446–449.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Module

namespace TauCeti

attribute [local instance] compactsMeasurableSpace fellMeasurableSpace

section ClosedBoundary

variable {E : Type*} [TopologicalSpace E]

private def closedCellFrontier (K : NonemptyCompacts E) : Closeds E :=
  ⟨frontier (K : Set E), isClosed_frontier⟩

private theorem measurable_closedCellFrontier [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] : Measurable (closedCellFrontier (E := E)) :=
  measurable_fell_frontier.comp measurable_fell_toCloseds

/-- The closed boundary encoded by a measure on compact cells. Take the closure of the union
of the closed sets in the Fell support of the image measure under the frontier map. -/
def tessellationBoundary (μ : Measure (NonemptyCompacts E)) : Closeds E :=
  letI : TopologicalSpace (Closeds E) := fellTopology E
  Closeds.closure (⋃ F ∈ (μ.map closedCellFrontier).support, (F : Set E))

private theorem measurableSet_cellFrontier_hits [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] {U : Set E} (hU : IsOpen U) :
    MeasurableSet {K : NonemptyCompacts E | (frontier (K : Set E) ∩ U).Nonempty} :=
  measurable_closedCellFrontier (measurableSet_fell_setOf_inter_nonempty hU)

/-- The boundary encoded by a cell measure hits an open set exactly when the cells with
frontiers hitting that set have positive measure. -/
theorem tessellationBoundary_inter_nonempty_iff [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] (μ : Measure (NonemptyCompacts E)) {U : Set E}
    (hU : IsOpen U) :
    ((tessellationBoundary μ : Set E) ∩ U).Nonempty ↔
      0 < μ {K | (frontier (K : Set E) ∩ U).Nonempty} := by
  let : TopologicalSpace (Closeds E) := fellTopology E
  let : SecondCountableTopology (Closeds E) := secondCountableTopology_fell
  let ν := μ.map closedCellFrontier
  let H : Set (Closeds E) := {F | ((F : Set E) ∩ U).Nonempty}
  have hH : IsOpen H := isOpen_fell_setOf_inter_nonempty hU
  have hmap : ν H = μ {K | (frontier (K : Set E) ∩ U).Nonempty} :=
    Measure.map_apply measurable_closedCellFrontier (measurableSet_fell_setOf_inter_nonempty hU)
  rw [← hmap, tessellationBoundary, Closeds.coe_closure, closure_inter_open_nonempty_iff hU]
  simp only [iUnion_inter, nonempty_iUnion]
  constructor
  · rintro ⟨F, hF, hhit⟩
    exact (Measure.mem_support_iff_forall F).1 hF H (hH.mem_nhds hhit)
  · intro h
    obtain ⟨F, hhit, hF⟩ := Measure.nonempty_inter_support_of_pos h
    exact ⟨F, hF, hhit⟩

/-- The boundary is measurable from cell measures to closed sets with the Fell σ-algebra. -/
theorem measurable_tessellationBoundary [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] : Measurable (tessellationBoundary (E := E)) := by
  refine measurable_fell_of_inter_nonempty fun U hU ↦ ?_
  simp_rw [tessellationBoundary_inter_nonempty_iff _ hU]
  exact measurableSet_lt measurable_const
    (Measure.measurable_coe (measurableSet_cellFrontier_hits hU))

/-- For a locally finite family of cells the boundary encoded by the cell counting measure
is the union of the cell frontiers. -/
theorem coe_tessellationBoundary_count_restrict [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] {T : Set (NonemptyCompacts E)}
    (hT : LocallyFinite fun K : T ↦ ((K : NonemptyCompacts E) : Set E)) :
    (tessellationBoundary (Measure.count.restrict T) : Set E) =
      ⋃ K ∈ T, frontier (K : Set E) := by
  have hclosed : IsClosed (⋃ K ∈ T, frontier (K : Set E)) := by
    rw [← iUnion_subtype (s := fun K : T ↦ frontier ((K : NonemptyCompacts E) : Set E))]
    exact (hT.subset fun K ↦ K.val.isCompact.isClosed.frontier_subset).isClosed_iUnion
      fun _ ↦ isClosed_frontier
  have hhit (U : Set E) (hU : IsOpen U) :
      ((tessellationBoundary (Measure.count.restrict T) : Set E) ∩ U).Nonempty ↔
        ((⋃ K ∈ T, frontier (K : Set E)) ∩ U).Nonempty := by
    rw [tessellationBoundary_inter_nonempty_iff _ hU,
      Measure.restrict_apply (measurableSet_cellFrontier_hits hU),
      pos_iff_ne_zero, Measure.count_ne_zero_iff]
    simp only [iUnion_inter, Set.Nonempty, mem_inter_iff, mem_ofPred_eq]
    aesop
  ext x
  have hboundary := (tessellationBoundary (Measure.count.restrict T)).isClosed
  rw [← hboundary.closure_eq, ← hclosed.closure_eq]
  simp only [mem_closure_iff]
  exact forall_congr' fun U ↦ forall_congr' fun hU ↦ forall_congr' fun _ ↦ by
    simpa only [inter_comm U] using hhit U hU

end ClosedBoundary

section Translation

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- Translating the cell measure translates the closed boundary by the same vector. -/
theorem tessellationBoundary_map_shift (μ : Measure (NonemptyCompacts E)) (x : E) :
    tessellationBoundary (μ.map fun K ↦ NonemptyCompacts.shift (x, K)) =
      (tessellationBoundary μ).preimage (Homeomorph.addRight x).symm.continuous := by
  let e : E ≃ₜ E := Homeomorph.addRight x
  have hhit (U : Set E) (hU : IsOpen U) :
      ((tessellationBoundary (μ.map fun K ↦ NonemptyCompacts.shift (x, K)) : Set E) ∩
        U).Nonempty ↔
        ((e '' (tessellationBoundary μ : Set E)) ∩ U).Nonempty := by
    rw [← image_inter_preimage, image_nonempty, tessellationBoundary_inter_nonempty_iff _ hU,
      tessellationBoundary_inter_nonempty_iff _ (hU.preimage e.continuous),
      Measure.map_apply (NonemptyCompacts.measurable_shift_left x)
        (measurableSet_cellFrontier_hits hU)]
    suffices (fun K ↦ NonemptyCompacts.shift (x, K)) ⁻¹'
        {K | (frontier (K : Set E) ∩ U).Nonempty} =
        {K : NonemptyCompacts E | (frontier (K : Set E) ∩ e ⁻¹' U).Nonempty} by rw [this]
    ext K
    have hshift : (NonemptyCompacts.shift (x, K) : Set E) = e '' (K : Set E) :=
      NonemptyCompacts.coe_shift (x, K)
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, hshift, ← e.image_frontier,
      ← image_inter_preimage, image_nonempty]
  apply Closeds.ext
  rw [Closeds.coe_preimage, e.preimage_symm]
  ext y
  have hclosed := e.isClosedMap _ (tessellationBoundary μ).isClosed
  have hboundary := (tessellationBoundary (μ.map fun K ↦ NonemptyCompacts.shift (x, K))).isClosed
  rw [← hboundary.closure_eq, ← hclosed.closure_eq]
  simp only [mem_closure_iff]
  exact forall_congr' fun U ↦ forall_congr' fun hU ↦ forall_congr' fun _ ↦ by
    simpa only [inter_comm U] using hhit U hU

end Translation

section Random

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed boundary of a configuration, formed from its top-dimensional face measure.
On tessellations this is the union of the cell frontiers. -/
def cellBoundaries (T : Set (NonemptyCompacts E)) : Closeds E :=
  tessellationBoundary (faceMeasure (finrank ℝ E) T)

/-- The boundary of a configuration is recovered from its top-dimensional face measure. -/
theorem cellBoundaries_def (T : Set (NonemptyCompacts E)) :
    cellBoundaries T = tessellationBoundary (faceMeasure (finrank ℝ E) T) :=
  (rfl)

variable [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}

/-- The closed boundary of a tessellation is the union of the frontiers of its cells. -/
theorem IsTessellation.coe_cellBoundaries {T : Set (NonemptyCompacts E)}
    (hT : IsTessellation T) :
    (cellBoundaries T : Set E) = ⋃ K ∈ T, frontier (K : Set E) := by
  rw [cellBoundaries_def, hT.faceMeasure_finrank,
    coe_tessellationBoundary_count_restrict hT.locallyFinite]

/-- The boundary of a random tessellation is a random closed set. -/
theorem IsRandomTessellation.measurable_cellBoundaries (hX : IsRandomTessellation P X) :
    Measurable fun ω ↦ cellBoundaries (X ω) :=
  measurable_tessellationBoundary.comp (hX.measurable_faceMeasure _)

/-- The random closed boundary is almost surely the union of the cell frontiers. -/
theorem IsRandomTessellation.ae_coe_cellBoundaries (hX : IsRandomTessellation P X) :
    ∀ᵐ ω ∂P, (cellBoundaries (X ω) : Set E) = ⋃ K ∈ X ω, frontier (K : Set E) :=
  hX.ae_isTessellation.mono fun _ hT ↦ hT.coe_cellBoundaries

/-- The law of the boundary of a stationary random tessellation is invariant under translation. -/
theorem IsStationaryTessellation.map_shift_cellBoundaries_eq
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (x : E) :
    (P.map fun ω ↦ cellBoundaries (X ω)).map
        (fun F ↦ F.preimage (Homeomorph.addRight x).symm.continuous) =
      P.map fun ω ↦ cellBoundaries (X ω) := by
  have h := congrArg (Measure.map (tessellationBoundary (E := E)))
    (hs.map_shift_faceMeasure_eq hX (finrank ℝ E) x)
  have hmeas : Measurable fun ω ↦ (faceMeasure (finrank ℝ E) (X ω)).map
      fun K ↦ NonemptyCompacts.shift (x, K) :=
    (Measure.measurable_map _ (NonemptyCompacts.measurable_shift_left x)).comp
      (hX.measurable_faceMeasure _)
  rw [Measure.map_map measurable_tessellationBoundary hmeas,
    Measure.map_map measurable_tessellationBoundary (hX.measurable_faceMeasure _)] at h
  rw [Measure.map_map (measurable_fell_preimage (Homeomorph.addRight x).symm.continuous)
      hX.measurable_cellBoundaries]
  simpa only [Function.comp_def, tessellationBoundary_map_shift, cellBoundaries_def] using h

/-- The union of the cell frontiers is Haar-null. -/
theorem IsTessellation.addHaar_cellBoundaries [MeasurableSpace E] [BorelSpace E]
    {T : Set (NonemptyCompacts E)} (hT : IsTessellation T) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (cellBoundaries T : Set E) = 0 := by
  rw [hT.coe_cellBoundaries,
    ← iUnion_subtype (s := fun K : T ↦ frontier ((K : NonemptyCompacts E) : Set E))]
  have := hT.countable.to_subtype
  exact measure_iUnion_null fun K : T ↦ (hT.convex K K.property).addHaar_frontier μ

end Random

end TauCeti
