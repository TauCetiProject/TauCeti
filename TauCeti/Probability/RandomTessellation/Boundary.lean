/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.RandomTessellation.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.Basic
public import TauCeti.Probability.RandomClosedSet.Invariance

import Mathlib.Analysis.Convex.Measure
import TauCeti.Probability.RandomClosedSet.Operations
import TauCeti.Topology.Algebra.Module.SecondCountable
import TauCeti.Topology.Closure

/-!
# The boundary of a random tessellation

The union of the cell frontiers of a locally finite tessellation is closed. It can be recovered
measurably from the cell counting measure: it hits an open set exactly when a positive number
of cells have a frontier hitting that open set. Translation of the cell measure translates the
boundary, so stationarity of a random tessellation gives a stationary random closed boundary.
For a tessellation of a finite-dimensional real normed space this boundary has Haar measure zero.
A point off the boundary lies in the interior of exactly one cell. Averaging over the points,
under an s-finite base measure the boundary of a stationary random tessellation misses every fixed
point almost surely, so that point lies almost surely in the interior of exactly one cell.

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

/-- The closed boundary encoded by a measure on compact cells. Take the closure of the union
of the closed sets in the Fell support of the image measure under the frontier map. -/
def _root_.MeasureTheory.Measure.cellMeasureBoundary (μ : Measure (NonemptyCompacts E)) :
    Closeds E :=
  letI : TopologicalSpace (Closeds E) := fellTopology E
  sSup (μ.map fun K : NonemptyCompacts E ↦
    (⟨frontier (K : Set E), isClosed_frontier⟩ : Closeds E)).support

/-- The boundary encoded by a cell measure is the supremum of the closed sets in the Fell
support of the image measure under the frontier map. -/
theorem _root_.MeasureTheory.Measure.cellMeasureBoundary_def (μ : Measure (NonemptyCompacts E)) :
    μ.cellMeasureBoundary =
      letI : TopologicalSpace (Closeds E) := fellTopology E
      sSup (μ.map fun K : NonemptyCompacts E ↦
        (⟨frontier (K : Set E), isClosed_frontier⟩ : Closeds E)).support :=
  (rfl)

/-- The boundary encoded by a cell measure hits an open set exactly when the cells with
frontiers hitting that set have positive measure. -/
theorem _root_.MeasureTheory.Measure.cellMeasureBoundary_inter_nonempty_iff
    [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] (μ : Measure (NonemptyCompacts E)) {U : Set E}
    (hU : IsOpen U) :
    ((μ.cellMeasureBoundary : Set E) ∩ U).Nonempty ↔
      0 < μ {K | (frontier (K : Set E) ∩ U).Nonempty} := by
  let : TopologicalSpace (Closeds E) := fellTopology E
  let : SecondCountableTopology (Closeds E) := secondCountableTopology_fell
  let ν := μ.map fun K : NonemptyCompacts E ↦
    (⟨frontier (K : Set E), isClosed_frontier⟩ : Closeds E)
  let H : Set (Closeds E) := {F | ((F : Set E) ∩ U).Nonempty}
  have hH : IsOpen H := isOpen_fell_setOf_inter_nonempty hU
  have hmap : ν H = μ {K | (frontier (K : Set E) ∩ U).Nonempty} :=
    Measure.map_apply measurable_fell_nonemptyCompacts_frontier
      (measurableSet_fell_setOf_inter_nonempty hU)
  rw [← hmap, μ.cellMeasureBoundary_def, Closeds.coe_sSup, sUnion_image,
    closure_inter_open_nonempty_iff hU]
  simp only [iUnion_inter, nonempty_iUnion]
  constructor
  · rintro ⟨F, hF, hhit⟩
    exact (Measure.mem_support_iff_forall F).1 hF H (hH.mem_nhds hhit)
  · intro h
    obtain ⟨F, hhit, hF⟩ := Measure.nonempty_inter_support_of_pos h
    exact ⟨F, hF, hhit⟩

/-- A point belongs to the boundary encoded by a cell measure if and only if every open
neighbourhood of it meets the frontiers of a positive measure of cells. -/
theorem _root_.MeasureTheory.Measure.mem_cellMeasureBoundary_iff [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] (μ : Measure (NonemptyCompacts E)) {x : E} :
    x ∈ μ.cellMeasureBoundary ↔
      ∀ U, IsOpen U → x ∈ U → 0 < μ {K | (frontier (K : Set E) ∩ U).Nonempty} := by
  rw [← SetLike.mem_coe, ← μ.cellMeasureBoundary.isClosed.closure_eq, mem_closure_iff]
  exact forall_congr' fun U ↦ forall_congr' fun hU ↦ forall_congr' fun _ ↦ by
    rw [inter_comm, μ.cellMeasureBoundary_inter_nonempty_iff hU]

/-- The boundary is measurable from cell measures to closed sets with the Fell σ-algebra. -/
theorem measurable_cellMeasureBoundary [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] : Measurable (Measure.cellMeasureBoundary (E := E)) := by
  refine measurable_fell_of_inter_nonempty fun U hU ↦ ?_
  simp_rw [Measure.cellMeasureBoundary_inter_nonempty_iff _ hU]
  exact measurableSet_lt measurable_const
    (Measure.measurable_coe hU.measurableSet_nonemptyCompacts_frontier_inter_nonempty)

/-- For a locally finite family of cells the boundary encoded by the cell counting measure
is the union of the cell frontiers. -/
@[simp]
theorem _root_.LocallyFinite.coe_cellMeasureBoundary_count_restrict [T2Space E]
    [LocallyCompactSpace E]
    [SecondCountableTopology E] {T : Set (NonemptyCompacts E)}
    (hT : LocallyFinite fun K : T ↦ ((K : NonemptyCompacts E) : Set E)) :
    ((Measure.count.restrict T).cellMeasureBoundary : Set E) =
      ⋃ K ∈ T, frontier (K : Set E) := by
  have hclosed : IsClosed (⋃ K ∈ T, frontier (K : Set E)) := by
    rw [← iUnion_subtype (s := fun K : T ↦ frontier ((K : NonemptyCompacts E) : Set E))]
    exact (hT.subset fun K ↦ K.val.isCompact.isClosed.frontier_subset).isClosed_iUnion
      fun _ ↦ isClosed_frontier
  have hhit (U : Set E) (hU : IsOpen U) :
      (((Measure.count.restrict T).cellMeasureBoundary : Set E) ∩ U).Nonempty ↔
        ((⋃ K ∈ T, frontier (K : Set E)) ∩ U).Nonempty := by
    rw [Measure.cellMeasureBoundary_inter_nonempty_iff _ hU,
      Measure.restrict_apply hU.measurableSet_nonemptyCompacts_frontier_inter_nonempty,
      pos_iff_ne_zero, Measure.count_ne_zero_iff]
    rw [inter_nonempty_iff_exists_right, iUnion₂_inter, nonempty_biUnion]
    simp only [mem_ofPred_eq]
  exact (Measure.count.restrict T).cellMeasureBoundary.isClosed.eq_of_inter_nonempty_iff
    hclosed hhit

/-- Pushing a cell measure forward under a homeomorphism carries its closed boundary to the
image of that boundary, expressed as the preimage under the inverse homeomorphism. -/
theorem _root_.MeasureTheory.Measure.cellMeasureBoundary_map
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    {F : Type*} [TopologicalSpace F] (μ : Measure (NonemptyCompacts E)) (e : E ≃ₜ F) :
    (μ.map (NonemptyCompacts.map e e.continuous)).cellMeasureBoundary =
      μ.cellMeasureBoundary.preimage e.symm.continuous := by
  have : T2Space F := e.t2Space
  have : LocallyCompactSpace F := e.locallyCompactSpace_iff.mp inferInstance
  have : SecondCountableTopology F := e.symm.secondCountableTopology
  have hhit (U : Set F) (hU : IsOpen U) :
      (((μ.map (NonemptyCompacts.map e e.continuous)).cellMeasureBoundary : Set F) ∩ U).Nonempty ↔
      ((e '' (μ.cellMeasureBoundary : Set E)) ∩ U).Nonempty := by
    rw [Set.image_inter_nonempty_iff, Measure.cellMeasureBoundary_inter_nonempty_iff _ hU,
      μ.cellMeasureBoundary_inter_nonempty_iff (hU.preimage e.continuous),
      Measure.map_apply e.isClosedEmbedding.measurableEmbedding_nonemptyCompacts_map.measurable
        hU.measurableSet_nonemptyCompacts_frontier_inter_nonempty]
    suffices NonemptyCompacts.map e e.continuous ⁻¹'
        {K | (frontier (K : Set F) ∩ U).Nonempty} =
        {K : NonemptyCompacts E | (frontier (K : Set E) ∩ e ⁻¹' U).Nonempty} by rw [this]
    ext K
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, NonemptyCompacts.coe_map, ← e.image_frontier,
      Set.image_inter_nonempty_iff]
  apply Closeds.ext
  rw [Closeds.coe_preimage, e.preimage_symm]
  exact IsClosed.eq_of_inter_nonempty_iff
    (μ.map (NonemptyCompacts.map e e.continuous)).cellMeasureBoundary.isClosed
    (e.isClosedMap _ μ.cellMeasureBoundary.isClosed) hhit

/-- Translating the cell measure translates the closed boundary by the same vector. -/
theorem _root_.MeasureTheory.Measure.cellMeasureBoundary_map_shift
    [AddGroup E] [ContinuousAdd E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    (μ : Measure (NonemptyCompacts E)) (x : E) :
    (μ.map fun K ↦ NonemptyCompacts.shift (x, K)).cellMeasureBoundary =
      μ.cellMeasureBoundary.preimage (Homeomorph.addRight x).symm.continuous := by
  simpa only [NonemptyCompacts.shift_def, Homeomorph.coe_addRight] using
    μ.cellMeasureBoundary_map (Homeomorph.addRight x)

end ClosedBoundary

section Random

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The closed boundary of a configuration, formed from its `finrank ℝ E`-face measure.
In finite dimension this is the top-dimensional face measure. On Hausdorff real topological
vector space tessellations the boundary is the union of the cell frontiers. -/
def _root_.Set.tessellationBoundary (T : Set (NonemptyCompacts E)) : Closeds E :=
  (faceMeasure (finrank ℝ E) T).cellMeasureBoundary

/-- The boundary of a configuration is recovered from its `finrank ℝ E`-face measure, which
counts top-dimensional faces when `E` is finite-dimensional. -/
theorem _root_.Set.tessellationBoundary_def (T : Set (NonemptyCompacts E)) :
    T.tessellationBoundary = (faceMeasure (finrank ℝ E) T).cellMeasureBoundary :=
  (rfl)

/-- A continuous affine equivalence sends a configuration's closed boundary to the image of
that boundary, expressed as the preimage under the inverse equivalence. -/
theorem _root_.Set.tessellationBoundary_image_map
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (T : Set (NonemptyCompacts E)) (e : E ≃ᴬ[ℝ] F) :
    ((fun K ↦ K.map e e.continuous) '' T).tessellationBoundary =
      T.tessellationBoundary.preimage e.symm.continuous := by
  rw [Set.tessellationBoundary_def, ← e.toAffineEquiv.linear.finrank_eq, faceMeasure_image_map,
    T.tessellationBoundary_def]
  -- The underlying homeomorphism has the same forward and inverse functions as e.
  exact (faceMeasure (finrank ℝ E) T).cellMeasureBoundary_map e.toHomeomorph

/-- Translating every cell of a configuration translates its closed boundary. -/
theorem _root_.Set.tessellationBoundary_image_shift
    [ContinuousAdd E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    (T : Set (NonemptyCompacts E)) (x : E) :
    ((fun K ↦ NonemptyCompacts.shift (x, K)) '' T).tessellationBoundary =
      T.tessellationBoundary.preimage (Homeomorph.addRight x).symm.continuous := by
  rw [Set.tessellationBoundary_def, faceMeasure_image_shift,
    Measure.cellMeasureBoundary_map_shift, T.tessellationBoundary_def]

variable {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}

/-- The boundary of a random tessellation is a random closed set. -/
theorem IsRandomTessellation.measurable_tessellationBoundary
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    (hX : IsRandomTessellation P X) : Measurable fun ω ↦ (X ω).tessellationBoundary :=
  measurable_cellMeasureBoundary.comp (hX.measurable_faceMeasure _)

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- The closed boundary of a tessellation is the union of the frontiers of its cells. -/
@[simp]
theorem IsTessellation.coe_tessellationBoundary {T : Set (NonemptyCompacts E)}
    (hT : IsTessellation T) :
    (T.tessellationBoundary : Set E) = ⋃ K ∈ T, frontier (K : Set E) := by
  have := hT.locallyCompactSpace
  have : SecondCountableTopology E := .of_locallyCompact_module ℝ E
  rw [T.tessellationBoundary_def, hT.faceMeasure_finrank,
    hT.locallyFinite.coe_cellMeasureBoundary_count_restrict]

/-- A point lies on the boundary of a tessellation exactly when it lies on a cell frontier. -/
@[simp]
theorem IsTessellation.mem_tessellationBoundary_iff {T : Set (NonemptyCompacts E)}
    (hT : IsTessellation T) {x : E} :
    x ∈ T.tessellationBoundary ↔ ∃ K ∈ T, x ∈ frontier (K : Set E) := by
  simp only [← SetLike.mem_coe, hT.coe_tessellationBoundary, mem_iUnion, exists_prop]

/-- A point off the boundary of a tessellation lies in the interior of exactly one cell. -/
theorem IsTessellation.existsUnique_mem_interior {T : Set (NonemptyCompacts E)}
    (hT : IsTessellation T) {x : E} (hx : x ∉ T.tessellationBoundary) :
    ∃! K, K ∈ T ∧ x ∈ interior (K : Set E) := by
  obtain ⟨K, hK, hxK⟩ := hT.exists_mem x
  have hxint : x ∈ interior (K : Set E) := by
    rw [← self_sdiff_frontier]
    exact ⟨hxK, fun h ↦ hx (hT.mem_tessellationBoundary_iff.2 ⟨K, hK, h⟩)⟩
  refine ⟨K, ⟨hK, hxint⟩, fun L ⟨hL, hxL⟩ ↦ ?_⟩
  by_contra hLK
  exact disjoint_left.1 (hT.disjoint_interior_of_ne hL hK hLK) hxL (interior_subset hxint)

/-- The random closed boundary is almost surely the union of the cell frontiers. -/
theorem IsRandomTessellation.ae_coe_tessellationBoundary (hX : IsRandomTessellation P X) :
    ∀ᵐ ω ∂P, ((X ω).tessellationBoundary : Set E) = ⋃ K ∈ X ω, frontier (K : Set E) :=
  hX.ae_isTessellation.mono fun _ hT ↦ hT.coe_tessellationBoundary

/-- The law of the boundary of a stationary random tessellation is invariant under translation. -/
theorem IsStationaryTessellation.map_shift_tessellationBoundary_eq
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (x : E) :
    (P.map fun ω ↦ (X ω).tessellationBoundary).map
        (fun F ↦ F.preimage (Homeomorph.addRight x).symm.continuous) =
      P.map fun ω ↦ (X ω).tessellationBoundary := by
  by_cases hP : P = 0
  · simp [hP]
  have : NeZero P := ⟨hP⟩
  obtain ⟨ω, hT⟩ := hX.ae_isTessellation.exists
  have := hT.locallyCompactSpace
  have : SecondCountableTopology E := .of_locallyCompact_module ℝ E
  have h := congrArg (Measure.map (Measure.cellMeasureBoundary (E := E)))
    (hs.map_shift_faceMeasure_eq hX (finrank ℝ E) x)
  have hmeas : Measurable fun ω ↦ (faceMeasure (finrank ℝ E) (X ω)).map
      fun K ↦ NonemptyCompacts.shift (x, K) := by
    simpa only [faceMeasure_image_shift] using
      (hX.image_shift x).measurable_faceMeasure (finrank ℝ E)
  rw [Measure.map_map measurable_cellMeasureBoundary hmeas,
    Measure.map_map measurable_cellMeasureBoundary (hX.measurable_faceMeasure _)] at h
  rw [Measure.map_map (measurable_fell_preimage (Homeomorph.addRight x).symm.continuous)
      hX.measurable_tessellationBoundary]
  simpa only [Function.comp_def, Measure.cellMeasureBoundary_map_shift,
    Set.tessellationBoundary_def] using h

end Random

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The union of the cell frontiers is Haar-null. -/
theorem IsTessellation.addHaar_tessellationBoundary [MeasurableSpace E] [BorelSpace E]
    {T : Set (NonemptyCompacts E)} (hT : IsTessellation T) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (T.tessellationBoundary : Set E) = 0 := by
  have := hT.finiteDimensional
  rw [hT.coe_tessellationBoundary, measure_biUnion_null_iff hT.countable]
  exact fun K hK ↦ (hT.convex K hK).addHaar_frontier μ

end Haar

section Stationary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}

/-- The boundary of a stationary random tessellation is a stationary random closed set. -/
theorem IsStationaryTessellation.isStationary_tessellationBoundary
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) :
    RandomClosedSet.IsStationary P fun ω ↦ (X ω).tessellationBoundary := by
  refine RandomClosedSet.isStationary_iff.2 fun x ↦ ?_
  by_cases hP : P = 0
  · simp [hP]
  have : NeZero P := ⟨hP⟩
  obtain ⟨ω, hT⟩ := hX.ae_isTessellation.exists
  have := hT.locallyCompactSpace
  have : SecondCountableTopology E := .of_locallyCompact_module ℝ E
  have hx : (fun F : Closeds E ↦ F.preimage (continuous_sub_right x)) =
      fun F ↦ F.preimage (Homeomorph.addRight x).symm.continuous := by
    ext F y
    simp [sub_eq_add_neg, Homeomorph.addRight_symm]
  rw [← hs.map_shift_tessellationBoundary_eq hX x, ← hx,
    Measure.map_map (measurable_fell_preimage _) hX.measurable_tessellationBoundary]
  rfl

/-- **The boundary of a stationary random tessellation misses every fixed point almost surely**,
under an s-finite base measure. The boundary is a stationary random closed set
(`TauCeti.IsStationaryTessellation.isStationary_tessellationBoundary`) whose Haar measure is
almost surely zero, so this is `TauCeti.RandomClosedSet.IsStationary.ae_notMem`. -/
theorem IsStationaryTessellation.ae_notMem_tessellationBoundary [SFinite P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (x : E) :
    ∀ᵐ ω ∂P, x ∉ (X ω).tessellationBoundary := by
  by_cases hP : P = 0
  · simp [hP]
  have : NeZero P := ⟨hP⟩
  obtain ⟨ω₀, hT₀⟩ := hX.ae_isTessellation.exists
  have := hT₀.finiteDimensional
  borelize E
  exact (hs.isStationary_tessellationBoundary hX).ae_notMem hX.measurable_tessellationBoundary
    Measure.addHaar (hX.ae_isTessellation.mono fun _ hT ↦ hT.addHaar_tessellationBoundary _) x

/-- **The zero cell is almost surely unique.** Under an s-finite base measure, a fixed point lies
almost surely in the interior of exactly one cell of a stationary random tessellation. -/
theorem IsStationaryTessellation.ae_existsUnique_mem_interior [SFinite P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (x : E) :
    ∀ᵐ ω ∂P, ∃! K, K ∈ X ω ∧ x ∈ interior (K : Set E) := by
  filter_upwards [hX.ae_isTessellation, hs.ae_notMem_tessellationBoundary hX x] with ω hT hx
  exact hT.existsUnique_mem_interior hx

end Stationary

end TauCeti
