/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Density.ApproximateContinuity

/-!
# The density topology

Let `μ` be a measure on a pseudometric space. A set `s` is **density-open** when each of its points
is a density point of it, that is, when the complement of `s` has density zero there. The
density-open sets are the open sets of a topology, the **density topology** of `μ`. It is finer
than the topology of the metric, and every null set is closed in it.

For a locally finite measure on a second-countable metric space with the Besicovitch covering
property, such as Lebesgue measure on `ℝ`, a set `s` is a neighbourhood of `x` in the density
topology exactly when `x` belongs to `s` and is a density point of `s`. Hence the functions
continuous at `x` for the density topology on the source, and the usual topology on the target, are
those approximately continuous at `x`.

Densities are taken for outer measure and centred closed balls, so no measurability is assumed of
density-open sets; it is a consequence of Lebesgue's density theorem that they are null-measurable.
All notions default to the volume when the measure is omitted. The density topology is a plain
definition rather than an instance, since it competes with the topology of the metric.

## Main definitions

* `TauCeti.IsDensityOpen`: density-open sets.
* `TauCeti.densityTopology`: the topology whose open sets are the density-open sets.

## Main results

* `TauCeti.IsDensityOpen.nullMeasurableSet`: density-open sets are null-measurable.
* `TauCeti.isOpen_densityTopology_iff`, `TauCeti.isClosed_densityTopology_iff`: open and closed
  sets of the density topology.
* `TauCeti.isClosed_densityTopology_of_measure_eq_zero`: null sets are closed.
* `TauCeti.densityTopology_le`, `TauCeti.densityTopology_lt`: the density topology is finer than
  the topology of the metric, strictly so for a nonzero measure without point masses on a separable
  space.
* `TauCeti.not_separableSpace_densityTopology`: it is not separable.
* `TauCeti.mem_nhds_densityTopology_iff`: its neighbourhoods.
* `TauCeti.continuousAt_densityTopology_iff`: continuity for the density topology is approximate
  continuity.

## Proof

The one step that needs an idea is that a set `s` containing one of its density points `x` is a
neighbourhood of `x`. Let `T ⊆ s` be the complement of a measurable hull of `sᶜ`. As densities are
taken for outer measure, `x` is a density point of `T`. Let `U` be the set of density points of
`T` lying in `T ∪ {x}`. By Lebesgue's density theorem `U` contains almost all of `T`, so each point
of `U` is a density point of `U` as well. Thus `U` is density-open, and `x ∈ U ⊆ s`.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, Lecture Notes in Mathematics 659,
  Springer, 1978, Chapter II, §5, p. 20.
* A. B. Kharazishvili, *Topics in Measure Theory and Real Analysis*, Atlantis Studies in
  Mathematics 2, Atlantis Press / World Scientific, 2009, Exercises 9 and 10, p. 408.
-/

public section

open Filter Metric MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

namespace TauCeti

section PseudoMetricSpace

variable {α β : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [PseudoMetricSpace β]
  {μ : Measure α} {s t : Set α} {x : α}

/-! ### Density-open sets -/

/-- A `μ`-null set has density zero at every point. -/
theorem hasDensityZeroAt_of_measure_eq_zero (hs : μ s = 0) (x : α) : HasDensityZeroAt s x μ :=
  mem_essentialExterior.1 (subset_essentialExterior_of_measure_inter_eq_zero isOpen_univ
    (by rwa [inter_univ]) (mem_univ x))

/-- A point is a density point of an intersection iff it is a density point of both sets. -/
@[simp]
theorem isDensityPoint_inter_iff :
    IsDensityPoint (s ∩ t) x μ ↔ IsDensityPoint s x μ ∧ IsDensityPoint t x μ := by
  simp only [isDensityPoint_iff_mem_essentialExterior, compl_inter, essentialExterior_union,
    mem_inter_iff]

/-- A set is **density-open** with respect to `μ` (by default the volume) if each of its points is
a density point of it. The set is not assumed to be measurable. -/
def IsDensityOpen (s : Set α) (μ : Measure α := by volume_tac) : Prop :=
  ∀ x ∈ s, IsDensityPoint s x μ

theorem isDensityOpen_iff : IsDensityOpen s μ ↔ ∀ x ∈ s, IsDensityPoint s x μ :=
  Iff.rfl

/-- Each point of a density-open set is a density point of it. -/
theorem IsDensityOpen.isDensityPoint (hs : IsDensityOpen s μ) (hx : x ∈ s) :
    IsDensityPoint s x μ :=
  hs x hx

/-- A set is density-open iff it lies in the essential exterior of its complement. -/
theorem isDensityOpen_iff_subset_essentialExterior :
    IsDensityOpen s μ ↔ s ⊆ essentialExterior μ sᶜ :=
  forall₂_congr fun _ _ => isDensityPoint_iff_mem_essentialExterior

/-- An open set is density-open, for every measure. -/
theorem _root_.IsOpen.isDensityOpen (hs : IsOpen s) : IsDensityOpen s μ := by
  rw [isDensityOpen_iff_subset_essentialExterior]
  simpa only [hs.isClosed_compl.closure_eq, compl_compl] using
    compl_closure_subset_essentialExterior (μ := μ) (s := sᶜ)

/-- A set with null complement is density-open. -/
theorem isDensityOpen_of_measure_compl_eq_zero (hs : μ sᶜ = 0) : IsDensityOpen s μ := fun x _ =>
  isDensityPoint_iff.2 (hasDensityZeroAt_of_measure_eq_zero hs x)

/-- The intersection of two density-open sets is density-open. -/
theorem IsDensityOpen.inter (hs : IsDensityOpen s μ) (ht : IsDensityOpen t μ) :
    IsDensityOpen (s ∩ t) μ := fun x hx =>
  isDensityPoint_inter_iff.2 ⟨hs x hx.1, ht x hx.2⟩

/-- An arbitrary union of density-open sets is density-open. -/
theorem IsDensityOpen.sUnion {S : Set (Set α)} (hS : ∀ s ∈ S, IsDensityOpen s μ) :
    IsDensityOpen (⋃₀ S) μ := by
  rintro x ⟨s, hs, hx⟩
  exact (hS s hs x hx).mono (subset_sUnion_of_mem hs).eventuallySubset

/-! ### The density topology -/

/-- The **density topology** of a measure `μ` (by default the volume) on a pseudometric space: its
open sets are the density-open sets. It is not an instance, since it competes with the topology of
the pseudometric. -/
@[instance_reducible]
def densityTopology (μ : Measure α := by volume_tac) : TopologicalSpace α where
  IsOpen s := IsDensityOpen s μ
  isOpen_univ := isOpen_univ.isDensityOpen
  isOpen_inter _ _ := IsDensityOpen.inter
  isOpen_sUnion _ := IsDensityOpen.sUnion

/-- The open sets of the density topology are exactly the density-open sets. -/
theorem isOpen_densityTopology_iff : IsOpen[densityTopology μ] s ↔ IsDensityOpen s μ :=
  Iff.rfl

/-- The density topology is the topology generated by the density-open sets. -/
theorem densityTopology_eq_generateFrom :
    densityTopology μ = generateFrom {s | IsDensityOpen s μ} :=
  (@generateFrom_setOfPred_isOpen α (densityTopology μ)).symm

/-- A set is closed in the density topology iff it has density zero at every point outside it. -/
theorem isClosed_densityTopology_iff :
    IsClosed[densityTopology μ] s ↔ ∀ x ∉ s, HasDensityZeroAt s x μ := by
  rw [← @isOpen_compl_iff _ _ (densityTopology μ), isOpen_densityTopology_iff, isDensityOpen_iff]
  simp only [mem_compl_iff, isDensityPoint_iff, compl_compl]

/-- Every null set is closed in the density topology. -/
theorem isClosed_densityTopology_of_measure_eq_zero (hs : μ s = 0) :
    IsClosed[densityTopology μ] s :=
  isClosed_densityTopology_iff.2 fun x _ => hasDensityZeroAt_of_measure_eq_zero hs x

/-- The density topology is finer than the topology of the pseudometric. -/
theorem densityTopology_le : densityTopology μ ≤ (inferInstance : TopologicalSpace α) :=
  fun _ hs => IsOpen.isDensityOpen hs

/-- The density topology of a nonzero measure without point masses on a separable space is strictly
finer than the topology of the metric: a countable dense set is null, hence closed in the density
topology, but it is not closed in the topology of the metric. -/
theorem densityTopology_lt [SeparableSpace α] [NullSingletonClass μ] [NeZero μ] :
    densityTopology μ < (inferInstance : TopologicalSpace α) := by
  refine densityTopology_le.lt_of_ne fun h => ?_
  obtain ⟨Q, hQc, hQd⟩ := exists_countable_dense α
  have hQ : IsClosed[densityTopology μ] Q :=
    isClosed_densityTopology_of_measure_eq_zero (hQc.measure_zero μ)
  rw [h] at hQ
  have huniv : Q = univ := (IsClosed.closure_eq hQ).symm.trans hQd.closure_eq
  exact NeZero.ne (μ univ) (huniv ▸ hQc.measure_zero μ)

/-- The density topology of a nonzero measure without point masses is not separable: its countable
sets are closed, and none of them is the whole space. -/
theorem not_separableSpace_densityTopology [NullSingletonClass μ] [NeZero μ] :
    ¬ @SeparableSpace α (densityTopology μ) := by
  intro h
  obtain ⟨Q, hQc, hQd⟩ := @exists_countable_dense α (densityTopology μ) h
  have hQ : IsClosed[densityTopology μ] Q :=
    isClosed_densityTopology_of_measure_eq_zero (hQc.measure_zero μ)
  have huniv : Q = univ :=
    (@IsClosed.closure_eq α (densityTopology μ) Q hQ).symm.trans
      (@Dense.closure_eq α (densityTopology μ) Q hQd)
  exact NeZero.ne (μ univ) (huniv ▸ hQc.measure_zero μ)

/-- A nonempty density-open set has positive measure, for a locally finite measure that charges
every open set. -/
theorem IsDensityOpen.measure_pos [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hs : IsDensityOpen s μ) (hne : s.Nonempty) : 0 < μ s := by
  refine pos_iff_ne_zero.2 fun h => ?_
  obtain ⟨x, hx⟩ := hne
  have h1 : HasDensityAt μ sᶜ x 1 := hasDensityAt_one_of_measure_compl_eq_zero
    (eventually_measure_closedBall_ne_zero_ne_top μ x) (by rwa [compl_compl])
  exact zero_ne_one ((isDensityPoint_iff.1 (hs x hx)).unique h1)

/-- A locally finite measure that charges every open set also charges every nonempty open set of
its density topology. -/
theorem isOpenPosMeasure_densityTopology [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    @Measure.IsOpenPosMeasure α (densityTopology μ) _ μ :=
  @Measure.IsOpenPosMeasure.mk α (densityTopology μ) _ μ fun _ hU hne =>
    ((isOpen_densityTopology_iff.1 hU).measure_pos hne).ne'

end PseudoMetricSpace

/-- The density topology of a metric space is Hausdorff. -/
theorem t2Space_densityTopology {α : Type*} [MetricSpace α] [MeasurableSpace α] {μ : Measure α} :
    @T2Space α (densityTopology μ) :=
  t2Space_antitone densityTopology_le inferInstance

section Lebesgue

variable {α β : Type*} [MetricSpace α] [MeasurableSpace α] [SecondCountableTopology α]
  [BorelSpace α] [HasBesicovitchCovering α] [PseudoMetricSpace β] {μ : Measure α}
  [IsLocallyFiniteMeasure μ] {s : Set α} {x : α} {f : α → β}

/-- A density-open set, not assumed measurable, is null-measurable. -/
theorem IsDensityOpen.nullMeasurableSet (hs : IsDensityOpen s μ) : NullMeasurableSet s μ :=
  nullMeasurableSet_iff_ae_le_essentialExterior_compl.2
    (isDensityOpen_iff_subset_essentialExterior.1 hs).eventuallySubset

/-- Every closed set of the density topology is null-measurable. -/
theorem nullMeasurableSet_of_isClosed_densityTopology (hs : IsClosed[densityTopology μ] s) :
    NullMeasurableSet s μ :=
  .of_compl (isOpen_densityTopology_iff.1
    ((@isOpen_compl_iff _ _ (densityTopology μ)).2 hs)).nullMeasurableSet

/-- **Neighbourhoods in the density topology**: `s` is a neighbourhood of `x` iff `x` belongs to
`s` and is a density point of `s`. The set `s` is not assumed measurable. -/
theorem mem_nhds_densityTopology_iff :
    s ∈ @nhds α (densityTopology μ) x ↔ x ∈ s ∧ IsDensityPoint s x μ := by
  rw [@_root_.mem_nhds_iff _ (densityTopology μ)]
  constructor
  · rintro ⟨t, hts, ht, hxt⟩
    exact ⟨hts hxt, (isOpen_densityTopology_iff.1 ht x hxt).mono hts.eventuallySubset⟩
  rintro ⟨hxs, hx⟩
  -- Let `T ⊆ s` be the complement of a measurable hull of `sᶜ`. The density points of `T` lying
  -- in `T ∪ {x}` form a set `U` containing almost all of `T`, so they are density points of `U`.
  set T := (toMeasurable μ sᶜ)ᶜ with hT
  have hTs : T ⊆ s := compl_subset_comm.1 (subset_toMeasurable μ sᶜ)
  have hTm : NullMeasurableSet T μ := (measurableSet_toMeasurable μ sᶜ).compl.nullMeasurableSet
  have hxT : IsDensityPoint T x μ := by
    rw [isDensityPoint_iff, hT, compl_compl]
    exact hasDensityAt_toMeasurable.2 (isDensityPoint_iff.1 hx)
  have hTU : T ≤ᵐ[μ] insert x T ∩ {y | IsDensityPoint T y μ} := by
    filter_upwards [nullMeasurableSet_iff_ae_le_essentialExterior_compl.1 hTm] with y hy hyT
    exact ⟨mem_insert_of_mem x hyT, isDensityPoint_iff_mem_essentialExterior.2 (hy hyT)⟩
  exact ⟨insert x T ∩ {y | IsDensityPoint T y μ},
    inter_subset_left.trans (insert_subset hxs hTs),
    isOpen_densityTopology_iff.2 fun y hy => hy.2.mono hTU, mem_insert x T, hxT⟩

/-- The interior of `s` in the density topology consists of the density points of `s` that belong
to `s`. -/
theorem interior_densityTopology :
    @interior α (densityTopology μ) s = {x ∈ s | IsDensityPoint s x μ} := by
  ext x
  rw [@mem_interior_iff_mem_nhds _ (densityTopology μ), mem_nhds_densityTopology_iff]
  rfl

/-- The closure of `s` in the density topology adds to `s` the points at which `s` does not have
density zero. -/
theorem closure_densityTopology :
    @closure α (densityTopology μ) s = s ∪ {x | ¬ HasDensityZeroAt s x μ} := by
  ext x
  rw [@closure_eq_compl_interior_compl _ (densityTopology μ), interior_densityTopology]
  simp only [mem_compl_iff, mem_ofPred, isDensityPoint_iff, compl_compl, mem_union, not_and_or,
    not_not]

/-- **Continuity for the density topology is approximate continuity**: a function to a
pseudometric space is continuous at `x`, for the density topology on the source, iff it is
approximately continuous at `x`. -/
theorem continuousAt_densityTopology_iff :
    @ContinuousAt α β (densityTopology μ) _ f x ↔ ApproximatelyContinuousAt μ f x := by
  rw [@ContinuousAt.eq_def _ _ (densityTopology μ), nhds_basis_ball.tendsto_right_iff,
    approximatelyContinuousAt_iff]
  refine forall₂_congr fun ε hε => ?_
  have hcompl : {y | f y ∈ ball (f x) ε}ᶜ = {y | ε ≤ dist (f y) (f x)} := by
    ext y
    simp
  rw [Filter.Eventually, mem_nhds_densityTopology_iff, isDensityPoint_iff, hcompl]
  exact and_iff_right (mem_ball_self hε)

/-- A function to a pseudometric space is continuous for the density topology on the source iff it
is approximately continuous at every point. -/
theorem continuous_densityTopology_iff :
    @Continuous α β (densityTopology μ) _ f ↔ ∀ x, ApproximatelyContinuousAt μ f x := by
  rw [@continuous_iff_continuousAt _ _ (densityTopology μ)]
  exact forall_congr' fun _ => continuousAt_densityTopology_iff

end Lebesgue

end TauCeti
