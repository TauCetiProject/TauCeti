/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Order.Disjointed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Disjoint measurable covers subordinate to neighbourhoods

If every point `x` of a nonempty Lindelöf set `S` (for instance any set in a hereditarily
Lindelöf space) has a measurable neighbourhood `N x`, then countably many of the `N x` already
cover `S`, and making them disjoint gives a countable cover of `S` by pairwise disjoint
measurable sets, each contained in one of the chosen neighbourhoods
(`TauCeti.exists_disjoint_measurableSet_cover_of_mem_nhds`). This is the usual way to pass from
a statement proved near every point of a set to the whole set, when the statement is additive
over disjoint measurable pieces.

`MeasureTheory.Measure.le_smul_of_open_cover` applies this argument to a local comparison
between two measures on a Lindelöf space.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

/-- If every point of a nonempty Lindelöf set `S` has a measurable neighbourhood `N x`, then `S`
is covered by countably many pairwise disjoint measurable sets, each contained in one of these
neighbourhoods. In a hereditarily Lindelöf space every set is Lindelöf
(`HereditarilyLindelofSpace.isLindelof`). -/
theorem exists_disjoint_measurableSet_cover_of_mem_nhds {S : Set α} (hS : S.Nonempty)
    (hSL : IsLindelof S) (N : α → Set α) (hN : ∀ x ∈ S, N x ∈ 𝓝 x)
    (hNm : ∀ x ∈ S, MeasurableSet (N x)) :
    ∃ D : ℕ → Set α, (∀ n, MeasurableSet (D n)) ∧ Pairwise (Disjoint on D) ∧
      S ⊆ ⋃ n, D n ∧ ∀ n, ∃ x ∈ S, D n ⊆ N x := by
  have : Nonempty S := hS.to_subtype
  obtain ⟨f, hf⟩ := hSL.indexed_countable_subcover
    (fun x : S ↦ interior (N x)) (fun _ ↦ isOpen_interior)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hN x hx)⟩
  refine ⟨disjointed fun n ↦ N (f n), MeasurableSet.disjointed fun n ↦ hNm _ (f n).property,
    disjoint_disjointed _, ?_, fun n ↦ ⟨f n, (f n).property, disjointed_subset _ n⟩⟩
  rw [iUnion_disjointed]
  exact hf.trans (iUnion_mono fun n ↦ interior_subset)

/-- A comparison between two measures that holds on measurable subsets of a neighbourhood
of each point holds on the entire Lindelöf space. -/
theorem _root_.MeasureTheory.Measure.le_smul_of_open_cover [OpensMeasurableSpace α]
    [LindelofSpace α] {μ ν : Measure α} {a : ℝ≥0∞}
    (h : ∀ p : α, ∃ U : Set α, IsOpen U ∧ p ∈ U ∧
      ∀ s : Set α, MeasurableSet s → s ⊆ U → μ s ≤ a * ν s) :
    μ ≤ a • ν := by
  classical
  apply Measure.le_intro
  intro s hs hnonempty
  have hα : (univ : Set α).Nonempty := hnonempty.mono (subset_univ s)
  choose U hopen hmem hbound using h
  obtain ⟨D, hD, hdisj, hcover, hlocal⟩ :=
    exists_disjoint_measurableSet_cover_of_mem_nhds hα isLindelof_univ U
      (fun p _ ↦ (hopen p).mem_nhds (hmem p)) (fun p _ ↦ (hopen p).measurableSet)
  have hU : ⋃ i, s ∩ D i = s := by
    rw [← inter_iUnion, eq_univ_of_univ_subset hcover, inter_univ]
  have hpair : Pairwise (Disjoint on fun i ↦ s ∩ D i) :=
    fun i j hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right
  rw [smul_apply, smul_eq_mul, ← hU, measure_iUnion hpair (fun i ↦ hs.inter (hD i)),
    measure_iUnion hpair (fun i ↦ hs.inter (hD i)), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ ?_
  obtain ⟨p, _, hp⟩ := hlocal i
  exact hbound p _ (hs.inter (hD i)) (inter_subset_right.trans hp)

end TauCeti
