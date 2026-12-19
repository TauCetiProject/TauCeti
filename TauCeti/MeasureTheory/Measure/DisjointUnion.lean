/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.ENNReal.Weights

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Partial sums of the measures of a disjoint family

For a family `f` of null-measurable sets that are pairwise almost everywhere disjoint, the mass
of any finite subfamily is bounded by the mass of the union. When the union has finite mass, the
mass of the union not yet covered by the first `n` sets tends to zero.

## Main results

* `MeasureTheory.sum_measure_le_measure_iUnion`: `∑ i ∈ s, μ (f i) ≤ μ (⋃ i, f i)`.
* `MeasureTheory.tendsto_measure_iUnion_sub_sum_range`:
  `μ (⋃ k, f k) - ∑ k ∈ range n, μ (f k) → 0` as `n → ∞`, if `μ (⋃ k, f k) ≠ ∞`.
* `MeasureTheory.measure_le_mul_measure_biUnion`: if almost all of `A` is covered by a countable
  a.e. disjoint family of sets, each meeting `A` in at most a `δ` fraction of its measure, then
  `μ A ≤ δ μ (⋃ i ∈ s, f i)`.
-/

public section

open Filter Function Set
open scoped Topology ENNReal

namespace MeasureTheory

/-- In a finite disjoint level whose prescribed masses sum to one, lower bounds on all cells
are necessarily equalities for a probability measure. -/
theorem measure_eq_of_le_of_sum_eq_one {E ι : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {I : Finset ι} {A : ι → Set E} {w : ι → ℝ≥0∞}
    (hm : ∀ i ∈ I, MeasurableSet (A i)) (hd : (I : Set ι).PairwiseDisjoint A)
    (hw : ∑ i ∈ I, w i = 1) (hl : ∀ i ∈ I, w i ≤ μ (A i)) :
    μ (⋃ i ∈ I, A i) = 1 ∧ ∀ i ∈ I, μ (A i) = w i := by
  have he := measure_biUnion_finset (μ := μ) hd hm
  have hub : ∑ i ∈ I, μ (A i) ≤ 1 := he ▸ prob_le_one
  have hs : ∑ i ∈ I, μ (A i) = 1 := le_antisymm hub (hw ▸ Finset.sum_le_sum hl)
  refine ⟨he.trans hs, fun i hi ↦ le_antisymm ?_ (hl i hi)⟩
  exact TauCeti.le_of_sum_eq_of_forall_ne_le hi (hs.trans hw.symm)
    (fun _ _ _ ↦ measure_ne_top μ _) (fun j hj _ ↦ hl j hj)

variable {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : ι → Set α}

/-- The measures of the sets in a finite subfamily of a pairwise a.e. disjoint family of
null-measurable sets add up to at most the measure of the union of the whole family. -/
theorem sum_measure_le_measure_iUnion (hf : ∀ i, NullMeasurableSet (f i) μ)
    (hdisj : Pairwise (AEDisjoint μ on f)) (s : Finset ι) :
    ∑ i ∈ s, μ (f i) ≤ μ (⋃ i, f i) :=
  (_root_.sum_le_tsum s).trans
    (tsum_meas_le_meas_iUnion_of_disjoint₀ μ hf hdisj)

/-- For a pairwise a.e. disjoint sequence of null-measurable sets whose union has finite measure,
the part of the union's measure not covered by the first `n` sets tends to zero. -/
theorem tendsto_measure_iUnion_sub_sum_range {f : ℕ → Set α}
    (hf : ∀ k, NullMeasurableSet (f k) μ)
    (hdisj : Pairwise (AEDisjoint μ on f))
    (hfin : μ (⋃ k, f k) ≠ ∞) :
    Tendsto (fun n : ℕ => μ (⋃ k, f k) - ∑ k ∈ Finset.range n, μ (f k)) atTop (𝓝 0) := by
  rw [measure_iUnion₀ hdisj hf] at hfin ⊢
  simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := ∑' k, μ (f k)))
    (ENNReal.tendsto_nat_tsum fun k => μ (f k)) (Or.inl hfin)

/-- If almost all of `A` is covered by a countable pairwise a.e. disjoint family of null-measurable
sets `f i`, `i ∈ s`, each meeting `A` in at most a `δ` fraction of its measure, then the measure of
`A` is at most `δ` times the measure of their union. -/
theorem measure_le_mul_measure_biUnion {s : Set ι} {A : Set α} {δ : ℝ≥0∞} (hs : s.Countable)
    (hf : ∀ i ∈ s, NullMeasurableSet (f i) μ) (hdisj : s.Pairwise (AEDisjoint μ on f))
    (hA : μ (A \ ⋃ i ∈ s, f i) = 0) (hδ : ∀ i ∈ s, μ (A ∩ f i) ≤ δ * μ (f i)) :
    μ A ≤ δ * μ (⋃ i ∈ s, f i) :=
  calc μ A ≤ μ (A ∩ ⋃ i ∈ s, f i) + 0 := hA ▸ measure_le_inter_add_sdiff _ _ _
    _ = μ (⋃ i ∈ s, A ∩ f i) := by rw [add_zero, inter_iUnion₂]
    _ ≤ ∑' i : s, μ (A ∩ f i) := measure_biUnion_le _ hs _
    _ ≤ ∑' i : s, δ * μ (f i) := tsum_le_tsum fun i => hδ i i.property
    _ = δ * μ (⋃ i ∈ s, f i) := by rw [ENNReal.tsum_mul_left, measure_biUnion₀ hs hdisj hf]

end MeasureTheory
