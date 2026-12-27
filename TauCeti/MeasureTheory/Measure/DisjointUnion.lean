/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Partial sums of the measures of a disjoint family

For a family `f` of null-measurable sets that are pairwise almost everywhere disjoint, the mass
of any finite subfamily is bounded by the mass of the union. When the union has finite mass, the
mass of the union not yet covered by the first `n` sets tends to zero.

## Main results

* `MeasureTheory.sum_measure_le_measure_iUnion`: `∑ i ∈ s, μ (f i) ≤ μ (⋃ i, f i)`.
* `MeasureTheory.sum_measure_le_measure_biUnion_of_subset`: if the measures of finitely many sets
  add up to at most the measure of their union, the same holds for every subfamily whose
  complementary sets have finite measure. No measurability is assumed.
* `MeasureTheory.tendsto_measure_iUnion_sub_sum_range`:
  `μ (⋃ k, f k) - ∑ k ∈ range n, μ (f k) → 0` as `n → ∞`, if `μ (⋃ k, f k) ≠ ∞`.
* `MeasureTheory.measure_le_mul_measure_biUnion`: if almost all of `A` is covered by a countable
  a.e. disjoint family of sets, each meeting `A` in at most a `δ` fraction of its measure, then
  `μ A ≤ δ μ (⋃ i ∈ s, f i)`.
* `MeasureTheory.exists_finset_measure_sdiff_biUnion_lt`: if countably many null-measurable sets
  cover a set of finite measure up to measure less than `ε`, then so do finitely many of them.
* `MeasureTheory.measure_biUnion_range_le_of_disjointed`: if each first-passage piece
  `disjointed A k`, `k < n`, of a sequence of measurable sets has at most `c` times the measure of
  its intersection with `C`, then `μ (⋃ k < n, A k) ≤ c μ C`.
-/

public section

open Filter Function Set
open scoped Topology ENNReal

namespace MeasureTheory

variable {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : ι → Set α}

/-- The measures of the sets in a finite subfamily of a pairwise a.e. disjoint family of
null-measurable sets add up to at most the measure of the union of the whole family. -/
theorem sum_measure_le_measure_iUnion (hf : ∀ i, NullMeasurableSet (f i) μ)
    (hdisj : Pairwise (AEDisjoint μ on f)) (s : Finset ι) :
    ∑ i ∈ s, μ (f i) ≤ μ (⋃ i, f i) :=
  (_root_.sum_le_tsum s).trans
    (tsum_meas_le_meas_iUnion_of_disjoint₀ μ hf hdisj)

/-- If the measures of the sets `f i`, `i ∈ t`, add up to at most the measure of their union, then
so do those of the sets `f i`, `i ∈ s`, for every `s ⊆ t` such that the remaining sets have finite
measure. -/
theorem sum_measure_le_measure_biUnion_of_subset {s t : Finset ι} (hst : s ⊆ t)
    (hfin : ∀ i ∈ t, i ∉ s → μ (f i) ≠ ∞) (h : ∑ i ∈ t, μ (f i) ≤ μ (⋃ i ∈ t, f i)) :
    ∑ i ∈ s, μ (f i) ≤ μ (⋃ i ∈ s, f i) := by
  classical
  refine (ENNReal.add_le_add_iff_left (a := ∑ i ∈ t \ s, μ (f i)) (ENNReal.sum_ne_top.2 fun i hi ↦
    hfin i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2)).1 ?_
  calc ∑ i ∈ t \ s, μ (f i) + ∑ i ∈ s, μ (f i) = ∑ i ∈ t, μ (f i) := Finset.sum_sdiff hst
    _ ≤ μ ((⋃ i ∈ t \ s, f i) ∪ ⋃ i ∈ s, f i) := by
      rwa [← Finset.set_biUnion_union, Finset.sdiff_union_of_subset hst]
    _ ≤ ∑ i ∈ t \ s, μ (f i) + μ (⋃ i ∈ s, f i) :=
      (measure_union_le _ _).trans (by gcongr; exact measure_biUnion_finset_le _ _)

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

/-- If countably many null-measurable sets `f i`, `i ∈ s`, cover a set `A` of finite measure up to
a set of measure less than `ε`, then so do finitely many of them. Neither disjointness of the
family nor measurability of `A` is needed. -/
theorem exists_finset_measure_sdiff_biUnion_lt {s : Set ι} {A : Set α} {ε : ℝ≥0∞}
    (hs : s.Countable) (hf : ∀ i ∈ s, NullMeasurableSet (f i) μ) (hA : μ A ≠ ∞)
    (h : μ (A \ ⋃ i ∈ s, f i) < ε) :
    ∃ F : Finset ι, ↑F ⊆ s ∧ μ (A \ ⋃ i ∈ F, f i) < ε := by
  have := hs.to_subtype
  have hrestrict {B : Set α} (hB : NullMeasurableSet B μ) : μ.restrict A Bᶜ = μ (A \ B) := by
    rw [Measure.restrict_apply₀ (hB.compl.mono_ac Measure.restrict_le_self.absolutelyContinuous),
      inter_comm, Set.sdiff_eq]
  have hmeas (F : Finset s) : NullMeasurableSet (⋃ i ∈ F, f i) μ :=
    F.nullMeasurableSet_biUnion fun i _ ↦ hf i i.property
  have hunion : ⋃ F : Finset s, ⋃ i ∈ F, f i = ⋃ i ∈ s, f i := by
    rw [← iUnion_eq_iUnion_finset, biUnion_eq_iUnion]
  -- Continuity from above of `μ.restrict A` along the complements of the finite unions.
  have hlim := tendsto_measure_iInter_atTop (μ := μ.restrict A)
    (s := fun F : Finset s ↦ (⋃ i ∈ F, f i)ᶜ)
    (fun F ↦ (hmeas F).compl.mono_ac Measure.restrict_le_self.absolutelyContinuous)
    (fun F G hFG ↦ compl_subset_compl.2 (biUnion_subset_biUnion_left hFG))
    ⟨∅, by rw [hrestrict (hmeas ∅)]; exact measure_ne_top_of_subset sdiff_subset hA⟩
  rw [← compl_iUnion, hunion, hrestrict (B := ⋃ i ∈ s, f i) (.biUnion hs hf)] at hlim
  obtain ⟨F, hF⟩ := (hlim.eventually_lt_const h).exists
  rw [comp_apply, hrestrict (hmeas F)] at hF
  exact ⟨F.map (Embedding.subtype (· ∈ s)), by simp, by simpa using hF⟩

/-- A first-passage decomposition: if each piece `disjointed A k`, `k < n`, of a sequence of
measurable sets has at most `c` times the measure of its intersection with `C`, then the union of
the `A k`, `k < n`, has at most `c` times the measure of `C`. -/
theorem measure_biUnion_range_le_of_disjointed {A : ℕ → Set α} (hA : ∀ k, MeasurableSet (A k))
    {C : Set α} {c : ℝ≥0∞} {n : ℕ}
    (h : ∀ k < n, μ (disjointed A k) ≤ c * μ (disjointed A k ∩ C)) :
    μ (⋃ k ∈ Finset.range n, A k) ≤ c * μ C := by
  have hunion : ⋃ k ∈ Finset.range n, A k = ⋃ k ∈ Finset.range n, disjointed A k := by
    cases n with
    | zero => simp
    | succ n =>
      rw [biUnion_range_succ_disjointed, partialSups_eq_biSup]
      simp
  have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint (disjointed A) :=
    (disjoint_disjointed A).set_pairwise _
  have hD := MeasurableSet.disjointed hA
  calc μ (⋃ k ∈ Finset.range n, A k) ≤ ∑ k ∈ Finset.range n, μ (disjointed A k) :=
        hunion ▸ measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range n, c * μ (disjointed A k ∩ C) :=
        Finset.sum_le_sum fun k hk ↦ h k (Finset.mem_range.1 hk)
    _ = c * μ.restrict (⋃ k ∈ Finset.range n, disjointed A k) C := by
        rw [← Finset.mul_sum, Measure.restrict_biUnion_finset hdisj hD,
          Measure.sum_apply_of_countable, Finset.tsum_subtype (Finset.range n)
            fun k ↦ μ.restrict (disjointed A k) C]
        simp_rw [Measure.restrict_apply' (hD _), inter_comm]
    _ ≤ c * μ C := mul_le_mul_right (Measure.restrict_apply_le _ C) c

end MeasureTheory
