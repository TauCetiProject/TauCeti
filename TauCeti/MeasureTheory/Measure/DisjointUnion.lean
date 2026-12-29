/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Sqrt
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

/-- A nonnegative sequence whose square is the uncovered real mass of a countable pairwise a.e.
disjoint union of finite measure tends to zero. -/
theorem tendsto_zero_of_sq_eq_measure_iUnion_sub_sum_range {f : ℕ → Set α}
    (hf : ∀ k, NullMeasurableSet (f k) μ)
    (hdisj : Pairwise (AEDisjoint μ on f))
    (hfin : μ (⋃ k, f k) ≠ ∞)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsq : ∀ n, a n ^ 2 = (μ (⋃ k, f k)).toReal - ∑ k ∈ Finset.range n, (μ (f k)).toReal) :
    Tendsto a atTop (𝓝 0) := by
  have hmass := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_measure_iUnion_sub_sum_range hf hdisj hfin)
  have hsqrt := hmass.sqrt
  rw [ENNReal.toReal_zero, Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n => ?_
  have hfk_ne_top (k : ℕ) : μ (f k) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono (subset_iUnion f k))
  have hle := sum_measure_le_measure_iUnion hf hdisj (Finset.range n)
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_sub_of_le hle hfin, ENNReal.toReal_sum fun k _ => hfk_ne_top k,
    ← hsq n, Real.sqrt_sq (ha n)]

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
