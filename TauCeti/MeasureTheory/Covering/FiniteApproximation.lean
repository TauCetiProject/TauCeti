/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Continuity
public import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Finite approximation by shrinking closed balls

An almost everywhere cover by recurring balls yields a finite cover of more
than half the measure inside the open set, even after discarding a finite prefix.
-/

public section

open Set Filter Metric MeasureTheory Finset
open scoped Topology ENNReal

namespace MeasureTheory

/-- If almost every point of an open set of positive finite measure belongs to infinitely
many shrinking closed balls, finitely many balls inside the set beyond any cutoff
cover more than half its measure. No disjointness or regularity of the measure is required. -/
theorem exists_finset_closedBall_half_lt_of_frequently_mem
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) {c : ℕ → E} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (U : Set E) (hU : IsOpen U) (G : ℕ)
    (hf : ∀ᵐ x ∂μ, x ∈ U → ∃ᶠ n in atTop, x ∈ closedBall (c n) (r n))
    (hpos : μ U ≠ 0) (hfin : μ U ≠ ∞) :
    ∃ t : Finset ℕ, (∀ n ∈ t, G ≤ n ∧ closedBall (c n) (r n) ⊆ U) ∧
      μ U / 2 < μ (⋃ n ∈ t, closedBall (c n) (r n)) := by
  classical
  let t (N : ℕ) := (Finset.range N).filter
    (fun n ↦ G ≤ n ∧ closedBall (c n) (r n) ⊆ U)
  let partialUnion (N : ℕ) := ⋃ n ∈ t N, closedBall (c n) (r n)
  have hmono : Monotone partialUnion := by
    intro N M h x hx
    obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr
      ⟨Finset.range_mono h (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩, hx⟩
  have hae : U ≤ᵐ[μ] ⋃ N, partialUnion N := by
    filter_upwards [hf] with x h hx
    obtain ⟨n, hG, hin, hsub⟩ := Metric.exists_closedBall_subset_of_frequently_mem hr hU hx (h hx) G
    exact Set.mem_iUnion.mpr ⟨n+1, Set.mem_iUnion₂.mpr
      ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hG, hsub⟩, hin⟩⟩
  have hl := (ENNReal.half_lt_self hpos hfin).trans_le (measure_mono_ae hae)
  rw [hmono.measure_iUnion] at hl
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hl
  exact ⟨t N, fun n hn ↦ (Finset.mem_filter.mp hn).2, hN⟩

end MeasureTheory
