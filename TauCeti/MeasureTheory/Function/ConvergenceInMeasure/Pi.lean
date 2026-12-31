/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Convergence in probability in the topology of pointwise convergence

If, for every `j`, the coordinates `X i j` of random elements of a product `∀ j, E j` of
pseudometric spaces converge in probability to `c j`, then `X i` lies in any given neighbourhood of
`c` for the product topology with probability tending to `1`. The index type of the product is
arbitrary, so this applies to random functions that converge in probability at every point. The
measure spaces may vary with `i`, and no measurability is assumed.

## Main statements

* `TauCeti.tendsto_measure_notMem_of_forall_tendstoInProbability`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti

/-- If the coordinates of `X i` converge in probability to those of `c`, then the outer probability
that `X i` lies outside a given neighbourhood of `c` in the product topology tends to `0`. -/
theorem tendsto_measure_notMem_of_forall_tendstoInProbability {ι κ : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {l : Filter ι} {E : κ → Type*}
    [∀ j, PseudoMetricSpace (E j)] {X : ∀ i, Ω i → ∀ j, E j} {c : ∀ j, E j}
    (h : ∀ j, TendstoInProbability μ (fun i ω ↦ X i ω j) l (c j)) {V : Set (∀ j, E j)}
    (hV : V ∈ 𝓝 c) : Tendsto (fun i ↦ μ i {ω | X i ω ∉ V}) l (𝓝 0) := by
  rw [nhds_pi, mem_pi'] at hV
  obtain ⟨I, t, ht, htV⟩ := hV
  choose ε hε hεt using fun j ↦ Metric.mem_nhds_iff.1 (ht j)
  have hsum : Tendsto (fun i ↦ ∑ j ∈ I, μ i {ω | ε j ≤ dist (X i ω j) (c j)}) l (𝓝 0) := by
    simpa using tendsto_finsetSum I fun j _ ↦ tendstoInProbability_iff_dist.1 (h j) (ε j) (hε j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_biUnion_finset_le I _)
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
  exact hω (htV fun j hj ↦ hεt j (hcon j hj))

end TauCeti
