/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.QuadraticSums.BoundedVariation
public import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Order.DenseGrid

/-!
# Quadratic sums along grids which become dense

A sequence of grids in an interval `[S, T]` of a linear order *becomes dense* if every nonempty open
interval with endpoints in `[S, T]` contains a point which belongs to all but finitely many grids.
Such sequences exist on every separable order (`TauCeti.exists_seq_monotone_grid_mem_Ioo`).

Let `f` be continuous on `[S, T]`, with `f a = f b` whenever `a ⋖ b`: for a càdlàg function, this
means that it has no jumps. Along grids which become dense, the largest increment of `f` tends to
zero (`ContinuousOn.eventually_forall_dist_lt_of_grid`). If `f` also has bounded variation, then its
sums of squared increments tend to zero (`BoundedVariationOn.tendsto_sum_dist_sq_of_grid`).

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Chapter VI.
-/

public section

open Filter Set
open scoped Topology

variable {ι E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [CompactIccSpace ι] [FirstCountableTopology ι] [PseudoMetricSpace E]
  {f : ι → E} {S T : ι} {n : ℕ → ℕ} {u : ℕ → ℕ → ι}

/-- Let `f` have bounded variation and be continuous on `[S, T]`, with equal values at the ends of
every gap `a ⋖ b` of `[S, T]`. Along a sequence of grids of `[S, T]` which becomes dense, the sums
of the squared increments of `f` tend to zero. -/
theorem BoundedVariationOn.tendsto_sum_dist_sq_of_grid (hv : BoundedVariationOn f (Icc S T))
    (hf : ContinuousOn f (Icc S T))
    (hgap : ∀ a ∈ Icc S T, ∀ b ∈ Icc S T, a ⋖ b → f a = f b)
    (hu : ∀ k, MonotoneOn (u k) (Iic (n k))) (hmem : ∀ k, ∀ i ≤ n k, u k i ∈ Icc S T)
    (hdense : ∀ a ∈ Icc S T, ∀ b ∈ Icc S T, (Ioo a b).Nonempty →
      ∃ d ∈ Ioo a b, ∀ᶠ k in atTop, ∃ i ≤ n k, u k i = d) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), dist (f (u k (i + 1))) (f (u k i)) ^ 2)
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    fun ε hε ↦ ?_⟩
  have hV : 0 < (eVariationOn f (Icc S T)).toReal + 1 := by positivity
  have hδ := div_pos hε hV
  filter_upwards [hf.eventually_forall_dist_lt_of_grid hgap hu hmem hdense hδ] with k hk
  simp only [pow_two]
  refine (hv.sum_dist_mul_dist_le (hu k) (hmem k) hδ.le fun i hi ↦ (hk i hi).le).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ hV]
  linarith
