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

A family of grids in an interval `[S, T]` of a linear order *becomes dense* along a filter if every
nonempty open interval with endpoints in `[S, T]` eventually contains a grid point. Sequences of
such grids exist on every separable order (`TauCeti.exists_seq_monotone_grid_mem_Ioo`).

Let `f` be continuous on `[S, T]`, with `f a = f b` whenever `a ⋖ b`: for a càdlàg function, this
means that it has no jumps. Along grids which become dense, the largest increment of `f` tends to
zero (`ContinuousOn.eventually_forall_dist_lt_of_grid`). If `g` has bounded variation, then the sums
of the products of the increment sizes of `f` and `g` tend to zero
(`ContinuousOn.tendsto_sum_dist_mul_dist_of_grid`). In particular, if `f` also has bounded
variation, then its sums of squared increments tend to zero
(`BoundedVariationOn.tendsto_sum_dist_sq_of_grid`).

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Chapter VI.
-/

public section

open Filter Set
open scoped Topology

variable {ι κ E F : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [CompactIccSpace ι] [PseudoMetricSpace E] [PseudoMetricSpace F] {f : ι → E} {g : ι → F}
  {S T : ι} {l : Filter κ} {n : κ → ℕ} {u : κ → ℕ → ι}

/-- Let `f` be continuous on `[S, T]`, with equal values at the ends of every gap `a ⋖ b` of
`[S, T]`, and let `g` have bounded variation on `[S, T]`. Along grids of `[S, T]` which become
dense, the sums of the products of the increment sizes of `f` and `g` tend to zero. -/
theorem ContinuousOn.tendsto_sum_dist_mul_dist_of_grid (hf : ContinuousOn f (Icc S T))
    (hgap : ∀ a ∈ Icc S T, ∀ b ∈ Icc S T, a ⋖ b → f a = f b)
    (hg : BoundedVariationOn g (Icc S T))
    (hu : ∀ k, MonotoneOn (u k) (Iic (n k))) (hmem : ∀ k, ∀ i ≤ n k, u k i ∈ Icc S T)
    (hdense : ∀ a ∈ Icc S T, ∀ b ∈ Icc S T, (Ioo a b).Nonempty →
      ∀ᶠ k in l, ∃ i ≤ n k, u k i ∈ Ioo a b) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), dist (f (u k (i + 1))) (f (u k i)) *
      dist (g (u k (i + 1))) (g (u k i))) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg dist_nonneg dist_nonneg),
    fun ε hε ↦ ?_⟩
  have hV : 0 < (eVariationOn g (Icc S T)).toReal + 1 := by positivity
  have hδ := div_pos hε hV
  filter_upwards [hf.eventually_forall_dist_lt_of_grid hgap hu hmem hdense hδ] with k hk
  refine (hg.sum_dist_mul_dist_le (hu k) (hmem k) hδ.le fun i hi ↦ (hk i hi).le).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ hV]
  linarith

/-- Let `f` have bounded variation and be continuous on `[S, T]`, with equal values at the ends of
every gap `a ⋖ b` of `[S, T]`. Along grids of `[S, T]` which become dense, the sums of the squared
increments of `f` tend to zero. -/
theorem BoundedVariationOn.tendsto_sum_dist_sq_of_grid (hv : BoundedVariationOn f (Icc S T))
    (hf : ContinuousOn f (Icc S T))
    (hgap : ∀ a ∈ Icc S T, ∀ b ∈ Icc S T, a ⋖ b → f a = f b)
    (hu : ∀ k, MonotoneOn (u k) (Iic (n k))) (hmem : ∀ k, ∀ i ≤ n k, u k i ∈ Icc S T)
    (hdense : ∀ a ∈ Icc S T, ∀ b ∈ Icc S T, (Ioo a b).Nonempty →
      ∀ᶠ k in l, ∃ i ≤ n k, u k i ∈ Ioo a b) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), dist (f (u k (i + 1))) (f (u k i)) ^ 2)
      l (𝓝 0) := by
  simpa only [pow_two] using hf.tendsto_sum_dist_mul_dist_of_grid hgap hv hu hmem hdense
