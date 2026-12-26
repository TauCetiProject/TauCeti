/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Topology.Order.GridCell

/-!
# Sums over the jumps of a path and sums over grids

Let `f` be a path indexed by a linear order `ι` with the order topology, right-continuous and with
left values `f' s`, and let `φ : E → E → ℝ≥0∞` be jointly lower semicontinuous, for instance
`φ x y = edist x y ^ 2`, measuring the size of a jump from `x` to `y`. The sum of `φ (f' s) (f s)`
over a set of times `s` is at most the lower limit of the sums `∑ i, φ (f (u i)) (f (u (i + 1)))`
along grids `u 0 ≤ ⋯ ≤ u N` which become fine (`LowerSemicontinuous.tsum_le_liminf_sum_range`).
Nothing is assumed on the sums over the grids: both sides may be infinite.

The left value of `f` at `s` is its limit along `atTop` on `Iio s`. This is the left limit when
`s` is not isolated on the left, and the value at the predecessor of `s` when there is one, so that
on `ℕ` the jumps of `f` are its increments. The time set may have gaps and a greatest element.

In a second countable order, one sequence of grids is fine enough for all paths
(`IsLeast.exists_seq_monotone_grid`).

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Theorem 6.22, where the bound is used for the squared jumps of a martingale.
-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace TauCeti

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]

/-- **The sum over the jumps is at most the lower limit of the sums over fine grids.** Let `J` be
an interval containing `r`, and let `S` be a set of times of `J` after `r`, at which the path `f` is
right-continuous in `J` and has the left value `f' s`. If `φ` is lower semicontinuous and the grids
`u k 0 ≤ ⋯ ≤ u k (N k)` become fine in `J`, then the sum of the `φ (f' s) (f s)` over `s ∈ S` is at
most the lower limit of the sums of `φ` over the cells of the grids. -/
theorem _root_.LowerSemicontinuous.tsum_le_liminf_sum_range {κ E : Type*}
    [TopologicalSpace E] {φ : E → E → ℝ≥0∞}
    (hφ : LowerSemicontinuous (uncurry φ)) {J S : Set ι} [J.OrdConnected] {r : ι} (hr : r ∈ J)
    (hSJ : S ⊆ J ∩ Ioi r) {f f' : ι → E}
    (hf : ∀ s ∈ S, ContinuousWithinAt f (J ∩ Ici s) s)
    (hf' : ∀ s ∈ S, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) {l : Filter κ} {N : κ → ℕ}
    {u : κ → ℕ → ι} (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (huJ : ∀ k, ∀ i ≤ N k, u k i ∈ J)
    (hfine : ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) :
    ∑' s : S, φ (f' s) (f s) ≤
      liminf (fun k ↦ ∑ i ∈ Finset.range (N k), φ (f (u k i)) (f (u k (i + 1)))) l := by
  classical
  obtain ⟨j, hj⟩ := exists_forall_eventually_mem_Ioc hr hSJ hu hfine
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  -- By semicontinuity, the sum over the cells containing the times of `F` is eventually above `y`.
  have hlsc : LowerSemicontinuous fun z : S → E × E ↦ ∑ s ∈ F, uncurry φ (z s) :=
    lowerSemicontinuous_sum fun s _ ↦ Semicontinuous.comp hφ (continuous_apply s)
  have hlim : Tendsto (fun k (s : S) ↦ (f (u k (j s k)), f (u k (j s k + 1)))) l
      (𝓝 fun s : S ↦ (f' s, f s)) :=
    tendsto_pi_nhds.2 fun s ↦ (hf s s.property).tendsto_prodMk_of_mem_Ioc hr hu huJ hfine
      (hSJ s.property) (hf' s s.property) (hj s)
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hlim.eventually (hlsc _ y hy),
    eventually_injOn_of_mem_Ioc (hSJ.trans inter_subset_left) hu hfine hj F,
    (Finset.eventually_all F).2 fun s _ ↦ hj s] with k hyk hinjk hjk
  refine hyk.le.trans ?_
  simp only [uncurry_apply_pair]
  rw [← Finset.sum_image (f := fun i ↦ φ (f (u k i)) (f (u k (i + 1)))) hinjk]
  exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun s hs ↦
    Finset.mem_range.2 (hjk s hs).1)

end TauCeti
