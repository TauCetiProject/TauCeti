/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Order.Monotone.Basic
import TauCeti.Topology.Order.FineGrid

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

/-- Along grids which become fine, the cell containing a time `s ∈ S` is eventually defined, the
values of `f` at its left and right endpoints converge to the left value `f' s` and to `f s`, and
two distinct times are eventually in different cells. Here `j k s` is the index of the cell
`(u k (j k s), u k (j k s + 1)]` of the `k`-th grid containing `s`. -/
private theorem exists_cellIndex {κ E : Type*} [TopologicalSpace E] {J S : Set ι} [J.OrdConnected]
    {r : ι} (hr : r ∈ J) (hSJ : S ⊆ J ∩ Ioi r) {f f' : ι → E}
    (hf : ∀ s ∈ S, ContinuousWithinAt f (J ∩ Ici s) s)
    (hf' : ∀ s ∈ S, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) {l : Filter κ} {N : κ → ℕ}
    {u : κ → ℕ → ι} (hu : ∀ k, Monotone (u k)) (huJ : ∀ k i, u k i ∈ J)
    (hfine : ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) :
    ∃ j : κ → S → ℕ, (∀ s, ∀ᶠ k in l, j k s < N k) ∧
      (∀ s t, s < t → ∀ᶠ k in l, j k s ≠ j k t) ∧
      (∀ s, Tendsto (fun k ↦ f (u k (j k s))) l (𝓝 (f' s))) ∧
      ∀ s, Tendsto (fun k ↦ f (u k (j k s + 1))) l (𝓝 (f s)) := by
  classical
  have hleft {c s : ι} (hc : c ∈ J) (hcs : c < s) : ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c s :=
    hfine c hc _ (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hcs))
  have hcell (k : κ) (s : S) : ∃ j, ((∃ i ≤ N k, u k i < s) ∧ ∃ i ≤ N k, s ≤ u k i) →
      j < N k ∧ u k j < s ∧ s ≤ u k (j + 1) := by
    by_cases h : (∃ i ≤ N k, u k i < s) ∧ ∃ i ≤ N k, s ≤ u k i
    · obtain ⟨⟨i, -, hi⟩, i', hi'N, hi'⟩ := h
      exact (exists_lt_mem_Ioc_of_mem_Ioc ⟨(hu k i.zero_le).trans_lt hi,
        hi'.trans (hu k hi'N)⟩).imp fun j hj _ ↦ hj
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  choose j hj using hcell
  have hj' (s : S) : ∀ᶠ k in l, j k s < N k ∧ u k (j k s) < s ∧ s ≤ u k (j k s + 1) := by
    filter_upwards [hleft hr (hSJ s.property).2, hfine s (hSJ s.property).1 univ univ_mem]
      with k ⟨i, hi, his⟩ ⟨i', hi', his', _⟩
    exact hj k s ⟨⟨i, hi, his.2⟩, i', hi', his'⟩
  -- The endpoints of this cell are the closest points of the grid.
  have hle {k : κ} {s : S} {i : ℕ} (h : u k (j k s) < s) (hi : s ≤ u k i) : j k s + 1 ≤ i :=
    (hu k).reflect_lt (h.trans_le hi)
  have hge {k : κ} {s : S} {i : ℕ} (h : s ≤ u k (j k s + 1)) (hi : u k i < s) : i ≤ j k s :=
    Nat.lt_succ_iff.1 ((hu k).reflect_lt (hi.trans_le h))
  refine ⟨j, fun s ↦ (hj' s).mono fun k hk ↦ hk.1, fun s t hst ↦ ?_, fun s ↦ ?_,
    fun s U hU ↦ mem_map.2 ?_⟩
  · filter_upwards [hj' s, hj' t, hleft (hSJ s.property).1 hst]
      with k ⟨_, h1, _⟩ ⟨_, _, h2⟩ ⟨i, _, hi⟩
    exact (Nat.lt_of_succ_le ((hle h1 hi.1).trans (hge h2 hi.2))).ne
  · refine tendsto_comp_of_isGreatest_inter_Iio (S := fun k ↦ range (u k)) (hSJ s.property).2
      (hf' s s.property) (fun c hrc hcs ↦ ?_) ((hj' s).mono fun k hk ↦ ?_)
    · have hcJ : c ∈ J := OrdConnected.out ‹_› hr (hSJ s.property).1 ⟨hrc, hcs.le⟩
      exact (hleft hcJ hcs).mono fun k ⟨i, _, hi⟩ ↦ ⟨_, mem_range_self i, hi⟩
    · refine ⟨⟨mem_range_self _, hk.2.1⟩, ?_⟩
      rintro _ ⟨⟨i, rfl⟩, hi⟩
      exact hu k (hge hk.2.2 hi)
  · obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hf s s.property hU)
    have hIcc : ∀ᶠ x in 𝓝 (s : ι), Icc (s : ι) x ⊆ V :=
      (tendsto_const_nhds.Icc tendsto_id).eventually (eventually_smallSets_subset.2 hV)
    filter_upwards [hj' s, hfine s (hSJ s.property).1 _ (mem_nhdsWithin_of_mem_nhds hIcc)]
      with k ⟨_, h1, h2⟩ ⟨i, _, hsi, hi⟩
    exact hVU ⟨hi ⟨h2, hu k (hle h1 hsi)⟩, huJ _ _, h2⟩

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
  -- We may assume that the grids are constant after their last point.
  wlog h : (∀ k, Monotone (u k)) ∧ ∀ k i, u k i ∈ J generalizing u
  · have hu' (k : κ) : Monotone fun i ↦ u k (min i (N k)) := (hu k).comp_inf_right
    have huJ' (k : κ) (i : ℕ) : u k (min i (N k)) ∈ J := huJ k _ (min_le_right _ _)
    refine (this (fun k ↦ (hu' k).monotoneOn _) (fun k i _ ↦ huJ' k i) (fun s hs U hU ↦ ?_)
      ⟨hu', huJ'⟩).trans_eq ?_
    · filter_upwards [hfine s hs U hU] with k ⟨i, hi, h⟩
      exact ⟨i, hi, by rwa [min_eq_left hi]⟩
    · refine congrArg (liminf · l) (funext fun k ↦ Finset.sum_congr rfl fun i hi ↦ ?_)
      have hi := Finset.mem_range.1 hi
      rw [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
  obtain ⟨hu, huJ⟩ := h
  obtain ⟨j, hjN, hjne, hlimL, hlimR⟩ := exists_cellIndex hr hSJ hf hf' hu huJ hfine
  -- Finitely many times eventually lie in different cells.
  have hinj (F : Finset S) : ∀ᶠ k in l, InjOn (j k) F := by
    have hall : ∀ᶠ k in l, ∀ s ∈ F, ∀ t ∈ F, s < t → j k s ≠ j k t :=
      (Finset.eventually_all F).2 fun s _ ↦ (Finset.eventually_all F).2 fun t _ ↦
        eventually_imp_distrib_left.2 (hjne s t)
    filter_upwards [hall] with k hk s hs t ht hst
    by_contra hne
    exact (lt_or_gt_of_ne hne).elim (fun h ↦ hk s hs t ht h hst) fun h ↦ hk t ht s hs h hst.symm
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  -- By semicontinuity, the sum over the cells containing the times of `F` is eventually above `y`.
  have hlsc : LowerSemicontinuous fun z : S → E × E ↦ ∑ s ∈ F, uncurry φ (z s) :=
    lowerSemicontinuous_sum fun s _ ↦ Semicontinuous.comp hφ (continuous_apply s)
  have hlim : Tendsto (fun k (s : S) ↦ (f (u k (j k s)), f (u k (j k s + 1)))) l
      (𝓝 fun s : S ↦ (f' s, f s)) :=
    tendsto_pi_nhds.2 fun s ↦ (hlimL s).prodMk_nhds (hlimR s)
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hlim.eventually (hlsc _ y hy), hinj F,
    (Finset.eventually_all F).2 fun s _ ↦ hjN s] with k hyk hinjk hjk
  refine hyk.le.trans ?_
  simp only [uncurry_apply_pair]
  rw [← Finset.sum_image (f := fun i ↦ φ (f (u k i)) (f (u k (i + 1)))) hinjk]
  exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun s hs ↦
    Finset.mem_range.2 (hjk s hs))

end TauCeti
