/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Data.Finset.Sort
import TauCeti.Data.Set.FiniteExhaustion

/-!
# Sums over the jumps of a path and sums over grids

Let `f` be a path indexed by a linear order `ι` with the order topology, right-continuous and with
left values `f' s`, and let `φ x y ≥ 0` measure the size of a jump from `x` to `y`, for instance
`φ x y = edist x y ^ 2`. The sum of `φ (f' s) (f s)` over a set of times `s` is at most the lower
limit of the sums `∑ i, φ (f (u i)) (f (u (i + 1)))` along grids `u 0 ≤ ⋯ ≤ u N` which become fine
(`TauCeti.tsum_le_liminf_sum_range`). Nothing is assumed on the sums over the grids: both sides
may be infinite.

The left value of `f` at `s` is its limit along `atTop` on `Iio s`. This is the left limit when
`s` is not isolated on the left, and the value at the predecessor of `s` when there is one, so that
on `ℕ` the jumps of `f` are its increments. The time set may have gaps and a greatest element.

In a second countable order, one sequence of grids is fine enough for all paths
(`TauCeti.exists_seq_monotone_grid`).

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Theorem 6.22, where the bound is used for the squared jumps of a martingale.
-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace TauCeti

variable {ι : Type*} [LinearOrder ι]

/-- A time `s` which is after some point of a grid `u 0 ≤ ⋯ ≤ u N` and not after all of them lies in
a cell `(u j, u (j + 1)]` of the grid. -/
private theorem exists_lt_le_succ {N : ℕ} {u : ℕ → ι} {s : ι} (hu : Monotone u)
    (h0 : ∃ i ≤ N, u i < s) (h1 : ∃ i ≤ N, s ≤ u i) : ∃ j < N, u j < s ∧ s ≤ u (j + 1) := by
  classical
  obtain ⟨i, -, hi⟩ := h0
  obtain ⟨m, hmN, hm⟩ := h1
  have hex : ∃ n, s ≤ u n := ⟨m, hm⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦
    ((h ▸ Nat.find_spec hex).trans (hu i.zero_le)).not_gt hi
  have hjN : j + 1 ≤ N := hj ▸ (Nat.find_le hm).trans hmN
  exact ⟨j, hjN, not_le.1 (Nat.find_min hex (hj ▸ j.lt_succ_self)), hj ▸ Nat.find_spec hex⟩

/-- A finite set of times with least element `r` is the range of a grid starting at `r`. -/
private theorem exists_monotone_grid_of_finset {D : Finset ι} {r : ι} (hr : r ∈ D)
    (hD : ∀ d ∈ D, r ≤ d) :
    ∃ (N : ℕ) (u : ℕ → ι), Monotone u ∧ (∀ i, u i ∈ D) ∧ u 0 = r ∧ ∀ d ∈ D, ∃ i ≤ N, u i = d := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem hr)
  let e := D.orderEmbOfFin hN
  have hmem (i) : e i ∈ D := D.orderEmbOfFin_mem hN i
  have hex (d : ι) (hd : d ∈ D) : ∃ i, e i = d := by
    rwa [← Finset.mem_coe, ← Finset.range_orderEmbOfFin D hN] at hd
  refine ⟨N, fun i ↦ e ⟨min i N, by omega⟩, fun i j hij ↦ e.monotone ?_, fun i ↦ hmem _, ?_,
    fun d hd ↦ ?_⟩
  · exact Fin.mk_le_mk.2 (min_le_min_right N hij)
  · obtain ⟨i, hi⟩ := hex r hr
    refine le_antisymm ?_ (hD _ (hmem _))
    exact (e.monotone (Fin.mk_le_mk.2 (by simp))).trans_eq hi
  · obtain ⟨i, hi⟩ := hex d hd
    refine ⟨i, Nat.lt_succ_iff.1 i.isLt, hi ▸ congrArg e (Fin.ext ?_)⟩
    simpa using Nat.lt_succ_iff.1 i.isLt

variable [TopologicalSpace ι] [OrderTopology ι]

/-- **Fine grids.** Let `J` be an interval of a second countable linear order with least element
`r`. There are grids `r = u k 0 ≤ u k 1 ≤ ⋯ ≤ u k (N k)` in `J` such that every right neighbourhood
of a time `s ∈ J` within `J` contains a point `u k i ≥ s` of the grid for `k` large. If `s` is
isolated on the right in `J`, for instance if it is the greatest element of `J`, this says that `s`
itself belongs to the grid for `k` large. -/
theorem exists_seq_monotone_grid [SecondCountableTopology ι] {J : Set ι} [J.OrdConnected] {r : ι}
    (hr : IsLeast J r) :
    ∃ (N : ℕ → ℕ) (u : ℕ → ℕ → ι), (∀ k, Monotone (u k)) ∧ (∀ k i, u k i ∈ J) ∧
      (∀ k, u k 0 = r) ∧
      ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in atTop, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U := by
  classical
  -- `Q` contains a dense set, the points isolated on the right, and the greatest element of `J`.
  obtain ⟨S, hSc, hS⟩ := TopologicalSpace.exists_countable_dense ι
  let Q : Set ι := (S ∪ {x | ∃ y, x ⋖ y} ∪ {x | IsGreatest J x}) ∩ J
  have hsub : {x | IsGreatest J x}.Subsingleton := fun x hx y hy ↦ IsGreatest.unique hx hy
  have hQc : Q.Countable := ((hSc.union countable_setOfPred_covBy_right).union
    hsub.countable).mono inter_subset_left
  have hQ (s : ι) (hs : s ∈ J) (U : Set ι) (hU : U ∈ 𝓝[J ∩ Ici s] s) : ∃ q ∈ Q, s ≤ q ∧ q ∈ U := by
    have hsU : s ∈ U := mem_of_mem_nhdsWithin (show s ∈ J ∩ Ici s from ⟨hs, self_mem_Ici⟩) hU
    by_cases hmax : IsGreatest J s
    · exact ⟨s, ⟨Or.inr hmax, hs⟩, le_rfl, hsU⟩
    obtain ⟨x, hx, hsx⟩ : ∃ x ∈ J, s < x := by
      by_contra! h
      exact hmax ⟨hs, h⟩
    obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
    obtain ⟨d, hsd, hd⟩ := exists_Ico_subset_of_mem_nhds hV ⟨x, hsx⟩
    have hsub : Ico s (min d x) ⊆ J ∩ U := fun y hy ↦
      have hyJ : y ∈ J := OrdConnected.out ‹_› hs hx ⟨hy.1, (hy.2.trans_le (min_le_right _ _)).le⟩
      ⟨hyJ, hVU ⟨hd ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩, hyJ, hy.1⟩⟩
    by_cases hne : (Ioo s (min d x)).Nonempty
    · obtain ⟨q, hq, hqS⟩ := hS.inter_open_nonempty _ isOpen_Ioo hne
      have hq' := hsub ⟨hq.1.le, hq.2⟩
      exact ⟨q, ⟨Or.inl (Or.inl hqS), hq'.1⟩, hq.1.le, hq'.2⟩
    · exact ⟨s, ⟨Or.inl (Or.inr ⟨_, covBy_iff_Ioo_eq.2 ⟨lt_min hsd hsx,
        not_nonempty_iff_eq_empty.1 hne⟩⟩), hs⟩, le_rfl, hsU⟩
  obtain ⟨D, hDmono, hDQ, hD⟩ := hQc.exists_monotone_finset_exhaustion
  have hDJ (k : ℕ) (d : ι) (hd : d ∈ insert r (D k)) : d ∈ J := by
    obtain rfl | hd := Finset.mem_insert.1 hd
    exacts [hr.1, (hDQ k hd).2]
  choose N u hu huD hu0 huN using fun k ↦ exists_monotone_grid_of_finset
    (Finset.mem_insert_self r (D k)) fun d hd ↦ hr.2 (hDJ k d hd)
  refine ⟨N, u, hu, fun k i ↦ hDJ k _ (huD k i), hu0, fun s hs U hU ↦ ?_⟩
  obtain ⟨q, hqQ, hsq, hqU⟩ := hQ s hs U hU
  obtain ⟨k₀, hk₀⟩ := hD q hqQ
  filter_upwards [eventually_ge_atTop k₀] with k hk
  obtain ⟨i, hi, rfl⟩ := huN k q (Finset.mem_insert_of_mem (hDmono hk hk₀))
  exact ⟨i, hi, hsq, hqU⟩

/-- Along grids which become fine, the cell containing a time `s` is eventually defined, its
endpoints converge to `s` from the left and from the right, and two times are eventually in
different cells. Here `j k s` is the index of the cell `(u k (j k s), u k (j k s + 1)]` of the
`k`-th grid containing `s`. -/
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
    · exact (exists_lt_le_succ (hu k) h.1 h.2).imp fun j hj _ ↦ hj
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
  refine ⟨j, fun s ↦ (hj' s).mono fun k hk ↦ hk.1, fun s t hst ↦ ?_, fun s U hU ↦ mem_map.2 ?_,
    fun s U hU ↦ mem_map.2 ?_⟩
  · filter_upwards [hj' s, hj' t, hleft (hSJ s.property).1 hst]
      with k ⟨_, h1, _⟩ ⟨_, _, h2⟩ ⟨i, _, hi⟩
    exact (Nat.lt_of_succ_le ((hle h1 hi.1).trans (hge h2 hi.2))).ne
  · have : Nonempty (Iio (s : ι)) := ⟨⟨r, (hSJ s.property).2⟩⟩
    obtain ⟨c, hc⟩ := mem_atTop_sets.1 (hf' s s.property hU)
    have hcs : max r c < s := max_lt (hSJ s.property).2 c.property
    have hcJ : max r c ∈ J := OrdConnected.out ‹_› hr (hSJ s.property).1 ⟨le_max_left _ _, hcs.le⟩
    filter_upwards [hj' s, hleft hcJ hcs] with k ⟨_, h1, h2⟩ ⟨i, _, hi⟩
    exact hc ⟨_, h1⟩ (((le_max_right _ _).trans hi.1).trans (hu k (hge h2 hi.2)))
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
theorem tsum_le_liminf_sum_range {κ E : Type*} [TopologicalSpace E] {φ : E → E → ℝ≥0∞}
    (hφ : LowerSemicontinuous (uncurry φ)) {J S : Set ι} [J.OrdConnected] {r : ι} (hr : r ∈ J)
    (hSJ : S ⊆ J ∩ Ioi r) {f f' : ι → E}
    (hf : ∀ s ∈ S, ContinuousWithinAt f (J ∩ Ici s) s)
    (hf' : ∀ s ∈ S, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) {l : Filter κ} {N : κ → ℕ}
    {u : κ → ℕ → ι} (hu : ∀ k, Monotone (u k)) (huJ : ∀ k i, u k i ∈ J)
    (hfine : ∀ s ∈ J, ∀ U ∈ 𝓝[J ∩ Ici s] s, ∀ᶠ k in l, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) :
    ∑' s : S, φ (f' s) (f s) ≤
      liminf (fun k ↦ ∑ i ∈ Finset.range (N k), φ (f (u k i)) (f (u k (i + 1)))) l := by
  classical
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
