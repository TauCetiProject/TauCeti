/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.PathLaw.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.MeasureTheory.Measure.NatCast
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Stopping

/-!
# Successive disjoint hits of a set by a path

Let `ω : ℕ → S` be a path and `A` a set of states. The *successive disjoint hits* of `A` are the
times `σ₀ < σ₁ < …`, where `σ₀` is the first time at which `ω` is in `A` and `σ_(k+1)` is the
first time after `σ_k` at which `ω` is in `A` at a point other than `ω σ_k`. Returns to the last
point reached are thus not counted, unlike in the successive visits to `A`. A time that does not
exist is `⊤`, and so is every later one. The *skeleton* is the sequence of points `ω σ_k`, and the
*durations* are the differences `σ_(k+1) - σ_k`.

For a random walk on a graph and a set `A` of vertices, the skeleton is the walk watched on `A`
with immediate returns to the same point left out. This is how the walks on two successive graphs
approximating a self-similar set are compared: the walk on the finer graph is watched at its
disjoint hits of the vertices of the coarser one.

## Main definitions

* `TauCeti.Probability.disjointHits A ω k`: the time `σ_k`, in `WithTop ℕ`.
* `TauCeti.Probability.skeleton A ω k`: the point `ω σ_k`, read as `ω 0` when `σ_k = ⊤`.
* `TauCeti.Probability.durations A ω k`: the time `σ_(k+1) - σ_k`, read as `0` when
  `σ_(k+1) = ⊤`.

## Main results

* `TauCeti.Probability.apply_eq_skeleton`: at a time in `[σ_k, σ_(k+1))` at which the path is in
  `A`, it is at the skeleton point `ω σ_k`. By `TauCeti.Probability.exists_disjointHits_le_and_lt`
  every time from `σ₀` on lies in one of these intervals.
* `TauCeti.Probability.disjointHits_one_of_mem`: for a path that starts in `A`, `σ₁` is the first
  time at which the path is in `A` away from its starting point.
* `TauCeti.Probability.disjointHits_one_eq_top_iff`: `σ₁` is missing exactly when the path visits at
  most one point of `A`.
* `TauCeti.Probability.disjointHits_ne_top`: every disjoint hit exists if, for each point `y`, the
  path is infinitely often in `A` away from `y`. By
  `TauCeti.Probability.disjointHits_ne_top_of_infinite` this is so if it is infinitely often at each
  of two different points of `A`.
* `TauCeti.Probability.disjointHits_add`: the path seen from the time `σ_k` makes its disjoint hits
  at the times `σ_(k+j) - σ_k`. So restarting a path that starts in `A` at its disjoint hit `σ₁`,
  `k` times in a row, gives the path seen from `σ_k`
  (`TauCeti.Probability.iterate_stoppedValue_shift_disjointHits`). The skeleton and the durations
  are read off these restarts (`TauCeti.Probability.skeleton_eq_iterate_stoppedValue`,
  `TauCeti.Probability.durations_eq_iterate_stoppedValue`).
* `TauCeti.Probability.iterate_succ_stoppedValue_shift_disjointHits` and
  `TauCeti.Probability.disjointHits_one_iterate_stoppedValue_eq_top_iff`: wherever the path starts,
  `k + 1` restarts give the path seen from `σ_(k+1)`, if this hit exists, and the path restarted `k`
  times has no next disjoint hit exactly when `σ_(k+1)` is missing.
* `TauCeti.Probability.hittingAfter_eq_disjointHits` and
  `TauCeti.Probability.hittingAfter_skeleton_eq_top_iff`: for `B ⊆ A`, the path is in `B` for the
  first time at `σ_N`, where `N` is the first index at which the skeleton is in `B`, and both are
  infinite together.
* `TauCeti.Probability.disjointHits_add_sum_Ico_durations`: `σ_M + D_M + ⋯ + D_(N-1) = σ_N` for
  `M ≤ N`, if the hit `σ_N` exists. The case `M = 0` is
  `TauCeti.Probability.disjointHits_eq_add_sum_durations`.
* `TauCeti.Probability.disjointHits_eq_disjointHits_of_skeleton`,
  `TauCeti.Probability.skeleton_skeleton` and `TauCeti.Probability.durations_eq_sum_Ico`: for
  `B ⊆ A`, the disjoint hit `j` of `B` by the path is the hit `σ_(S_j)` of `A`, where `S_j` is the
  disjoint hit `j` of `B` by the skeleton on `A`, if `S_j` is finite. So the point `j` of the
  skeleton on `B` is the point `S_j` of the skeleton on `A`, if `S_j` is finite, and the duration
  `j` on `B` is the sum `D_(S_j) + ⋯ + D_(S_(j+1) - 1)`, if the path has a disjoint hit `j + 1` of
  `B`.
* `TauCeti.Probability.disjointHits_le_disjointHits_of_skeleton`: for arbitrary `A` and `B`, the
  disjoint hit `j` of `B` by the path is at most `σ_(S_j)`, if `S_j` is finite. Both times may be
  infinite.
* `Set.InjOn.disjointHits_comp`, `Set.InjOn.skeleton_comp` and `Set.InjOn.durations_comp`: how a
  map that is injective on the preimage of the set acts on the hits.
* `TauCeti.Probability.disjointHits_eq_natCast`: `σ_k = k` for a path in `A` that moves to a
  different point at every step.
* `MeasureTheory.Adapted.isStoppingTime_disjointHits`: for an adapted process, the successive
  disjoint hits of a measurable set are stopping times.
* `TauCeti.Probability.map_disjointHits_eq_of_map_prodMk_eq_prod`: if the joint law of `ω σ_k` and
  `σ_k` is a product `Q.prod ρ` with `Q` a probability measure, then `σ_k` has the law `ρ`.

## References

* M. T. Barlow, *Diffusions on fractals*, in *Lectures on probability theory and statistics*
  (Saint-Flour, 1995), Lecture Notes in Mathematics 1690, Springer, 1998, Definition 2.14.
-/

public section

open Function Set

namespace TauCeti.Probability

variable {S : Type*} {A B : Set S} {ω : ℕ → S} {k t : ℕ}

/-- The successive disjoint hits of a set `A` by a path `ω`: `σ₀` is the first time at which `ω` is
in `A`, and `σ_(k+1)` is the first time after `σ_k` at which `ω` is in `A` and differs from
`ω σ_k`. A time that does not exist is `⊤`, and every later one is `⊤` too. -/
noncomputable def disjointHits (A : Set S) (ω : ℕ → S) : ℕ → WithTop ℕ
  | 0 => hittingAfter ω A 0
  | k + 1 => (disjointHits A ω k).recTopCoe ⊤ fun t ↦ hittingAfter ω (A \ {ω t}) (t + 1)

/-- The path `ω` watched at its successive disjoint hits of `A`: the point `ω σ_k`, read as `ω 0`
when `σ_k = ⊤`. -/
noncomputable def skeleton (A : Set S) (ω : ℕ → S) (k : ℕ) : S :=
  ω ((disjointHits A ω k).untopD 0)

/-- The durations `σ_(k+1) - σ_k` between successive disjoint hits of `A`, read as `0` when
`σ_(k+1) = ⊤`. -/
noncomputable def durations (A : Set S) (ω : ℕ → S) (k : ℕ) : ℕ :=
  (disjointHits A ω (k + 1)).untopD 0 - (disjointHits A ω k).untopD 0

/-- The duration `k` is the difference of the hits `k + 1` and `k`, a missing one read as `0`. -/
theorem durations_def (A : Set S) (ω : ℕ → S) (k : ℕ) :
    durations A ω k = (disjointHits A ω (k + 1)).untopD 0 - (disjointHits A ω k).untopD 0 :=
  (rfl)

/-! ### The recursion -/

/-- The first disjoint hit is the first entrance time. -/
@[simp]
theorem disjointHits_zero (A : Set S) (ω : ℕ → S) : disjointHits A ω 0 = hittingAfter ω A 0 :=
  (rfl)

/-- A path that starts in `A` makes its first disjoint hit at time `0`. -/
theorem disjointHits_zero_of_mem (h : ω 0 ∈ A) : disjointHits A ω 0 = (0 : ℕ) := by
  rw [disjointHits_zero, Nat.cast_withTop]
  exact hittingAfter_eq_start h

/-- After a disjoint hit at the finite time `t`, the next one is the first time after `t` at which
the path is in `A` away from `ω t`. -/
theorem disjointHits_succ_of_eq (h : disjointHits A ω k = t) :
    disjointHits A ω (k + 1) = hittingAfter ω (A \ {ω t}) (t + 1) := by
  rw [disjointHits, h, WithTop.recTopCoe_natCast]

/-- For a path that starts in `A`, the disjoint hit `σ₁` is the first time at which the path is in
`A` away from its starting point. -/
theorem disjointHits_one_of_mem (h : ω 0 ∈ A) :
    disjointHits A ω 1 = hittingAfter ω (A \ {ω 0}) 0 := by
  rw [disjointHits_succ_of_eq (disjointHits_zero_of_mem h)]
  exact MeasureTheory.hittingAfter_succ_of_notMem (u := fun n (ω : ℕ → S) ↦ ω n)
    fun h0 ↦ h0.2 rfl

/-- After a missing disjoint hit, the next one is missing too. -/
theorem disjointHits_succ_of_eq_top (h : disjointHits A ω k = ⊤) :
    disjointHits A ω (k + 1) = ⊤ := by
  rw [disjointHits, h, WithTop.recTopCoe_top]

/-- The skeleton point at a finite disjoint hit. -/
theorem skeleton_of_eq (h : disjointHits A ω k = t) : skeleton A ω k = ω t := by
  rw [skeleton, h, Nat.cast_withTop, WithTop.untopD_coe]

/-- The skeleton reads `ω 0` at a missing disjoint hit. -/
theorem skeleton_of_eq_top (h : disjointHits A ω k = ⊤) : skeleton A ω k = ω 0 := by
  rw [skeleton, h, WithTop.untopD_top]

/-- The duration between two finite disjoint hits. -/
theorem durations_of_eq {s : ℕ} (hs : disjointHits A ω k = s)
    (ht : disjointHits A ω (k + 1) = t) : durations A ω k = t - s := by
  simp only [durations, hs, ht, Nat.cast_withTop, WithTop.untopD_coe]

/-- A duration reads `0` when the hit that ends it is missing. -/
theorem durations_of_eq_top (h : disjointHits A ω (k + 1) = ⊤) : durations A ω k = 0 := by
  rw [durations, h, WithTop.untopD_top, Nat.zero_sub]

/-- The disjoint hit with index `k + 1` takes place at time `t` exactly when the previous one takes
place at some earlier time `s`, the path is in `A` away from `ω s` at time `t`, and it is not so
between `s` and `t`. -/
theorem disjointHits_succ_eq_natCast_iff :
    disjointHits A ω (k + 1) = t ↔ ∃ s < t, disjointHits A ω k = s ∧ ω t ∈ A ∧ ω t ≠ ω s ∧
      ∀ r ∈ Ioo s t, ω r ∈ A → ω r = ω s := by
  rcases eq_or_ne (disjointHits A ω k) ⊤ with h | h
  · simp [disjointHits_succ_of_eq_top h, h]
  · obtain ⟨s, hs⟩ := WithTop.exists_eq_natCast h
    rw [disjointHits_succ_of_eq hs, hittingAfter_eq_natCast_iff, hs]
    simp only [mem_sdiff, mem_singleton_iff, Nat.cast_inj, mem_Ico, mem_Ioo]
    grind

/-- The skeleton point at an existing disjoint hit is in `A`. -/
theorem skeleton_mem (h : disjointHits A ω k ≠ ⊤) : skeleton A ω k ∈ A := by
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast h
  rw [skeleton_of_eq ht]
  cases k with
  | zero =>
    rw [disjointHits_zero] at ht
    exact (hittingAfter_eq_natCast_iff.1 ht).2.1
  | succ k =>
    obtain ⟨_, _, _, htA, _⟩ := disjointHits_succ_eq_natCast_iff.1 ht
    exact htA

/-- At the time of a finite disjoint hit of `A`, the path is in `A`. -/
theorem mem_of_disjointHits_eq_natCast (h : disjointHits A ω k = t) : ω t ∈ A :=
  skeleton_of_eq h ▸ skeleton_mem (h ▸ WithTop.natCast_ne_top t)

/-! ### The hits increase -/

/-- A finite disjoint hit is strictly before the next one. -/
theorem disjointHits_lt_succ (h : disjointHits A ω k ≠ ⊤) :
    disjointHits A ω k < disjointHits A ω (k + 1) := by
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast h
  rw [disjointHits_succ_of_eq ht, ht, Nat.cast_withTop]
  exact (WithTop.coe_lt_coe.2 t.lt_succ_self).trans_le (start_le_hittingAfter _ _ _)

/-- The successive disjoint hits are nondecreasing. -/
theorem monotone_disjointHits (A : Set S) (ω : ℕ → S) : Monotone (disjointHits A ω) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases h : disjointHits A ω k = ⊤
  · rw [disjointHits_succ_of_eq_top h]
    exact le_top
  · exact (disjointHits_lt_succ h).le

/-- The disjoint hit with index `k` does not take place before time `k`. -/
theorem natCast_le_disjointHits (A : Set S) (ω : ℕ → S) (k : ℕ) :
    (k : WithTop ℕ) ≤ disjointHits A ω k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : disjointHits A ω k = ⊤
    · rw [disjointHits_succ_of_eq_top h]
      exact le_top
    · have hlt := ih.trans_lt (disjointHits_lt_succ h)
      by_cases hk : disjointHits A ω (k + 1) = ⊤
      · exact hk ▸ le_top
      · obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast hk
        rw [ht, Nat.cast_lt] at hlt
        rw [ht, Nat.cast_le]
        exact Nat.succ_le_of_lt hlt

/-- Every time from the first hit of `A` on lies between two successive disjoint hits. -/
theorem exists_disjointHits_le_and_lt (h : hittingAfter ω A 0 ≤ t) :
    ∃ k, disjointHits A ω k ≤ t ∧ t < disjointHits A ω (k + 1) := by
  have hex : ∃ k, (t : WithTop ℕ) < disjointHits A ω k :=
    ⟨t + 1, (Nat.cast_lt.2 t.lt_succ_self).trans_le (natCast_le_disjointHits A ω (t + 1))⟩
  simpa only [not_lt] using Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k ↦ (t : WithTop ℕ) < disjointHits A ω k)
    (by rw [disjointHits_zero]; exact h.not_gt) hex

/-- If, for each point `y`, a path is infinitely often in `A` away from `y`, then it has every
disjoint hit of `A`. -/
theorem disjointHits_ne_top (hω : ∀ y, {t | ω t ∈ A \ {y}}.Infinite) (k : ℕ) :
    disjointHits A ω k ≠ ⊤ := by
  induction k with
  | zero =>
    obtain ⟨t, ht⟩ := (hω (ω 0)).nonempty
    rw [disjointHits_zero]
    exact fun h ↦ hittingAfter_eq_top_iff.1 h t t.zero_le ht.1
  | succ k ih =>
    obtain ⟨s, hs⟩ := WithTop.exists_eq_natCast ih
    obtain ⟨t, ht, hst⟩ := (hω (ω s)).exists_gt s
    rw [disjointHits_succ_of_eq hs]
    exact fun h ↦ hittingAfter_eq_top_iff.1 h t hst ht

/-- A path that is infinitely often at each of two different points of `A` has every disjoint hit
of `A`. -/
theorem disjointHits_ne_top_of_infinite {a b : S} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hωa : {t | ω t = a}.Infinite) (hωb : {t | ω t = b}.Infinite) (k : ℕ) :
    disjointHits A ω k ≠ ⊤ := by
  refine disjointHits_ne_top (fun y ↦ ?_) k
  -- One of the points `a` and `b` is not `y`.
  by_cases hay : a = y
  · refine hωb.mono fun t ht ↦ ?_
    obtain rfl : ω t = b := ht
    exact ⟨hb, fun hby ↦ hab (hay.trans hby.symm)⟩
  · refine hωa.mono fun t ht ↦ ?_
    obtain rfl : ω t = a := ht
    exact ⟨ha, hay⟩

/-! ### Restarting the path at a disjoint hit -/

/-- **Restarting at a disjoint hit.** If the disjoint hit `k` is at the finite time `t`, then the
disjoint hit `k + j` is the disjoint hit `j` of the path seen from time `t`, delayed by `t`. Both
sides are `⊤` when it does not exist. -/
theorem disjointHits_add (h : disjointHits A ω k = t) (j : ℕ) :
    disjointHits A ω (k + j) = disjointHits A ((shift S)^[t] ω) j + t := by
  induction j with
  | zero =>
    have htA := mem_of_disjointHits_eq_natCast h
    rw [add_zero, h, disjointHits_zero_of_mem (by simpa using htA), Nat.cast_zero, zero_add]
  | succ j ih =>
    by_cases hj : disjointHits A ((shift S)^[t] ω) j = ⊤
    · rw [← add_assoc, disjointHits_succ_of_eq_top hj,
        disjointHits_succ_of_eq_top (by rw [ih, hj, WithTop.top_add]), WithTop.top_add]
    · obtain ⟨r, hr⟩ := WithTop.exists_eq_natCast hj
      rw [hr, ← Nat.cast_add] at ih
      rw [← add_assoc, disjointHits_succ_of_eq ih, disjointHits_succ_of_eq hr,
        shift_iterate_apply, add_right_comm, hittingAfter_coord_add]

/-- If a path is in `A` at time `t`, which need not be a disjoint hit, then the disjoint hit `σ₁` of
the path seen from time `t`, delayed by `t`, is the first time after `t` at which the path is in `A`
away from `ω t`. -/
theorem disjointHits_one_shift_iterate_add_eq_hittingAfter (ht : ω t ∈ A) :
    disjointHits A ((shift S)^[t] ω) 1 + t = hittingAfter ω (A \ {ω t}) (t + 1) := by
  rw [disjointHits_succ_of_eq (disjointHits_zero_of_mem (by simpa using ht)),
    shift_iterate_apply, zero_add, zero_add, add_comm t 1, hittingAfter_coord_add]

/-- The durations of the path seen from the disjoint hit `k` are the durations of the path from the
index `k` on. -/
theorem durations_add (h : disjointHits A ω k = t) (j : ℕ) :
    durations A ω (k + j) = durations A ((shift S)^[t] ω) j := by
  by_cases hj : disjointHits A ((shift S)^[t] ω) (j + 1) = ⊤
  · rw [durations_of_eq_top hj,
      durations_of_eq_top (by rw [add_assoc, disjointHits_add h, hj, WithTop.top_add])]
  · obtain ⟨r, hr⟩ := WithTop.exists_eq_natCast hj
    obtain ⟨s, -, hs, -⟩ := disjointHits_succ_eq_natCast_iff.1 hr
    rw [durations_of_eq hs hr, durations_of_eq (s := s + t) (t := r + t)
      (by rw [disjointHits_add h, hs, Nat.cast_add])
      (by rw [add_assoc, disjointHits_add h, hr, Nat.cast_add]), Nat.add_sub_add_right]

/-- The skeleton of the path seen from the disjoint hit `k` is the skeleton of the path from the
index `k` on, as long as the hits exist. -/
theorem skeleton_add (h : disjointHits A ω k = t) {j : ℕ} (hj : disjointHits A ω (k + j) ≠ ⊤) :
    skeleton A ω (k + j) = skeleton A ((shift S)^[t] ω) j := by
  rw [disjointHits_add h] at hj
  obtain ⟨r, hr⟩ := WithTop.exists_eq_natCast (WithTop.add_ne_top.1 hj).1
  rw [skeleton_of_eq hr, skeleton_of_eq (t := r + t) (by rw [disjointHits_add h, hr, Nat.cast_add]),
    shift_iterate_apply]

/-- **Iterated restarts at the next disjoint hit.** Restart a path at its disjoint hit `σ₁`. Doing
this `k + 1` times in a row gives the path seen from `σ_(k+1)`, if this hit exists, wherever the
path starts. -/
theorem iterate_succ_stoppedValue_shift_disjointHits (h : disjointHits A ω (k + 1) = t) :
    (MeasureTheory.stoppedValue (fun n ↦ (shift S)^[n]) fun ω ↦ disjointHits A ω 1)^[k + 1] ω =
      (shift S)^[t] ω := by
  induction k generalizing t with
  | zero => exact MeasureTheory.stoppedValue_of_eq_natCast (τ := fun ω ↦ disjointHits A ω 1) h
  | succ k ih =>
    obtain ⟨s, hst, hs, -⟩ := disjointHits_succ_eq_natCast_iff.1 h
    have h1 : disjointHits A ((shift S)^[s] ω) 1 = (t - s : ℕ) := by
      have := disjointHits_add hs 1
      rw [h] at this
      obtain ⟨r, hr⟩ := WithTop.exists_eq_natCast
        (WithTop.add_ne_top.1 (this ▸ WithTop.natCast_ne_top t)).1
      rw [hr, ← Nat.cast_add, Nat.cast_inj] at this
      rw [hr, this, Nat.add_sub_cancel]
    rw [iterate_succ_apply', ih hs,
      MeasureTheory.stoppedValue_of_eq_natCast (τ := fun ω ↦ disjointHits A ω 1) h1,
      ← iterate_add_apply, Nat.sub_add_cancel hst.le]

/-- For a path that starts in `A`, restart the path at its disjoint hit `σ₁`. Doing this `k` times
in a row gives the path seen from `σ_k`, if this hit exists. -/
theorem iterate_stoppedValue_shift_disjointHits (h0 : ω 0 ∈ A) (h : disjointHits A ω k = t) :
    (MeasureTheory.stoppedValue (fun n ↦ (shift S)^[n]) fun ω ↦ disjointHits A ω 1)^[k] ω =
      (shift S)^[t] ω := by
  cases k with
  | zero =>
    obtain rfl : 0 = t := Nat.cast_injective ((disjointHits_zero_of_mem h0).symm.trans h)
    rfl
  | succ k => exact iterate_succ_stoppedValue_shift_disjointHits h

/-- For a path that starts in `A`, the disjoint hit `k` exists if each of the first `k` iterated
restarts at the next disjoint hit has a next disjoint hit. -/
theorem disjointHits_ne_top_of_iterate (h0 : ω 0 ∈ A)
    (h : ∀ j < k, disjointHits A ((MeasureTheory.stoppedValue (fun n ↦ (shift S)^[n])
      fun ω ↦ disjointHits A ω 1)^[j] ω) 1 ≠ ⊤) : disjointHits A ω k ≠ ⊤ := by
  induction k with
  | zero => exact disjointHits_zero_of_mem h0 ▸ WithTop.natCast_ne_top 0
  | succ k ih =>
    obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast (ih fun j hj ↦ h j (hj.trans k.lt_succ_self))
    have hk := h k k.lt_succ_self
    rw [iterate_stoppedValue_shift_disjointHits h0 ht] at hk
    rw [disjointHits_add ht]
    exact WithTop.add_ne_top.2 ⟨hk, WithTop.natCast_ne_top t⟩

/-- For a path that starts in `A`, the skeleton point at an existing disjoint hit `σ_k` is the
starting point of the path restarted `k` times at its next disjoint hit. -/
theorem skeleton_eq_iterate_stoppedValue (h0 : ω 0 ∈ A) (h : disjointHits A ω k ≠ ⊤) :
    skeleton A ω k = (MeasureTheory.stoppedValue (fun n ↦ (shift S)^[n])
      fun ω ↦ disjointHits A ω 1)^[k] ω 0 := by
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast h
  rw [iterate_stoppedValue_shift_disjointHits h0 ht, skeleton_of_eq ht, shift_iterate_apply,
    zero_add]

/-! ### The skeleton -/

/-- Consecutive points of the skeleton are different, as long as the hits exist. -/
theorem skeleton_succ_ne (h : disjointHits A ω (k + 1) ≠ ⊤) :
    skeleton A ω (k + 1) ≠ skeleton A ω k := by
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast h
  obtain ⟨s, _, hs, _, hne, _⟩ := disjointHits_succ_eq_natCast_iff.1 ht
  rwa [skeleton_of_eq ht, skeleton_of_eq hs]

/-- **Between two disjoint hits the path meets `A` only at the last skeleton point.** If
`σ_k ≤ t < σ_(k+1)` and `ω t ∈ A`, then `ω t` is the skeleton point `ω σ_k`. -/
theorem apply_eq_skeleton (hk : disjointHits A ω k ≤ t) (hk' : t < disjointHits A ω (k + 1))
    (htA : ω t ∈ A) : ω t = skeleton A ω k := by
  obtain ⟨s, hs⟩ := WithTop.exists_eq_natCast (ne_top_of_le_ne_top (WithTop.natCast_ne_top t) hk)
  rw [skeleton_of_eq hs]
  rcases (Nat.cast_le.1 (hs ▸ hk)).eq_or_lt with rfl | hst
  · rfl
  · rw [disjointHits_succ_of_eq hs, Nat.cast_withTop] at hk'
    by_contra hne
    exact notMem_of_lt_hittingAfter hst hk' ⟨htA, hne⟩

/-- The disjoint hit `σ₁` is missing exactly when the path visits at most one point of `A`. -/
theorem disjointHits_one_eq_top_iff :
    disjointHits A ω 1 = ⊤ ↔ (A ∩ range ω).Subsingleton := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · suffices ∀ r, ω r ∈ A → ω r = skeleton A ω 0 by
      rintro _ ⟨hr, r, rfl⟩ _ ⟨hs, s, rfl⟩
      exact (this r hr).trans (this s hs).symm
    refine fun r hr ↦ apply_eq_skeleton ?_ (h ▸ WithTop.natCast_lt_top r) hr
    rw [disjointHits_zero]
    exact hittingAfter_le_natCast_iff.2 ⟨r, ⟨r.zero_le, le_rfl⟩, hr⟩
  · by_contra h1
    have h0 := ne_top_of_le_ne_top h1 (monotone_disjointHits A ω zero_le_one)
    obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast h1
    obtain ⟨s, hs⟩ := WithTop.exists_eq_natCast h0
    refine skeleton_succ_ne h1 (h ⟨skeleton_mem h1, t, (skeleton_of_eq ht).symm⟩
      ⟨skeleton_mem h0, s, (skeleton_of_eq hs).symm⟩)

/-- If a path has no disjoint hit `σ₁`, then neither does the path seen from any time `t`. -/
theorem disjointHits_one_shift_iterate_eq_top (h : disjointHits A ω 1 = ⊤) (t : ℕ) :
    disjointHits A ((shift S)^[t] ω) 1 = ⊤ := by
  rw [disjointHits_one_eq_top_iff] at h ⊢
  refine h.anti (inter_subset_inter_right A ?_)
  rintro _ ⟨r, rfl⟩
  exact shift_iterate_apply t r ω ▸ mem_range_self _

/-- The path restarted `k` times at its next disjoint hit has no next disjoint hit exactly when the
path has no disjoint hit `σ_(k+1)`, wherever the path starts. -/
theorem disjointHits_one_iterate_stoppedValue_eq_top_iff :
    disjointHits A ((MeasureTheory.stoppedValue (fun n ↦ (shift S)^[n])
      fun ω ↦ disjointHits A ω 1)^[k] ω) 1 = ⊤ ↔ disjointHits A ω (k + 1) = ⊤ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : disjointHits A ω (k + 1) = ⊤
    · rw [iterate_succ_apply', MeasureTheory.stoppedValue]
      exact iff_of_true (disjointHits_one_shift_iterate_eq_top (ih.2 hk) _)
        (disjointHits_succ_of_eq_top hk)
    · obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast hk
      rw [iterate_succ_stoppedValue_shift_disjointHits ht, disjointHits_add ht, Nat.cast_withTop,
        WithTop.add_coe_eq_top_iff]

/-- For a path that starts in `A`, the duration `σ_(k+1) - σ_k` is the time of the next disjoint hit
of the path restarted `k` times at its next disjoint hit. Both sides are `0` when
`σ_(k+1) = ⊤`. -/
theorem durations_eq_iterate_stoppedValue (h0 : ω 0 ∈ A) (k : ℕ) :
    durations A ω k = (disjointHits A ((MeasureTheory.stoppedValue (fun n ↦ (shift S)^[n])
      fun ω ↦ disjointHits A ω 1)^[k] ω) 1).untopD 0 := by
  by_cases h : disjointHits A ω k = ⊤
  · have h1 := disjointHits_succ_of_eq_top h
    rw [durations_of_eq_top h1, disjointHits_one_iterate_stoppedValue_eq_top_iff.2 h1,
      WithTop.untopD_top]
  · obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast h
    have h0t : disjointHits A ((shift S)^[t] ω) 0 = (0 : ℕ) :=
      disjointHits_zero_of_mem (by simpa using mem_of_disjointHits_eq_natCast ht)
    rw [iterate_stoppedValue_shift_disjointHits h0 ht, ← add_zero k, durations_add ht, durations,
      h0t, Nat.cast_withTop, WithTop.untopD_coe, Nat.sub_zero]

/-- **First hits of a subset, read off the skeleton.** For `B ⊆ A`, if `N` is the first index at
which the skeleton is in `B`, then the path is in `B` for the first time at the disjoint hit
`σ_N`. -/
theorem hittingAfter_eq_disjointHits (hBA : B ⊆ A) {N : ℕ}
    (hN : hittingAfter (skeleton A ω) B 0 = N) :
    hittingAfter ω B 0 = disjointHits A ω N := by
  obtain ⟨-, hNB, hmin⟩ := hittingAfter_eq_natCast_iff.1 hN
  by_cases h0 : ω 0 ∈ B
  · -- The path starts in `B`, so its first disjoint hit of `A` is at time `0`.
    have hσ := disjointHits_zero_of_mem (hBA h0)
    obtain rfl : N = 0 := by
      by_contra hne
      exact hmin 0 ⟨le_rfl, Nat.pos_of_ne_zero hne⟩ (by rwa [skeleton_of_eq hσ])
    rw [hσ, Nat.cast_withTop]
    exact hittingAfter_eq_start h0
  -- Otherwise the default value `ω 0` of the skeleton is not in `B`, so `σ_N` is finite.
  have hfin : disjointHits A ω N ≠ ⊤ := fun h ↦ h0 (skeleton_of_eq_top h ▸ hNB)
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast hfin
  rw [ht, hittingAfter_eq_natCast_iff]
  refine ⟨t.zero_le, skeleton_of_eq ht ▸ hNB, fun s hs hsB ↦ ?_⟩
  obtain ⟨k, hk, hk'⟩ := exists_disjointHits_le_and_lt
    (hittingAfter_le_natCast_iff.2 ⟨s, ⟨s.zero_le, le_rfl⟩, hBA hsB⟩)
  have hkN : k < N := by
    by_contra! hNk
    exact ((ht ▸ monotone_disjointHits A ω hNk).trans hk).not_gt (Nat.cast_lt.2 hs.2)
  exact hmin k ⟨k.zero_le, hkN⟩ (apply_eq_skeleton hk hk' (hBA hsB) ▸ hsB)

/-- For `B ⊆ A`, the path never enters `B` exactly when its skeleton on `A` never does. -/
theorem hittingAfter_skeleton_eq_top_iff (hBA : B ⊆ A) :
    hittingAfter (skeleton A ω) B 0 = ⊤ ↔ hittingAfter ω B 0 = ⊤ := by
  simp only [hittingAfter_eq_top_iff, Nat.zero_le, true_imp_iff]
  refine ⟨fun h t htB ↦ ?_, fun h k ↦ h _⟩
  obtain ⟨k, hk, hk'⟩ := exists_disjointHits_le_and_lt
    (hittingAfter_le_natCast_iff.2 ⟨t, ⟨t.zero_le, le_rfl⟩, hBA htB⟩)
  exact h k (apply_eq_skeleton hk hk' (hBA htB) ▸ htB)

/-! ### The durations -/

/-- An existing disjoint hit is the previous one plus the duration between them. -/
theorem disjointHits_add_durations (h : disjointHits A ω (k + 1) ≠ ⊤) :
    disjointHits A ω k + durations A ω k = disjointHits A ω (k + 1) := by
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast h
  obtain ⟨s, hst, hs, -⟩ := disjointHits_succ_eq_natCast_iff.1 ht
  rw [durations_of_eq hs ht, hs, ht, ← Nat.cast_add, Nat.add_sub_cancel' hst.le]

/-- A duration is positive exactly when the disjoint hit that ends it exists. -/
@[simp]
theorem durations_pos_iff : 0 < durations A ω k ↔ disjointHits A ω (k + 1) ≠ ⊤ := by
  refine ⟨fun h htop ↦ h.ne' (durations_of_eq_top htop), fun h ↦ ?_⟩
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast h
  obtain ⟨s, hst, hs, -⟩ := disjointHits_succ_eq_natCast_iff.1 ht
  rw [durations_of_eq hs ht]
  exact Nat.sub_pos_of_lt hst

/-- **Durations telescope.** An existing disjoint hit is an earlier one plus the durations in
between. -/
theorem disjointHits_add_sum_Ico_durations {M N : ℕ} (hMN : M ≤ N) (h : disjointHits A ω N ≠ ⊤) :
    disjointHits A ω M + (∑ j ∈ Finset.Ico M N, durations A ω j : ℕ) = disjointHits A ω N := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [← disjointHits_add_durations h, Finset.sum_Ico_succ_top hMN, Nat.cast_add, ← add_assoc,
      ih (ne_top_of_le_ne_top h (monotone_disjointHits A ω N.le_succ))]

/-- An existing disjoint hit is the first one plus the durations in between. -/
theorem disjointHits_eq_add_sum_durations (h : disjointHits A ω k ≠ ⊤) :
    disjointHits A ω k = hittingAfter ω A 0 + (∑ j ∈ Finset.range k, durations A ω j : ℕ) := by
  rw [← disjointHits_zero, Finset.range_eq_Ico, disjointHits_add_sum_Ico_durations k.zero_le h]

/-! ### Nested sets

For `B ⊆ A`, the disjoint hits of `B` are found among those of `A`: they are the hits `σ_(S_j)` of
`A`, where `S` are the disjoint hits of `B` by the skeleton on `A`. -/

/-- If the path is in `B ⊆ A` away from the skeleton point `ω σ_M`, at a time after `σ_M`, then it
is there at a later point of the skeleton, reached at most at that time. -/
private theorem exists_lt_and_disjointHits_le_and_skeleton_eq (hBA : B ⊆ A) {M : ℕ}
    (hM : disjointHits A ω M ≤ t) (htB : ω t ∈ B) (hne : ω t ≠ skeleton A ω M) :
    ∃ i, M < i ∧ disjointHits A ω i ≤ t ∧ skeleton A ω i = ω t := by
  obtain ⟨i, hi, hi'⟩ := exists_disjointHits_le_and_lt
    (((disjointHits_zero A ω).symm.trans_le (monotone_disjointHits A ω M.zero_le)).trans hM)
  have hit := apply_eq_skeleton hi hi' (hBA htB)
  have hMi : M ≤ i := by
    by_contra! h
    exact ((monotone_disjointHits A ω h).trans hM).not_gt hi'
  exact ⟨i, hMi.lt_of_ne fun h ↦ hne (h ▸ hit), hi, hit.symm⟩

/-- **Disjoint hits of a subset, read off the skeleton.** For `B ⊆ A`, if the skeleton on `A` makes
its disjoint hit `k` of `B` at the index `N`, then the path makes its disjoint hit `k` of `B` at the
disjoint hit `N` of `A`; both are missing if one of them is. -/
theorem disjointHits_eq_disjointHits_of_skeleton (hBA : B ⊆ A) {N : ℕ}
    (hN : disjointHits B (skeleton A ω) k = N) : disjointHits B ω k = disjointHits A ω N := by
  induction k generalizing N with
  | zero => exact hittingAfter_eq_disjointHits hBA hN
  | succ k ih =>
    obtain ⟨M, hMN, hM, hNB, hne, hmin⟩ := disjointHits_succ_eq_natCast_iff.1 hN
    have hB := ih hM
    -- The hit `M` of `A` exists: after a missing hit the skeleton does not move.
    have hMfin : disjointHits A ω M ≠ ⊤ := fun h ↦ hne <| by
      rw [skeleton_of_eq_top h,
        skeleton_of_eq_top (top_le_iff.1 (h ▸ monotone_disjointHits A ω hMN.le))]
    obtain ⟨s, hs⟩ := WithTop.exists_eq_natCast hMfin
    -- Before the hit `N` of `A` the path is not in `B` away from `ω s`.
    have hbefore (r : ℕ) (hsr : s < r) (hrN : r < disjointHits A ω N) (hrB : ω r ∈ B) :
        ω r = ω s := by
      by_contra hrs
      obtain ⟨i, hMi, hir, hiω⟩ := exists_lt_and_disjointHits_le_and_skeleton_eq hBA
        (hs ▸ Nat.cast_le.2 hsr.le) hrB (by rwa [skeleton_of_eq hs])
      have hiN : i < N := by
        by_contra! h
        exact ((monotone_disjointHits A ω h).trans hir).not_gt hrN
      exact hrs (by rw [← hiω, hmin i ⟨hMi, hiN⟩ (hiω ▸ hrB), skeleton_of_eq hs])
    by_cases hNfin : disjointHits A ω N = ⊤
    · rw [hNfin, disjointHits_succ_of_eq (hB.trans hs), hittingAfter_eq_top_iff]
      exact fun r hr hrB ↦ hrB.2 (hbefore r hr (hNfin ▸ WithTop.natCast_lt_top r) hrB.1)
    · obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast hNfin
      rw [skeleton_of_eq ht] at hNB hne
      rw [skeleton_of_eq hs] at hne
      rw [ht, disjointHits_succ_eq_natCast_iff]
      refine ⟨s, ?_, hB.trans hs, hNB, hne, fun r hr ↦
        hbefore r hr.1 (ht ▸ Nat.cast_lt.2 hr.2)⟩
      rw [← Nat.cast_lt (α := WithTop ℕ), ← hs, ← ht]
      exact (disjointHits_lt_succ hMfin).trans_le (monotone_disjointHits A ω hMN)

/-- For `B ⊆ A`, if the skeleton on `A` has no disjoint hit `k` of `B`, then neither has the path.
The converse fails: a skeleton with missing points reads `ω 0` there, which may be in `B`. -/
theorem disjointHits_eq_top_of_skeleton (hBA : B ⊆ A)
    (h : disjointHits B (skeleton A ω) k = ⊤) : disjointHits B ω k = ⊤ := by
  induction k with
  | zero => exact (hittingAfter_skeleton_eq_top_iff hBA).1 h
  | succ k ih =>
    by_cases hk : disjointHits B (skeleton A ω) k = ⊤
    · exact disjointHits_succ_of_eq_top (ih hk)
    obtain ⟨M, hM⟩ := WithTop.exists_eq_natCast hk
    have hB := disjointHits_eq_disjointHits_of_skeleton hBA hM
    by_cases hMfin : disjointHits A ω M = ⊤
    · exact disjointHits_succ_of_eq_top (hB.trans hMfin)
    obtain ⟨s, hs⟩ := WithTop.exists_eq_natCast hMfin
    rw [disjointHits_succ_of_eq hM, hittingAfter_eq_top_iff] at h
    rw [disjointHits_succ_of_eq (hB.trans hs), hittingAfter_eq_top_iff]
    intro r hr hrB
    obtain ⟨i, hMi, -, hiω⟩ := exists_lt_and_disjointHits_le_and_skeleton_eq hBA
      (hs ▸ Nat.cast_le.2 (Nat.le_of_succ_le hr)) hrB.1 (by rw [skeleton_of_eq hs]; exact hrB.2)
    exact h i hMi ⟨hiω ▸ hrB.1, by rw [hiω, skeleton_of_eq hs]; exact hrB.2⟩

/-- If the skeleton on `A` makes its disjoint hit `k` of `B` at the index `N`, then the time of the
disjoint hit `k` of `B` by the path is at most that of the disjoint hit `N` of `A`. The bound may be
`⊤`, and then says nothing; if the hit `N` of `A` exists, then so does the hit `k` of `B`. Here `B`
need not be a subset of `A`; if it is, the two times agree, by
`disjointHits_eq_disjointHits_of_skeleton`. -/
theorem disjointHits_le_disjointHits_of_skeleton {N : ℕ}
    (hN : disjointHits B (skeleton A ω) k = N) : disjointHits B ω k ≤ disjointHits A ω N := by
  by_cases hNfin : disjointHits A ω N = ⊤
  · exact hNfin ▸ le_top
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast hNfin
  have hNB := skeleton_mem (hN ▸ WithTop.natCast_ne_top N)
  rw [skeleton_of_eq hN, skeleton_of_eq ht] at hNB
  rw [ht]
  induction k generalizing N t with
  | zero => exact hittingAfter_le_natCast_iff.2 ⟨t, ⟨t.zero_le, le_rfl⟩, hNB⟩
  | succ k ih =>
    obtain ⟨M, hMN, hM, -, hne, -⟩ := disjointHits_succ_eq_natCast_iff.1 hN
    have hle := ht ▸ monotone_disjointHits A ω hMN.le
    have hMfin := ne_top_of_le_ne_top (WithTop.natCast_ne_top t) hle
    obtain ⟨s, hs⟩ := WithTop.exists_eq_natCast hMfin
    have hMB := skeleton_mem (hM ▸ WithTop.natCast_ne_top M)
    rw [skeleton_of_eq hM, skeleton_of_eq hs] at hMB
    rw [skeleton_of_eq ht, skeleton_of_eq hs] at hne
    have hst : s < t := by
      rw [← Nat.cast_lt (α := WithTop ℕ), ← hs, ← ht]
      exact (disjointHits_lt_succ hMfin).trans_le (monotone_disjointHits A ω hMN)
    have hk := ih hM hMfin s hs hMB
    obtain ⟨r, hr⟩ := WithTop.exists_eq_natCast (ne_top_of_le_ne_top (WithTop.natCast_ne_top s) hk)
    have hrs : r ≤ s := Nat.cast_le.1 (hr ▸ hk)
    rw [disjointHits_succ_of_eq hr, hittingAfter_le_natCast_iff]
    -- The path is in `B` at the times `s < t`, at different points, so one of them is not `ω r`.
    by_cases hsr : ω s = ω r
    · exact ⟨t, ⟨hrs.trans_lt hst, le_rfl⟩, hNB, fun h ↦ hne (h.trans hsr.symm)⟩
    · exact ⟨s, ⟨hrs.lt_of_ne fun h ↦ hsr (h ▸ rfl), hst.le⟩, hMB, hsr⟩

/-- If the skeleton on `A` has a disjoint hit `k + 1` of `B`, then the path has a disjoint hit `k`
of `B`. The index drops by one because a skeleton with missing points reads `ω 0` there, which can
make up one further hit. -/
theorem disjointHits_ne_top_of_skeleton_succ
    (h : disjointHits B (skeleton A ω) (k + 1) ≠ ⊤) : disjointHits B ω k ≠ ⊤ := by
  obtain ⟨N, hN⟩ := WithTop.exists_eq_natCast h
  obtain ⟨M, hMN, hM, -, hne, -⟩ := disjointHits_succ_eq_natCast_iff.1 hN
  refine ne_top_of_le_ne_top (fun htop ↦ hne ?_) (disjointHits_le_disjointHits_of_skeleton hM)
  rw [skeleton_of_eq_top htop,
    skeleton_of_eq_top (top_le_iff.1 (htop ▸ monotone_disjointHits A ω hMN.le))]

/-- For `B ⊆ A`, watching the skeleton on `A` at its disjoint hits of `B` gives the skeleton of the
path on `B`, as long as these hits exist. They do if the path has the hits of `B`, by
`disjointHits_eq_top_of_skeleton`. -/
theorem skeleton_skeleton (hBA : B ⊆ A) (h : disjointHits B (skeleton A ω) k ≠ ⊤) :
    skeleton B (skeleton A ω) k = skeleton B ω k := by
  obtain ⟨N, hN⟩ := WithTop.exists_eq_natCast h
  rw [skeleton_of_eq hN, skeleton, skeleton, disjointHits_eq_disjointHits_of_skeleton hBA hN]

/-- For `B ⊆ A`, the duration between two disjoint hits of `B` is the sum of the durations between
the disjoint hits of `A` from the one to the other: the sum over the indices between two disjoint
hits of `B` by the skeleton on `A`. -/
theorem durations_eq_sum_Ico (hBA : B ⊆ A) (h : disjointHits B ω (k + 1) ≠ ⊤) :
    durations B ω k = ∑ i ∈ Finset.Ico ((disjointHits B (skeleton A ω) k).untopD 0)
      ((disjointHits B (skeleton A ω) (k + 1)).untopD 0), durations A ω i := by
  obtain ⟨N, hN⟩ := WithTop.exists_eq_natCast (mt (disjointHits_eq_top_of_skeleton hBA) h)
  obtain ⟨M, hMN, hM, -⟩ := disjointHits_succ_eq_natCast_iff.1 hN
  have hσN := disjointHits_eq_disjointHits_of_skeleton hBA hN
  have hσM := disjointHits_eq_disjointHits_of_skeleton hBA hM
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast (hσN ▸ h)
  obtain ⟨s, hs⟩ := WithTop.exists_eq_natCast
    (ne_top_of_le_ne_top (hσN ▸ h) (monotone_disjointHits A ω hMN.le))
  have hsum := disjointHits_add_sum_Ico_durations hMN.le (hσN ▸ h)
  rw [hs, ht, ← Nat.cast_add, Nat.cast_inj] at hsum
  rw [durations_of_eq (hσM.trans hs) (hσN.trans ht), hM, hN]
  simp only [Nat.cast_withTop, WithTop.untopD_coe]
  omega

/-! ### Injective images of a path

The disjoint hits of a set `A` compare only points of `A`. So for the image of a path under a map
`f`, it is enough that `f` is injective on the preimage of `A`. -/

section InjOn

variable {T : Type*} {f : S → T} {A : Set T}

/-- The disjoint hits of `A` by the image of a path under a map that is injective on the preimage of
`A` are the disjoint hits of that preimage by the path. -/
theorem _root_.Set.InjOn.disjointHits_comp (hf : InjOn f (f ⁻¹' A)) (ω : ℕ → S) :
    disjointHits A (f ∘ ω) = disjointHits (f ⁻¹' A) ω := by
  funext k
  induction k with
  | zero => rw [disjointHits_zero, disjointHits_zero, hittingAfter_comp]
  | succ k ih =>
    by_cases h : disjointHits (f ⁻¹' A) ω k = ⊤
    · rw [disjointHits_succ_of_eq_top h, disjointHits_succ_of_eq_top (ih.trans h)]
    · obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast h
      have htA : ω t ∈ f ⁻¹' A := skeleton_of_eq ht ▸ skeleton_mem h
      have hset : f ⁻¹' (A \ {f (ω t)}) = f ⁻¹' A \ {ω t} :=
        ext fun _ ↦ and_congr_right fun hx ↦ hf.ne_iff hx htA
      rw [disjointHits_succ_of_eq ht, disjointHits_succ_of_eq (ih.trans ht), hittingAfter_comp,
        comp_apply, hset]

/-- The skeleton on `A` of the image of a path under a map that is injective on the preimage of `A`
is the image of the skeleton on that preimage. -/
theorem _root_.Set.InjOn.skeleton_comp (hf : InjOn f (f ⁻¹' A)) (ω : ℕ → S) :
    skeleton A (f ∘ ω) = f ∘ skeleton (f ⁻¹' A) ω := by
  funext k
  rw [comp_apply, skeleton, skeleton, hf.disjointHits_comp, comp_apply]

/-- The durations on `A` of the image of a path under a map that is injective on the preimage of `A`
are the durations of the path on that preimage. -/
theorem _root_.Set.InjOn.durations_comp (hf : InjOn f (f ⁻¹' A)) (ω : ℕ → S) :
    durations A (f ∘ ω) = durations (f ⁻¹' A) ω := by
  funext k
  rw [durations, durations, hf.disjointHits_comp]

end InjOn

/-! ### Paths that stay in the set and move at every step -/

/-- A path that is always in `A` and moves to a different point at every step makes its successive
disjoint hits of `A` at the times `0, 1, 2, …`. -/
theorem disjointHits_eq_natCast (hA : ∀ k, ω k ∈ A) (hω : ∀ k, ω (k + 1) ≠ ω k) (k : ℕ) :
    disjointHits A ω k = k := by
  induction k with
  | zero =>
    rw [disjointHits_zero, Nat.cast_withTop]
    exact hittingAfter_eq_start (hA 0)
  | succ k ih =>
    rw [disjointHits_succ_of_eq ih, Nat.cast_withTop]
    exact hittingAfter_eq_start ⟨hA (k + 1), hω k⟩

/-- A path that is always in `A` and moves to a different point at every step is its own skeleton
on `A`. -/
theorem skeleton_eq_self (hA : ∀ k, ω k ∈ A) (hω : ∀ k, ω (k + 1) ≠ ω k) : skeleton A ω = ω :=
  funext fun k ↦ skeleton_of_eq (disjointHits_eq_natCast hA hω k)

/-- The durations on `A` of a path that is always in `A` and moves to a different point at every
step are all `1`. -/
theorem durations_eq_one (hA : ∀ k, ω k ∈ A) (hω : ∀ k, ω (k + 1) ≠ ω k) (k : ℕ) :
    durations A ω k = 1 := by
  rw [durations_of_eq (disjointHits_eq_natCast hA hω k) (disjointHits_eq_natCast hA hω (k + 1)),
    Nat.add_sub_cancel_left]

/-! ### Stopping times and measurability -/

section Measurability

open _root_.MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableEq S]

/-- **The successive disjoint hits are stopping times.** For a process adapted to a filtration and
a measurable set `A`, each of the successive disjoint hits of `A` is a stopping time. -/
theorem _root_.MeasureTheory.Adapted.isStoppingTime_disjointHits {f : Filtration ℕ mΩ}
    {X : ℕ → Ω → S} (hX : Adapted f X) (hA : MeasurableSet A) (k : ℕ) :
    IsStoppingTime f fun x ↦ disjointHits A (X · x) k := by
  induction k with
  | zero => simpa only [disjointHits_zero] using hX.isStoppingTime_hittingAfter hA
  | succ k ih =>
    refine isStoppingTime_of_measurableSet_eq fun t ↦ ?_
    -- The event is a countable combination of conditions on the path up to time `t`.
    have hset : {x | disjointHits A (X · x) (k + 1) = (t : WithTop ℕ)} =
        ⋃ s ∈ Iio t, {x | disjointHits A (X · x) k = (s : WithTop ℕ)} ∩
          (X t ⁻¹' A ∩ ({x | X t x = X s x}ᶜ ∩
            ⋂ r ∈ Ioo s t, (X r ⁻¹' A)ᶜ ∪ {x | X r x = X s x})) := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_compl_iff, mem_iInter,
        mem_union, exists_prop, mem_Iio, ← imp_iff_not_or]
      exact disjointHits_succ_eq_natCast_iff
    rw [← Nat.cast_withTop, hset]
    refine .biUnion (to_countable _) fun s hs ↦ ?_
    have hst : s ≤ t := (mem_Iio.1 hs).le
    exact (f.mono hst _ (ih.measurableSet_eq_natCast s)).inter <|
      (hX.measurable_le le_rfl hA).inter <|
        (measurableSet_eq_fun (hX.measurable_le le_rfl) (hX.measurable_le hst)).compl.inter <|
          .biInter (to_countable _) fun r hr ↦ (hX.measurable_le hr.2.le hA).compl.union
            (measurableSet_eq_fun (hX.measurable_le hr.2.le) (hX.measurable_le hst))

/-- The successive disjoint hits of a measurable set are measurable functions of the path. -/
theorem measurable_disjointHits (hA : MeasurableSet A) (k : ℕ) :
    Measurable fun ω : ℕ → S ↦ disjointHits A ω k :=
  (Filtration.adapted_piLE.isStoppingTime_disjointHits hA k).measurable'

/-- The skeleton on a measurable set is a measurable function of the path. -/
theorem measurable_skeleton (hA : MeasurableSet A) :
    Measurable fun ω : ℕ → S ↦ skeleton A ω := by
  refine .of_eval fun k ↦ ?_
  -- The skeleton point is the value of the path at the finite measurable time `(σ_k).untopD 0`.
  have hτ : Measurable fun ω : ℕ → S ↦ WithTop.some ((disjointHits A ω k).untopD 0) :=
    (measurable_of_countable fun s : WithTop ℕ ↦ WithTop.some (s.untopD 0)).comp
      (measurable_disjointHits hA k)
  have h := measurable_stoppedValue_of_countable (u := fun i (ω : ℕ → S) ↦ ω i)
    (fun i ↦ measurable_pi_apply i) hτ
  rwa [stoppedValue_coe] at h

/-- The durations between the disjoint hits of a measurable set are measurable functions of the
path. -/
theorem measurable_durations (hA : MeasurableSet A) :
    Measurable fun ω : ℕ → S ↦ durations A ω :=
  .of_eval fun k ↦
    (measurable_of_countable fun p : WithTop ℕ × WithTop ℕ ↦ p.1.untopD 0 - p.2.untopD 0).comp
      ((measurable_disjointHits hA (k + 1)).prodMk (measurable_disjointHits hA k))

/-- **The law of a disjoint hit, read off a product law.** If the joint law of the skeleton point
`ω σ_k` and the time `σ_k` is a product `Q.prod ρ` with `Q` a probability measure, then `σ_k` has
the law `ρ`. -/
theorem map_disjointHits_eq_of_map_prodMk_eq_prod {P : Measure (ℕ → S)} {Q : Measure S}
    [IsProbabilityMeasure Q] {ρ : Measure (WithTop ℕ)} (hA : MeasurableSet A)
    (h : P.map (fun ω ↦ (skeleton A ω k, disjointHits A ω k)) = Q.prod ρ) :
    P.map (fun ω ↦ disjointHits A ω k) = ρ := by
  rw [← Measure.snd_map_prodMk ((measurable_pi_apply k).comp (measurable_skeleton hA))
    (measurable_disjointHits hA k)]
  exact (congrArg Measure.snd h).trans Measure.snd_prod

/-- If the disjoint hit `σ_k` has a law `ρ` on `ℕ`, then `ρ` has no mass before time `k`. -/
theorem measure_singleton_eq_zero_of_map_disjointHits_eq {P : Measure (ℕ → S)} {ρ : Measure ℕ}
    (hA : MeasurableSet A) (h : P.map (fun ω ↦ disjointHits A ω k) = ρ.map WithTop.some)
    (ht : t < k) : ρ {t} = 0 := by
  rw [← Measure.map_natCast_singleton (R := WithTop ℕ), funext Nat.cast_withTop, ← h,
    Measure.map_apply (measurable_disjointHits hA k) (measurableSet_singleton _)]
  refine measure_mono_null (fun ω hω ↦ ?_) measure_empty
  rw [mem_preimage, mem_singleton_iff] at hω
  exact (natCast_le_disjointHits A ω k).not_gt (hω.trans_lt (Nat.cast_lt.2 ht))

end Measurability

end TauCeti.Probability
