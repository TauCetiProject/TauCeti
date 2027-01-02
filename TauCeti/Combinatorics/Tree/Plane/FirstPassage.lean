/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import TauCeti.Topology.Instances.CantorSpace
public import Mathlib.Dynamics.HittingTime
import Mathlib.Data.List.GetD
import TauCeti.Combinatorics.Tree.Plane.HeightFunction
import TauCeti.MeasureTheory.MeasurableSpace.Option
import TauCeti.Order.SuccPred.IntermediateValue
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# The first-passage word of an offspring sequence

Read an infinite sequence `x : ℕ → ℕ` as the numbers of children of the successive vertices of a
plane forest in depth-first order. Its Łukasiewicz walk `TauCeti.forestWalk x` has steps
`x i - 1 ≥ -1`, so it goes down one unit at a time, and the first `r` trees are complete at the
first time `τ` at which the walk equals `-r`. This file defines
`TauCeti.firstPassageWord r x`, the word `[x 0, …, x (τ - 1)]` read up to that time, and `none`
when the walk never reaches `-r`.

Reading a sequence up to its first passage at `-r` recognizes the words of forests of `r` trees:
the first-passage word of `x` is `w` exactly when `w` is a forest code for `r` and `x` starts with
`w` (`TauCeti.firstPassageWord_eq_some_iff`). So the event that the first-passage word is a given
forest code is a cylinder. For independent offspring numbers this gives the law of the depth-first
word of a Bienaymé–Galton–Watson forest.

## Main definitions

* `TauCeti.firstPassageWord r x`: the word of `x` up to the first passage of its walk at `-r`.

## Main statements

* `TauCeti.firstPassageWord_eq_some_iff` and `TauCeti.setOf_firstPassageWord_eq_some`: the
  first-passage words are the forest codes that `x` starts with.
* `TauCeti.firstPassageWord_eq_none_iff`: there is no first-passage word exactly when the walk
  never equals `-r`.
* `TauCeti.hittingAfter_forestWalk_eq_length`: the length of the first-passage word is the hitting
  time of `-r`.
* `TauCeti.natCast_le_hittingAfter_forestWalk_iff`: the walk has not hit `-r` before time `n`
  exactly when it is above `-r` before time `n`.
* `TauCeti.forall_lt_add_neg_lt_forestWalk_iff` and `TauCeti.hittingAfter_forestWalk_eq_add_iff`:
  after a time `k` that the walk reaches above `-r`, staying above `-r` and first passage at `-r`
  are read on the walk of the remaining sequence.
* `TauCeti.measurable_firstPassageWord`: the first-passage word is measurable.
* `TauCeti.firstPassageWord_eq_some_degrees`: a sequence that starts with the word of a forest of
  `r` trees has this word as its first-passage word at `-r`.
* `TauCeti.exists_lt_hittingAfter_le_forestHeight_iff` and
  `TauCeti.exists_le_forestHeight_of_forall_ne`: before the walk first equals `-r`, the heights of
  the visited vertices reach the largest height of the first `r` trees when these are finite, and
  are unbounded when the walk never equals `-r`.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), Proposition 1.1,
  p. 249, and Corollary 1.6, p. 253.
* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  §6.2, Lemma 6.3, p. 128.
-/

public section

namespace TauCeti

variable {r : ℕ} {x : ℕ → ℕ} {w : List ℕ}

/-- On a word that `x` starts with, the Łukasiewicz path is the walk of `x`. -/
theorem lukasiewiczPath_eq_forestWalk (hx : x ∈ PiNat.wordCylinder w) {j : ℕ}
    (hj : j ≤ w.length) : w.lukasiewiczPath j = forestWalk x j := by
  have h := forestWalk_add_eq_lukasiewiczPath (x := x) (i := 0) (k := j) (w := w)
    (fun i hi ↦ by
      simp [PiNat.mem_wordCylinder_iff.1 hx i (hi.trans_le hj), hi.trans_le hj]) hj
  simpa using h.symm

/-- On a word that `x` starts with, the heights coded by the word are those coded by `x`. -/
theorem forestHeight_getD_eq_forestHeight (hx : x ∈ PiNat.wordCylinder w) {k : ℕ}
    (hk : k ≤ w.length) : forestHeight (fun j ↦ w.getD j 0) k = forestHeight x k :=
  dependsOn_forestHeight k fun j hj ↦ by
    have hj' : j < w.length := (Set.mem_Iio.1 hj).trans_le hk
    simp [PiNat.mem_wordCylinder_iff.1 hx j hj', hj']

/-- A word that `x` starts with is a forest code for `r` exactly when its length is the first time
at which the walk of `x` equals `-r`. -/
theorem isForestCode_iff_forestWalk (hx : x ∈ PiNat.wordCylinder w) :
    w.IsForestCode r ↔
      (∀ j < w.length, -(r : ℤ) < forestWalk x j) ∧ forestWalk x w.length = -r := by
  rw [List.isForestCode_iff, lukasiewiczPath_eq_forestWalk hx le_rfl]
  exact and_congr_left' (forall₂_congr fun j hj ↦ by rw [lukasiewiczPath_eq_forestWalk hx hj.le])

/-- The walk of an offspring sequence goes down one unit at a time: as long as it has not been at
`-r`, it is above `-r`. -/
theorem neg_lt_forestWalk {n : ℕ} (h : ∀ j ≤ n, forestWalk x j ≠ -r) :
    -(r : ℤ) < forestWalk x n := by
  have hlt := n.zero_le.lt_of_le_succ_of_forall_ne (f := fun i ↦ -forestWalk x i)
    (y := r)
    (fun i _ _ ↦ by rw [Order.succ_eq_add_one, forestWalk_succ, Order.succ_eq_add_one]; omega)
    (by simp) fun j hj hjr ↦ h j hj.2 (by omega)
  omega

/-- The walk first equals `-r` at the finite time `n` exactly when it is above `-r` before time `n`
and equals `-r` at time `n`. -/
theorem hittingAfter_forestWalk_eq_natCast_iff_forestWalk {n : ℕ} :
    Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 = n ↔
      (∀ j < n, -(r : ℤ) < forestWalk x j) ∧ forestWalk x n = -r := by
  -- The negated walk goes up by at most one unit at a time.
  have hneg : Function.hittingAfter (fun i ↦ -forestWalk x i) {(r : ℤ)} 0 =
      Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 := by
    simpa only [neg_neg] using congrFun
      (neg_injective.hittingAfter_singleton (fun i (_ : Unit) ↦ forestWalk x i) (-(r : ℤ)) 0) ()
  rw [← hneg, Nat.cast_withTop, Function.hittingAfter_singleton_eq_iff_of_le_succ (by simp)
    fun i _ ↦ by rw [Order.succ_eq_add_one, forestWalk_succ, Order.succ_eq_add_one]; omega]
  simp only [Nat.zero_le, true_and, Set.mem_Ico, neg_eq_iff_eq_neg, neg_lt, and_comm]

/-- The walk is above `-r` before time `n` exactly when it does not equal `-r` before time `n`. -/
theorem natCast_le_hittingAfter_forestWalk_iff {n : ℕ} :
    (n : WithTop ℕ) ≤ Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 ↔
      ∀ j < n, -(r : ℤ) < forestWalk x j := by
  simp only [Function.le_hittingAfter_iff, Nat.zero_le, true_imp_iff, Set.mem_singleton_iff]
  refine ⟨fun h j hj ↦ neg_lt_forestWalk fun i hi hir ↦ ?_, fun h i hir ↦ ?_⟩
  · exact absurd (hi.trans_lt hj) (not_lt.2 (WithTop.coe_le_coe.1 (h i hir)))
  · exact WithTop.coe_le_coe.2 (not_lt.1 fun hi ↦ (h i hi).ne' hir)

/-- **The walk after time `k`.** If the walk is above `-r` before time `k` and is at `s - r` at time
`k`, it is above `-r` before time `k + m` exactly when the walk of the remaining sequence is above
`-s` before time `m`. -/
theorem forall_lt_add_neg_lt_forestWalk_iff {s k : ℕ} (hk : ∀ j < k, -(r : ℤ) < forestWalk x j)
    (hs : forestWalk x k = s - r) (m : ℕ) :
    (∀ j < k + m, -(r : ℤ) < forestWalk x j) ↔
      ∀ j < m, -(s : ℤ) < forestWalk (fun i ↦ x (k + i)) j := by
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have := h (k + j) (by omega)
    rw [forestWalk_add, hs] at this
    omega
  · rcases lt_or_ge j k with hjk | hjk
    · exact hk j hjk
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
      have := h i (by omega)
      rw [forestWalk_add, hs]
      omega

/-- **First passage after time `k`.** If the walk is above `-r` before time `k` and is at `s - r` at
time `k`, it first equals `-r` at time `k + m` exactly when the walk of the remaining sequence first
equals `-s` at time `m`. -/
theorem hittingAfter_forestWalk_eq_add_iff {s k : ℕ} (hk : ∀ j < k, -(r : ℤ) < forestWalk x j)
    (hs : forestWalk x k = s - r) (m : ℕ) :
    Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 = (k + m : ℕ) ↔
      Function.hittingAfter (forestWalk fun i ↦ x (k + i)) {-(s : ℤ)} 0 = m := by
  rw [hittingAfter_forestWalk_eq_natCast_iff_forestWalk,
    hittingAfter_forestWalk_eq_natCast_iff_forestWalk,
    forall_lt_add_neg_lt_forestWalk_iff hk hs, forestWalk_add, hs]
  exact and_congr_right' (by omega)

/-- The first-passage word at `-r` of an offspring sequence `x`: the word `[x 0, …, x (τ - 1)]`,
where `τ` is the first time at which the walk `∑_{i < τ} (x i - 1)` equals `-r`, and `none` when
the walk never equals `-r`.

The hitting time is a `WithTop ℕ` and the word an `Option (List ℕ)`: the definition identifies
`WithTop (List ℕ)` with `Option (List ℕ)`, `⊤` being `none`. Use
`hittingAfter_forestWalk_eq_top_iff` and `firstPassageWord_eq_some_iff_hittingAfter` to pass between
the two. -/
noncomputable def firstPassageWord (r : ℕ) (x : ℕ → ℕ) : Option (List ℕ) :=
  WithTop.map (fun n ↦ (List.range n).map x) (Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0)

/-- Unfolding `firstPassageWord`: it is the prefix of `x` read up to the hitting time of `-r` by the
walk, and `none` when this time is infinite. -/
theorem firstPassageWord_def (r : ℕ) (x : ℕ → ℕ) :
    firstPassageWord r x =
      WithTop.map (fun n ↦ (List.range n).map x)
        (Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0) := (rfl)

/-- The hitting time of `-r` by the walk is infinite exactly when there is no first-passage
word. -/
theorem hittingAfter_forestWalk_eq_top_iff :
    Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 = ⊤ ↔ firstPassageWord r x = none :=
  -- `none : Option (List ℕ)` is by definition `⊤ : WithTop (List ℕ)`.
  WithTop.map_eq_top_iff.symm

/-- The first-passage word at `-r` is `w` exactly when the hitting time of `-r` by the walk is
finite and `w` is the prefix of `x` read up to this time. -/
theorem firstPassageWord_eq_some_iff_hittingAfter :
    firstPassageWord r x = some w ↔
      ∃ n : ℕ, Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 = n ∧ (List.range n).map x = w :=
  -- `some w : Option (List ℕ)` is by definition `(w : WithTop (List ℕ))`.
  WithTop.map_eq_some_iff

/-- There is no first-passage word at `-r` exactly when the walk never equals `-r`. -/
@[simp] theorem firstPassageWord_eq_none_iff :
    firstPassageWord r x = none ↔ ∀ n, forestWalk x n ≠ -r := by
  simp [← hittingAfter_forestWalk_eq_top_iff, Function.hittingAfter_eq_top_iff]

/-- The first-passage word of `x` at `-r` is `w` exactly when `w` is a forest code for `r` and `x`
starts with `w`. -/
@[simp] theorem firstPassageWord_eq_some_iff :
    firstPassageWord r x = some w ↔ w.IsForestCode r ∧ x ∈ PiNat.wordCylinder w := by
  constructor
  · intro h
    obtain ⟨n, hτ, rfl⟩ := firstPassageWord_eq_some_iff_hittingAfter.1 h
    have hx := PiNat.mem_wordCylinder_map_range x n
    refine ⟨(isForestCode_iff_forestWalk hx).2 ?_, hx⟩
    simpa using hittingAfter_forestWalk_eq_natCast_iff_forestWalk.1 hτ
  · rintro ⟨hw, hx⟩
    have hτ := hittingAfter_forestWalk_eq_natCast_iff_forestWalk.2
      ((isForestCode_iff_forestWalk hx).1 hw)
    exact firstPassageWord_eq_some_iff_hittingAfter.2 ⟨w.length, hτ,
      PiNat.map_range_length_eq_iff_mem_wordCylinder.2 hx⟩

/-- The sequences whose first-passage word at `-r` is a given forest code for `r` are those that
start with it. -/
theorem setOf_firstPassageWord_eq_some (hw : w.IsForestCode r) :
    {x | firstPassageWord r x = some w} = PiNat.wordCylinder w := by
  ext x
  simp [hw]

/-- A sequence that starts with the word of a forest of `r` trees has this word as its
first-passage word at `-r`. -/
theorem firstPassageWord_eq_some_degrees {α : Type*} {f : PlaneForest α}
    (hx : x ∈ PiNat.wordCylinder f.degrees) :
    firstPassageWord f.length x = some f.degrees :=
  firstPassageWord_eq_some_iff.2 ⟨f.isForestCode_degrees, hx⟩

/-- The first-passage word at `0` is empty: the walk starts at `0`. -/
@[simp] theorem firstPassageWord_zero (x : ℕ → ℕ) : firstPassageWord 0 x = some [] := by
  simp

/-- The length of the first-passage word is the hitting time of `-r` by the walk. -/
theorem hittingAfter_forestWalk_eq_length (h : firstPassageWord r x = some w) :
    Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 = w.length := by
  obtain ⟨hw, hx⟩ := firstPassageWord_eq_some_iff.1 h
  exact hittingAfter_forestWalk_eq_natCast_iff_forestWalk.2 ((isForestCode_iff_forestWalk hx).1 hw)

/-- The walk first equals `-r` at the finite time `n` exactly when the first-passage word at `-r`
has length `n`. -/
theorem hittingAfter_forestWalk_eq_natCast_iff {n : ℕ} :
    Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 = n ↔
      ∃ w, firstPassageWord r x = some w ∧ w.length = n := by
  constructor
  · intro h
    exact ⟨(List.range n).map x, firstPassageWord_eq_some_iff_hittingAfter.2 ⟨n, h, rfl⟩, by simp⟩
  · rintro ⟨w, hw, rfl⟩
    exact hittingAfter_forestWalk_eq_length hw

/-- If the walk never equals `-r`, then the height process is unbounded: the depth-first exploration
never leaves an infinite tree among the first `r` trees. -/
theorem exists_le_forestHeight_of_forall_ne (hr : ∀ n, forestWalk x n ≠ -r) (h : ℕ) :
    ∃ k, h ≤ forestHeight x k := by
  -- The walk is bounded below, so infinitely often it is at the minimum of its future.
  have hinf : {j | ∀ l, j ≤ l → forestWalk x j ≤ forestWalk x l}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
    let f : ℕ → ℕ := fun l ↦ (forestWalk x l + r).toNat
    have hf (l : ℕ) : (f l : ℤ) = forestWalk x l + r := by
      have := neg_lt_forestWalk (x := x) (r := r) (n := l) fun j _ ↦ hr j
      exact Int.toNat_of_nonneg (by omega)
    obtain ⟨j, hj⟩ := exists_minimalFor_of_wellFoundedLT (n < ·) f ⟨n + 1, n.lt_succ_self⟩
    refine ⟨j, fun l hl ↦ ?_, hj.prop⟩
    have hmin : f j ≤ f l := hj.le (hj.prop.trans_le hl)
    have := hf j
    have := hf l
    omega
  obtain ⟨s, hs, rfl⟩ := hinf.exists_subset_card_eq h
  refine ⟨s.sup id + 1, ?_⟩
  rw [forestHeight_def]
  refine Finset.card_le_card fun j hj ↦ Finset.mem_filter.2 ⟨?_, fun l hl ↦ ?_⟩
  · exact s.subset_range_sup_succ hj
  · exact hs hj l (Finset.mem_Icc.1 hl).1

/-- If the first-passage word at `-r` is the word of a forest `f`, then the height process reaches
`h` before the walk first equals `-r` exactly when some tree of `f` has height at least `h`. -/
theorem exists_lt_hittingAfter_le_forestHeight_iff {α : Type*} {f : PlaneForest α} {h : ℕ}
    (hx : firstPassageWord r x = some f.degrees) :
    (∃ k : ℕ, k < Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 ∧ h ≤ forestHeight x k) ↔
      ∃ t ∈ f, h ≤ t.height := by
  have hH {k : ℕ} (hk : k < f.heights.length) : forestHeight x k = f.heights[k] := by
    rw [PlaneForest.length_heights] at hk
    rw [← List.getD_eq_getElem _ 0, ← PlaneForest.forestHeight_degrees f hk]
    refine dependsOn_forestHeight k fun j hj ↦ ?_
    have hj' : j < f.degrees.length := by simpa using hj.trans hk
    rw [PiNat.mem_wordCylinder_iff.1 (firstPassageWord_eq_some_iff.1 hx).2 j hj',
      List.getD_eq_getElem _ _ hj']
  rw [hittingAfter_forestWalk_eq_length hx, PlaneForest.length_degrees,
    ← PlaneForest.length_heights, ← PlaneForest.exists_mem_heights_le_iff,
    List.exists_mem_iff_getElem]
  simp only [Nat.cast_lt, ← exists_prop]
  exact exists_congr fun k ↦ exists_congr fun hk ↦ by rw [hH hk]

/-- The first-passage word is a measurable function of the offspring sequence, for any σ-algebra on
the optional words. -/
@[fun_prop] theorem measurable_firstPassageWord {_ : MeasurableSpace (Option (List ℕ))} (r : ℕ) :
    Measurable (firstPassageWord r) := by
  refine Option.measurable_of_measurableSet_eq_some fun w ↦ ?_
  by_cases hw : w.IsForestCode r
  · rw [setOf_firstPassageWord_eq_some hw]
    exact PiNat.measurableSet_wordCylinder w
  · simp [hw]

end TauCeti
