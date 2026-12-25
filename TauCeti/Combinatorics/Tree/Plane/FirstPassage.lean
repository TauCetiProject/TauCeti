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
  by_contra! hn
  obtain ⟨j, hj, hjr⟩ := Nat.exists_mem_Icc_eq_of_le_succ (f := fun i ↦ -forestWalk x i)
    (y := (r : ℤ)) n.zero_le (fun i _ _ ↦ by rw [forestWalk_succ, Order.succ_eq_add_one]; omega)
    (by simp) (by omega)
  exact h j hj.2 (by omega)

/-- The walk first equals `-r` at the finite time `n` exactly when it is above `-r` before time `n`
and equals `-r` at time `n`. -/
theorem hittingAfter_forestWalk_eq_natCast_iff_forestWalk {n : ℕ} :
    Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 = n ↔
      (∀ j < n, -(r : ℤ) < forestWalk x j) ∧ forestWalk x n = -r := by
  rw [Nat.cast_withTop, Function.hittingAfter_eq_iff]
  simp only [Nat.zero_le, true_and, Set.mem_singleton_iff, Set.mem_Ico]
  exact ⟨fun ⟨heq, hne⟩ ↦ ⟨fun j hj ↦ neg_lt_forestWalk fun i hi ↦ hne i (hi.trans_lt hj), heq⟩,
    fun ⟨hlt, heq⟩ ↦ ⟨heq, fun j hj ↦ (hlt j hj).ne'⟩⟩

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
    have hx : x ∈ PiNat.wordCylinder ((List.range n).map x) := by
      simp [PiNat.mem_wordCylinder_iff]
    refine ⟨(isForestCode_iff_forestWalk hx).2 ?_, hx⟩
    simpa using hittingAfter_forestWalk_eq_natCast_iff_forestWalk.1 hτ
  · rintro ⟨hw, hx⟩
    have hτ := hittingAfter_forestWalk_eq_natCast_iff_forestWalk.2
      ((isForestCode_iff_forestWalk hx).1 hw)
    exact firstPassageWord_eq_some_iff_hittingAfter.2 ⟨w.length, hτ,
      List.ext_getElem (by simp) fun i _ hi ↦ by
        simpa using PiNat.mem_wordCylinder_iff.1 hx i hi⟩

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
