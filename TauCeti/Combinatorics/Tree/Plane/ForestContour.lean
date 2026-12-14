/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Contour
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import TauCeti.Analysis.Convex.Sequence.Interpolation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-!
# The padded contour of a plane forest

The Łukasiewicz walk of a sequence of offspring counts determines the height of each vertex
by counting backward weak records. These heights give the first visits on a clock which spends
two ticks per vertex, with two ground-level steps from the last visit of one root to the
first visit of the next. This choice puts the height and contour processes on comparable
time scales even when the number of trees varies.

`forestContourSeq_eq_paddedForestContour` identifies the resulting sequence on any finite
forest prefix with the list of tree contours, each followed by one extra zero. Labels and
the continuation of the offspring sequence are arbitrary. The estimates
`abs_forestContour_sub_forestHeight_le` and `abs_sub_half_le_of_firstVisit` control the
vertical and temporal errors when comparing the interpolated contour with the heights.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281 (2002), §0.2, (2.4) and §2.4.
-/

public section

namespace TauCeti

open Finset

variable {α : Type*}

/-- The Łukasiewicz walk after reading the first `k` offspring counts of `x`. -/
def forestWalk (x : ℕ → ℕ) (k : ℕ) : ℤ :=
  ((List.range k).map x).lukasiewiczPath k

theorem forestWalk_def (x : ℕ → ℕ) (k : ℕ) :
    forestWalk x k = ((List.range k).map x).lukasiewiczPath k := (rfl)

/-- The increments of the forest walk are offspring counts minus one. -/
theorem forestWalk_eq_sum (x : ℕ → ℕ) (k : ℕ) :
    forestWalk x k = ∑ i ∈ range k, ((x i : ℤ) - 1) := by
  rw [forestWalk_def, List.lukasiewiczPath_eq_sum_range (by simp)]
  apply sum_congr rfl
  intro i hi
  simp [List.getD_eq_getElem?_getD, mem_range.mp hi]

@[simp] theorem forestWalk_zero (x : ℕ → ℕ) : forestWalk x 0 = 0 := by
  simp [forestWalk_eq_sum]

theorem forestWalk_succ (x : ℕ → ℕ) (k : ℕ) :
    forestWalk x (k + 1) = forestWalk x k + ((x k : ℤ) - 1) := by
  simp only [forestWalk_eq_sum, sum_range_succ]

/-- Reading a word starting at index `i` adds its Łukasiewicz path to the walk at `i`. -/
theorem forestWalk_add_eq_lukasiewiczPath {x : ℕ → ℕ} {i k : ℕ} {w : List ℕ}
    (hx : ∀ j < k, x (i + j) = w.getD j 0) (hk : k ≤ w.length) :
    forestWalk x (i + k) = forestWalk x i + w.lukasiewiczPath k := by
  rw [forestWalk_eq_sum, sum_range_add, forestWalk_eq_sum, List.lukasiewiczPath_eq_sum_range hk]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [hx j (mem_range.mp hj)]

/-! ## Heights and first visits -/

-- During the traversal of a subtree we separate ancestors before its root from those inside it.
private def ancestorsBefore (x : ℕ → ℕ) (i k : ℕ) : Finset ℕ :=
  (range i).filter fun j ↦ ∀ l ∈ Icc j k, forestWalk x j ≤ forestWalk x l

private theorem mem_ancestorsBefore {x : ℕ → ℕ} {i j k : ℕ} :
    j ∈ ancestorsBefore x i k ↔
      j < i ∧ ∀ l, j ≤ l → l ≤ k → forestWalk x j ≤ forestWalk x l := by
  simp [ancestorsBefore]

-- Shortening the interval preserves ancestors. Extending it does too if the walk
-- stays above its value at the old endpoint.
private theorem ancestorsBefore_subset_of_le {x : ℕ → ℕ} {i i' k k' : ℕ}
    (hi : i ≤ i') (hik : i ≤ k)
    (h : ∀ l, k < l → l ≤ k' → forestWalk x k ≤ forestWalk x l) :
    ancestorsBefore x i k ⊆ ancestorsBefore x i' k' := by
  intro j hj
  obtain ⟨hj, hw⟩ := mem_ancestorsBefore.mp hj
  refine mem_ancestorsBefore.mpr ⟨hj.trans_le hi, fun l hjl hl ↦ ?_⟩
  rcases le_or_gt l k with hlk | hkl
  · exact hw l hjl hlk
  · exact (hw k (hj.le.trans hik) le_rfl).trans (h l hkl hl)

/-- The height of vertex `k` in depth-first order. An earlier vertex `j` is an ancestor
exactly when the walk stays at or above its value at `j` through time `k`. -/
def forestHeight (x : ℕ → ℕ) (k : ℕ) : ℕ := (ancestorsBefore x k k).card

theorem forestHeight_def (x : ℕ → ℕ) (k : ℕ) :
    forestHeight x k =
      ((range k).filter fun j ↦ ∀ l ∈ Icc j k, forestWalk x j ≤ forestWalk x l).card := (rfl)

private theorem forestHeight_eq_card_ancestorsBefore (x : ℕ → ℕ) (k : ℕ) :
    forestHeight x k = (ancestorsBefore x k k).card := (rfl)

/-- On any word agreeing with the first `k` letters, the forest height is the backward
weak-record count of the finite Łukasiewicz path through time `k`. -/
theorem forestHeight_eq_card_filter_lukasiewiczPath {x : ℕ → ℕ} {k : ℕ} {w : List ℕ}
    (hx : ∀ j < k, x j = w.getD j 0) (hk : k ≤ w.length) :
    forestHeight x k =
      ((range k).filter fun j ↦ ∀ l ∈ Icc j k, w.lukasiewiczPath j ≤ w.lukasiewiczPath l).card := by
  have hw (i : ℕ) (hi : i ≤ k) : forestWalk x i = w.lukasiewiczPath i := by
    have h := forestWalk_add_eq_lukasiewiczPath (x := x) (i := 0)
      (fun j hj ↦ by simpa using hx j (hj.trans_le hi)) (hi.trans hk)
    simpa using h
  rw [forestHeight_def]
  apply congrArg Finset.card
  apply filter_congr
  intro j hj
  rw [hw j (mem_range.mp hj).le]
  exact forall_congr' fun l ↦ forall_congr' fun hl ↦ by rw [hw l (mem_Icc.mp hl).2]

@[simp] theorem forestHeight_zero (x : ℕ → ℕ) : forestHeight x 0 = 0 := by
  simp [forestHeight_def]

theorem forestHeight_le (x : ℕ → ℕ) (k : ℕ) : forestHeight x k ≤ k := by
  rw [forestHeight_def]
  exact (card_filter_le _ _).trans (card_range k).le

/-- The height can rise by at most one generation in one step. -/
theorem forestHeight_succ_le (x : ℕ → ℕ) (k : ℕ) :
    forestHeight x (k + 1) ≤ forestHeight x k + 1 := by
  simp only [forestHeight_eq_card_ancestorsBefore]
  have h : ancestorsBefore x (k + 1) (k + 1) ⊆ insert k (ancestorsBefore x k k) := by
    intro j hj
    obtain ⟨hj, h⟩ := mem_ancestorsBefore.mp hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · apply mem_insert_of_mem
      exact ancestorsBefore_subset_of_le le_rfl (Nat.le_succ k) (fun _ _ _ ↦ by omega)
        (mem_ancestorsBefore.mpr ⟨hj, h⟩)
    · exact mem_insert_self _ _
  exact (card_le_card h).trans (card_insert_le _ _)

/-- The time of the first visit to vertex `k` on the padded contour clock. -/
def firstVisit (x : ℕ → ℕ) (k : ℕ) : ℕ := 2 * k - forestHeight x k

theorem firstVisit_def (x : ℕ → ℕ) (k : ℕ) :
    firstVisit x k = 2 * k - forestHeight x k := (rfl)

/-- The first visit and the vertex height together account for two ticks per earlier vertex. -/
@[simp] theorem firstVisit_add_forestHeight (x : ℕ → ℕ) (k : ℕ) :
    firstVisit x k + forestHeight x k = 2 * k := by
  rw [firstVisit_def, Nat.sub_add_cancel ((forestHeight_le x k).trans (by omega))]

@[simp] theorem firstVisit_zero (x : ℕ → ℕ) : firstVisit x 0 = 0 := by
  simp [firstVisit_def]

theorem le_firstVisit (x : ℕ → ℕ) (k : ℕ) : k ≤ firstVisit x k := by
  have := firstVisit_add_forestHeight x k
  have := forestHeight_le x k
  omega

/-- First visits occur in strictly increasing order, including across tree boundaries. -/
theorem strictMono_firstVisit (x : ℕ → ℕ) : StrictMono (firstVisit x) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have := firstVisit_add_forestHeight x k
  have := firstVisit_add_forestHeight x (k + 1)
  have := forestHeight_succ_le x k
  omega

/-- At tick `u`, descend from the last vertex first visited by that tick, stopping at zero. -/
def forestContourSeq (x : ℕ → ℕ) (u : ℕ) : ℕ :=
  let k := Nat.findGreatest (fun j ↦ firstVisit x j ≤ u) u
  forestHeight x k - (u - firstVisit x k)

theorem forestContourSeq_def (x : ℕ → ℕ) (u : ℕ) :
    forestContourSeq x u =
      let k := Nat.findGreatest (fun j ↦ firstVisit x j ≤ u) u
      forestHeight x k - (u - firstVisit x k) := (rfl)

/-- On the half-open interval between two first visits the contour descends at unit speed
until it reaches the ground. -/
theorem forestContourSeq_of_le_of_lt {x : ℕ → ℕ} {k u : ℕ}
    (h : firstVisit x k ≤ u) (h' : u < firstVisit x (k + 1)) :
    forestContourSeq x u = forestHeight x k - (u - firstVisit x k) := by
  have hk : Nat.findGreatest (fun j ↦ firstVisit x j ≤ u) u = k := by
    exact Nat.findGreatest_eq_iff.mpr ⟨(le_firstVisit x k).trans h, fun _ ↦ h,
      fun j hj _ ↦ (h'.trans_le ((strictMono_firstVisit x).monotone hj)).not_ge⟩
  simp only [forestContourSeq_def, hk]

@[simp] theorem forestContourSeq_firstVisit (x : ℕ → ℕ) (k : ℕ) :
    forestContourSeq x (firstVisit x k) = forestHeight x k := by
  simp [forestContourSeq_of_le_of_lt le_rfl (strictMono_firstVisit x (Nat.lt_succ_self k))]

@[simp] theorem forestContourSeq_zero (x : ℕ → ℕ) : forestContourSeq x 0 = 0 := by
  simpa using forestContourSeq_firstVisit x 0

/-! ## Forest words and blocks of the contour -/

/-- Concatenate the contours of the trees, inserting one extra zero after each tree.
A tree of size `n` occupies `2 * n` ticks, including the return and the extra zero. -/
def paddedForestContour (f : PlaneForest α) : List ℕ :=
  f.flatMap fun t ↦ t.contour ++ [0]

theorem paddedForestContour_def (f : PlaneForest α) :
    paddedForestContour f = f.flatMap fun t ↦ t.contour ++ [0] := (rfl)

@[simp] theorem paddedForestContour_nil :
    paddedForestContour ([] : PlaneForest α) = [] := by
  simp [paddedForestContour_def]

@[simp] theorem paddedForestContour_cons (t : PlaneTree α) (f : PlaneForest α) :
    paddedForestContour (t :: f) = t.contour ++ 0 :: paddedForestContour f := by
  simp [paddedForestContour_def]

@[simp] theorem paddedForestContour_append (f g : PlaneForest α) :
    paddedForestContour (f ++ g) = paddedForestContour f ++ paddedForestContour g := by
  simp only [paddedForestContour_def, List.flatMap_append]

@[simp] theorem length_paddedForestContour (f : PlaneForest α) :
    (paddedForestContour f).length = 2 * f.size := by
  induction f with
  | nil => simp
  | cons t f ih =>
    simp only [paddedForestContour_cons, List.length_append, PlaneTree.length_contour,
      List.length_cons, ih, PlaneForest.size_cons]
    have := t.size_pos
    omega

-- The extra zero moves the first visit of the second root from tick three to tick four.
example : paddedForestContour [.node () [.leaf ()], .leaf ()] = [0, 1, 0, 0, 0, 0] := by
  simp

example : PlaneForest.contour [.node () [.leaf ()], .leaf ()] = [0, 1, 0, 0] := by
  simp

/-- A tree word starting at `i` ends at the first strict descent below the walk at `i`. -/
theorem forestWalk_of_tree_degrees {x : ℕ → ℕ} {i : ℕ} {t : PlaneTree α}
    (hx : ∀ j < t.size, x (i + j) = t.degrees.getD j 0) :
    (∀ k, i ≤ k → k < i + t.size → forestWalk x i ≤ forestWalk x k) ∧
      forestWalk x (i + t.size) = forestWalk x i - 1 := by
  obtain ⟨hpos, hend⟩ := List.isForestCode_iff.mp t.isForestCode_degrees
  rw [PlaneTree.length_degrees] at hpos hend
  constructor
  · intro k hik hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hik
    have hj : j < t.size := by omega
    rw [forestWalk_add_eq_lukasiewiczPath (w := t.degrees)
      (fun l hl ↦ hx l (hl.trans hj)) (by simp; omega)]
    have := hpos j hj
    omega
  · rw [forestWalk_add_eq_lukasiewiczPath hx (by simp), hend]
    omega

-- Once a tree has been completed, none of its vertices can be ancestors any more.
private theorem ancestorsBefore_after_tree {x : ℕ → ℕ} {i k : ℕ} {t : PlaneTree α}
    (hx : ∀ j < t.size, x (i + j) = t.degrees.getD j 0) (hk : i + t.size ≤ k) :
    ancestorsBefore x (i + t.size) k = ancestorsBefore x i k := by
  obtain ⟨hpos, hend⟩ := forestWalk_of_tree_degrees hx
  ext j
  simp only [mem_ancestorsBefore]
  refine and_congr_left fun hj ↦ ⟨fun h ↦ ?_, fun _ ↦ by omega⟩
  by_contra! hij
  have := hpos j hij h
  have := hj _ h.le hk
  omega

-- Within a tree the root itself contributes one extra ancestor to all its children.
private theorem card_ancestorsBefore_children {x : ℕ → ℕ} {i k : ℕ} {t : PlaneTree α}
    (hx : ∀ j < t.size, x (i + j) = t.degrees.getD j 0) (hk : k < i + t.size) :
    (ancestorsBefore x (i + 1) k).card = (ancestorsBefore x i k).card + 1 := by
  have hins : ancestorsBefore x (i + 1) k = insert i (ancestorsBefore x i k) := by
    ext j
    simp only [mem_ancestorsBefore, mem_insert]
    have hi : ∀ l, i ≤ l → l ≤ k → forestWalk x i ≤ forestWalk x l :=
      fun l hil hl ↦ (forestWalk_of_tree_degrees hx).1 l hil (hl.trans_lt hk)
    grind
  rw [hins, card_insert_of_notMem (by simp [mem_ancestorsBefore])]

-- The last tick of a block returns to the parent, or stays at zero for a forest root.
private theorem forestContourSeq_last_tick {x : ℕ → ℕ} {i : ℕ} {t : PlaneTree α}
    (hx : ∀ j < t.size, x (i + j) = t.degrees.getD j 0) :
    forestContourSeq x (firstVisit x i + (2 * t.size - 1)) = forestHeight x i - 1 := by
  have ht := t.size_pos
  have hend : forestHeight x (i + t.size) ≤ forestHeight x i := by
    simp only [forestHeight_eq_card_ancestorsBefore, ancestorsBefore_after_tree hx le_rfl]
    exact card_le_card (ancestorsBefore_subset_of_le le_rfl (Nat.le_add_right _ _)
      (fun _ _ _ ↦ by omega))
  let k := i + t.size - 1
  have hk : i ≤ k := by unfold k; omega
  have hlast : k + 1 = i + t.size := by unfold k; omega
  have hle : forestHeight x i ≤ forestHeight x k := by
    simp only [forestHeight_eq_card_ancestorsBefore]
    exact card_le_card (ancestorsBefore_subset_of_le hk le_rfl fun l hil _ ↦
      (forestWalk_of_tree_degrees hx).1 l hil.le (by omega))
  have := firstVisit_add_forestHeight x i
  have := firstVisit_add_forestHeight x k
  have := firstVisit_add_forestHeight x (i + t.size)
  rw [forestContourSeq_of_le_of_lt (k := k) (by omega) (by rw [hlast]; omega)]
  omega

-- Inside a tree the padding tick is the step back to the parent. At depth zero this
-- specializes to the extra zero separating consecutive tree contours.
private def contourAtDepth (f : PlaneForest α) (d : ℕ) : List ℕ :=
  f.flatMap fun t ↦ t.contour.map (d + ·) ++ [d - 1]

private theorem contourAtDepth_node_cons (a : α) (ts f : PlaneForest α) (d : ℕ) :
    contourAtDepth (.node a ts :: f) d =
      (d :: contourAtDepth ts (d + 1)) ++ [d - 1] ++ contourAtDepth f d := by
  simp [contourAtDepth, List.map_flatMap, Function.comp_def, Nat.succ_eq_add_one,
    add_comm, add_left_comm]

private theorem length_contourAtDepth (f : PlaneForest α) (d : ℕ) :
    (contourAtDepth f d).length = 2 * f.size := by
  rw [← length_paddedForestContour, contourAtDepth, paddedForestContour_def]
  simp [List.length_flatMap]

-- Throughout this forest, exactly d ancestors precede its first vertex i.
-- Recurse on the child forest at depth d + 1 and on the remaining trees at depth d.
private theorem forestContourSeq_eq_contourAtDepth (x : ℕ → ℕ) (f : PlaneForest α)
    (i d u : ℕ) (hx : ∀ j < f.size, x (i + j) = f.degrees.getD j 0)
    (hd : ∀ k, i ≤ k → k < i + f.size → (ancestorsBefore x i k).card = d)
    (hu : u < 2 * f.size) :
    forestContourSeq x (2 * i - d + u) = (contourAtDepth f d).getD u 0 := by
  induction hn : f.size using Nat.strong_induction_on generalizing f i d u with
  | _ n ih =>
    obtain _ | ⟨⟨a, ts⟩, f⟩ := f
    · simp at hu
    set t := PlaneTree.node a ts with ht'
    have ht : t.size = 1 + PlaneForest.size ts := by simp [ht', PlaneForest.size_def]
    rw [PlaneForest.size_cons] at hn hu hx hd
    rw [PlaneForest.degrees_cons] at hx
    have hxt : ∀ j < t.size, x (i + j) = t.degrees.getD j 0 := by
      intro j hj
      rw [hx j (by omega), List.getD_append _ _ _ _ (by simpa using hj)]
    have hi : forestHeight x i = d := by
      rw [forestHeight_eq_card_ancestorsBefore, hd i le_rfl (by omega)]
    have hdi := forestHeight_le x i
    rw [ht', contourAtDepth_node_cons]
    have hbody : (d :: contourAtDepth ts (d + 1)).length = 2 * t.size - 1 := by
      simp only [List.length_cons, length_contourAtDepth]; omega
    have hlen : ((d :: contourAtDepth ts (d + 1)) ++ [d - 1]).length = 2 * t.size := by
      rw [List.length_append, hbody, List.length_singleton]
      omega
    by_cases h : u < 2 * t.size
    · rw [List.getD_append _ _ _ _ (by omega)]
      by_cases he : u = 2 * t.size - 1
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        simpa [hbody, he, firstVisit_def, hi] using forestContourSeq_last_tick hxt
      rw [List.getD_append _ _ _ _ (by omega)]
      obtain _ | u := u
      · simpa [firstVisit_def, hi] using forestContourSeq_firstVisit x i
      have htime : 2 * i - d + (u + 1) = 2 * (i + 1) - (d + 1) + u := by omega
      rw [List.getD_cons_succ, htime]
      refine ih _ (by omega) ts (i + 1) (d + 1) u ?_ ?_ (by omega) rfl
      · intro j hj
        rw [add_right_comm, add_assoc, hxt _ (by omega), ht', PlaneTree.degrees_node,
          List.getD_cons_succ]
      · intro k hk hk'
        rw [card_ancestorsBefore_children hxt (by omega), hd k (by omega) (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by omega), hlen]
      have htime : 2 * i - d + u = 2 * (i + t.size) - d + (u - 2 * t.size) := by omega
      rw [htime]
      refine ih _ (by omega) f (i + t.size) d _ ?_ ?_ (by omega) rfl
      · intro j hj
        rw [add_assoc, hx _ (by omega), List.getD_append_right _ _ _ _ (by simp),
          PlaneTree.length_degrees, Nat.add_sub_cancel_left]
      · intro k hk hk'
        rw [ancestorsBefore_after_tree hxt hk, hd k (by omega) (by omega)]

/-- If an offspring sequence begins with the depth-first degrees of a forest, its contour
agrees with the padded traversal throughout the forest, independently of later letters. -/
theorem forestContourSeq_eq_paddedForestContour (f : PlaneForest α) (x : ℕ → ℕ)
    (hx : ∀ i < f.size, x i = f.degrees.getD i 0) {u : ℕ} (hu : u < 2 * f.size) :
    forestContourSeq x u = (paddedForestContour f).getD u 0 := by
  have h := forestContourSeq_eq_contourAtDepth x f 0 0 u (by simpa using hx)
    (by simp [ancestorsBefore]) hu
  simpa [contourAtDepth, paddedForestContour_def] using h

/-- Immediately after the last vertex of a forest prefix the height is zero. -/
theorem forestHeight_size (f : PlaneForest α) (x : ℕ → ℕ)
    (hx : ∀ i < f.size, x i = f.degrees.getD i 0) :
    forestHeight x f.size = 0 := by
  obtain ⟨hpos, hend⟩ := List.isForestCode_iff.mp f.isForestCode_degrees
  rw [PlaneForest.length_degrees] at hpos hend
  rw [forestHeight_eq_card_filter_lukasiewiczPath hx (by simp), card_filter_eq_zero_iff]
  intro j hj h
  have hle := h f.size (mem_Icc.mpr ⟨(mem_range.mp hj).le, le_rfl⟩)
  rw [hend] at hle
  exact (hpos j (mem_range.mp hj)).not_ge hle

/-- The next tree begins exactly two ticks per vertex after the start of a forest prefix. -/
theorem firstVisit_size (f : PlaneForest α) (x : ℕ → ℕ)
    (hx : ∀ i < f.size, x i = f.degrees.getD i 0) :
    firstVisit x f.size = 2 * f.size := by
  rw [firstVisit_def, forestHeight_size f x hx, Nat.sub_zero]

/-! ## Interpolation and the two clocks -/

/-- The padded contour between ticks, interpolated linearly. Only nonnegative times are
used in the traversal. -/
noncomputable def forestContour (x : ℕ → ℕ) : ℝ → ℝ :=
  linearInterpolate fun u ↦ forestContourSeq x u

theorem forestContour_def (x : ℕ → ℕ) :
    forestContour x = linearInterpolate fun u ↦ forestContourSeq x u := (rfl)

@[simp] theorem forestContour_natCast (x : ℕ → ℕ) (u : ℕ) :
    forestContour x u = forestContourSeq x u := by
  simp [forestContour_def]

@[simp] theorem forestContour_zero (x : ℕ → ℕ) : forestContour x 0 = 0 := by
  simpa using forestContour_natCast x 0

/-- Each nonnegative time belongs to exactly one half-open interval of first visits. -/
theorem existsUnique_firstVisit_le_lt (x : ℕ → ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∃! k, (firstVisit x k : ℝ) ≤ u ∧ u < firstVisit x (k + 1) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (strictMono_firstVisit x).tendsto_atTop
  obtain ⟨k, _, hk⟩ := ht.exists_le_lt_succ (a := 0) (x := u) (by simpa)
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  have hm : StrictMono (fun l ↦ (firstVisit x l : ℝ)) :=
    Nat.strictMono_cast.comp (strictMono_firstVisit x)
  exact le_antisymm (Nat.le_of_lt_succ (hm.lt_iff_lt.mp (hj.1.trans_lt hk.2)))
    (Nat.le_of_lt_succ (hm.lt_iff_lt.mp (hk.1.trans_lt hj.2)))

/-- The index of the current first-visit interval is within half the current vertex height
plus one of half the contour time (Duquesne–Le Gall, (2.35)). -/
theorem abs_sub_half_le_of_firstVisit {x : ℕ → ℕ} {u : ℝ} {k : ℕ}
    (h : (firstVisit x k : ℝ) ≤ u) (h' : u ≤ firstVisit x (k + 1)) :
    |(k : ℝ) - u / 2| ≤ (forestHeight x k : ℝ) / 2 + 1 := by
  have hk := congrArg (Nat.cast : ℕ → ℝ) (firstVisit_add_forestHeight x k)
  have hs := congrArg (Nat.cast : ℕ → ℝ) (firstVisit_add_forestHeight x (k + 1))
  push_cast at hk hs
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (forestHeight x k),
    Nat.cast_nonneg (α := ℝ) (forestHeight x (k + 1))]

/-- At any tick between two first visits, the deviation from the first height is at most
the size of the height increment plus one. -/
theorem abs_forestContourSeq_sub_forestHeight_le {x : ℕ → ℕ} {k u : ℕ}
    (h : firstVisit x k ≤ u) (h' : u ≤ firstVisit x (k + 1)) :
    |(forestContourSeq x u : ℝ) - forestHeight x k| ≤
      |(forestHeight x (k + 1) : ℝ) - forestHeight x k| + 1 := by
  rcases h'.lt_or_eq with hu | rfl
  · have hc := forestContourSeq_of_le_of_lt h hu
    have := firstVisit_add_forestHeight x k
    have := firstVisit_add_forestHeight x (k + 1)
    have hmax : (forestContourSeq x u : ℝ) ≤ forestHeight x k := by
      norm_cast
      omega
    have hmin : (forestHeight x (k + 1) : ℝ) ≤ forestContourSeq x u + 1 := by
      norm_cast
      omega
    rw [abs_of_nonpos (sub_nonpos.mpr hmax)]
    linarith [neg_le_abs ((forestHeight x (k + 1) : ℝ) - forestHeight x k)]
  · simp

/-- Throughout a closed interval of first visits the interpolated contour differs from the
initial height by at most the height increment in absolute value plus one
(Duquesne–Le Gall, (2.34)). -/
theorem abs_forestContour_sub_forestHeight_le {x : ℕ → ℕ} {k : ℕ} {u : ℝ}
    (h : (firstVisit x k : ℝ) ≤ u) (h' : u ≤ firstVisit x (k + 1)) :
    |forestContour x u - forestHeight x k| ≤
      |(forestHeight x (k + 1) : ℝ) - forestHeight x k| + 1 := by
  rcases h'.lt_or_eq with hu | rfl
  · have hu₀ := (Nat.cast_nonneg _).trans h
    have hl := Nat.le_floor h
    have hr := (Nat.floor_lt hu₀).mpr hu
    have ht : u - ⌊u⌋₊ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le hu₀), by linarith [Nat.lt_floor_add_one u]⟩
    rw [forestContour_def, linearInterpolate_def, ← smul_eq_mul, ← Real.dist_eq,
      ← Metric.mem_closedBall]
    apply (convex_closedBall _ _).add_smul_sub_mem _ _ ht
    · rw [Metric.mem_closedBall, Real.dist_eq]
      exact abs_forestContourSeq_sub_forestHeight_le hl hr.le
    · rw [Metric.mem_closedBall, Real.dist_eq]
      exact abs_forestContourSeq_sub_forestHeight_le (by omega) hr
  · simp

end TauCeti
