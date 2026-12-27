/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Multiset.Sort
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.Order.Group.List
import TauCeti.Data.List.Zip
import TauCeti.Data.Multiset.Sort

/-!
# Cyclic gaps of angles

Angles `θ₁ ≤ ⋯ ≤ θ_N` in one half-open period of length `2π` cut the circle into `N` arcs. Their
lengths are the *cyclic gaps* `θ₂ - θ₁, …, θ_N - θ_{N-1}` together with the wrap-around gap
`θ₁ + 2π - θ_N`. Repeated angles are kept, so they give zero gaps. The gaps are defined by the same
formula for arbitrary reals, but outside one period they need not be arc lengths, and the
wrap-around gap can be negative. For angles in one period, these gaps are the input to the
nearest-neighbour spacing statistics of eigenangles, as used by Lipnowski and Tsimerman to compare
the Frobenius eigenangles of abelian varieties over finite fields with random-matrix laws.

`List.cyclicGaps l` is the list of these gaps for a list `l`, in the order of `l`, and
`Multiset.cyclicGaps θ` applies it to the sorted list of a multiset of angles.

## Main results

* `List.cyclicGaps_of_ne_nil`, `List.getElem_cyclicGaps`: the gaps of a nonempty list are the
  differences of its consecutive entries, closed up by the wrap-around gap.
* `List.sum_cyclicGaps`, `Multiset.sum_cyclicGaps`: the gaps of a nonempty family add up to `2π`.
* `Multiset.nonneg_of_mem_cyclicGaps`: if no two angles are more than `2π` apart, every gap is
  nonnegative.
* `Multiset.card_sub_card_toFinset_le_count_zero_cyclicGaps`: each repetition of an angle gives
  a zero gap.
* `Multiset.count_zero_cyclicGaps`: if any two angles are less than `2π` apart, as for angles in
  one half-open period, the number of zero gaps is the number of angles minus the number of
  distinct angles.

## References

* M. Lipnowski and J. Tsimerman, *How large is A_g(𝔽_q)?*, Duke Math. J. 167 (2018);
  arXiv:1511.02212v1, proof of Corollary 5.14.
-/

public section

open Real

namespace List

/-- The **cyclic gaps** of a list `[θ₁, …, θ_N]` of reals read as angles: the consecutive
differences `θ₂ - θ₁, …, θ_N - θ_{N-1}` followed by the wrap-around gap `θ₁ + 2π - θ_N`. Zero
gaps are kept, and the empty list has no gaps. For a sorted list of angles in one half-open period
these are the lengths of the arcs into which the angles cut the circle. -/
noncomputable def cyclicGaps : List ℝ → List ℝ
  | [] => []
  | a :: l => zipWith (· - ·) (l ++ [a + 2 * π]) (a :: l)

@[simp]
theorem cyclicGaps_nil : ([] : List ℝ).cyclicGaps = [] :=
  (rfl)

/-- The cyclic gaps of a list with first entry `a` are the differences of its consecutive entries,
closed up by `a + 2π`. -/
@[simp]
theorem cyclicGaps_cons (a : ℝ) (l : List ℝ) :
    (a :: l).cyclicGaps = zipWith (· - ·) (l ++ [a + 2 * π]) (a :: l) :=
  (rfl)

/-- The cyclic gaps of a nonempty list are the differences of its consecutive entries, closed up
by its first entry shifted by `2π`. -/
theorem cyclicGaps_of_ne_nil {l : List ℝ} (hl : l ≠ []) :
    l.cyclicGaps = zipWith (· - ·) (l.tail ++ [l.head hl + 2 * π]) l := by
  obtain ⟨a, l, rfl⟩ := exists_cons_of_ne_nil hl
  exact cyclicGaps_cons a l

/-- The gap at index `i` is the difference from the `i`-th entry to the next one, or for the last
index the wrap-around gap from the last entry to the first one shifted by `2π`. -/
theorem getElem_cyclicGaps {l : List ℝ} (hl : l ≠ []) {i : ℕ} (hi : i < l.cyclicGaps.length) :
    l.cyclicGaps[i] = (if h : i + 1 < l.length then l[i + 1] else l.head hl + 2 * π) -
      l[i]'(by cases l <;> simp_all [cyclicGaps]) := by
  simp_rw [cyclicGaps_of_ne_nil hl]
  rw [getElem_zipWith_sub_tail_append_singleton]

/-- A single angle leaves one gap, the full circle. -/
theorem cyclicGaps_singleton (a : ℝ) : [a].cyclicGaps = [2 * π] := by
  simp

/-- A list has as many cyclic gaps as entries. -/
@[simp]
theorem length_cyclicGaps (l : List ℝ) : l.cyclicGaps.length = l.length := by
  cases l with
  | nil => rfl
  | cons a l => simp [cyclicGaps]

@[simp]
theorem cyclicGaps_eq_nil_iff {l : List ℝ} : l.cyclicGaps = [] ↔ l = [] := by
  rw [← length_eq_zero_iff, length_cyclicGaps, length_eq_zero_iff]

/-- The cyclic gaps of a nonempty list add up to the full circle `2π`. -/
theorem sum_cyclicGaps {l : List ℝ} (hl : l ≠ []) : l.cyclicGaps.sum = 2 * π := by
  obtain ⟨a, l, rfl⟩ := exists_cons_of_ne_nil hl
  rw [cyclicGaps, sum_zipWith_sub_append_singleton_cons]
  ring

/-- The cyclic gaps of a sorted list are nonnegative as soon as no entry exceeds another by more
than `2π`. -/
theorem nonneg_of_mem_cyclicGaps {l : List ℝ} (hl : l.SortedLE)
    (h : ∀ x ∈ l, ∀ y ∈ l, x ≤ y + 2 * π) {g : ℝ} (hg : g ∈ l.cyclicGaps) : 0 ≤ g := by
  rcases eq_or_ne l [] with rfl | hne
  · simp at hg
  rw [cyclicGaps_of_ne_nil hne] at hg
  exact nonneg_of_mem_zipWith_sub_tail_append_singleton hl
    (fun x hx ↦ h x hx _ (head_mem hne)) hg

/-- A sorted list has at least as many zero cyclic gaps as it has entries beyond the first copy of
each distinct entry: each repetition gives a zero gap. -/
theorem length_sub_length_dedup_le_count_zero_cyclicGaps {l : List ℝ} (hl : l.SortedLE) :
    l.length - l.dedup.length ≤ l.cyclicGaps.count 0 := by
  rcases eq_or_ne l [] with rfl | hne
  · simp
  rw [cyclicGaps_of_ne_nil hne]
  exact length_sub_length_dedup_le_count_zero_zipWith_sub_tail_append_singleton _ hl

/-- If any two entries of a sorted list are less than `2π` apart, its zero cyclic gaps number its
entries minus its distinct entries: the wrap-around gap is then positive. -/
theorem count_zero_cyclicGaps {l : List ℝ} (hl : l.SortedLE)
    (h : ∀ x ∈ l, ∀ y ∈ l, x < y + 2 * π) :
    l.cyclicGaps.count 0 = l.length - l.dedup.length := by
  rcases eq_or_ne l [] with rfl | hne
  · simp
  rw [cyclicGaps_of_ne_nil hne]
  exact count_zero_zipWith_sub_tail_append_singleton hl fun x hx ↦ h x hx _ (head_mem hne)

end List

namespace Multiset

/-- The **cyclic gaps** of a multiset of angles: the cyclic gaps `List.cyclicGaps` of its entries
sorted in increasing order, with multiplicity. For angles in one half-open period of length `2π`
these are the lengths of the arcs into which the angles cut the circle, listed counterclockwise
from the smallest angle and ending with the wrap-around gap. -/
noncomputable def cyclicGaps (θ : Multiset ℝ) : List ℝ :=
  (θ.sort (· ≤ ·)).cyclicGaps

theorem cyclicGaps_def (θ : Multiset ℝ) : θ.cyclicGaps = (θ.sort (· ≤ ·)).cyclicGaps :=
  (rfl)

@[simp]
theorem cyclicGaps_zero : (0 : Multiset ℝ).cyclicGaps = [] := by
  simp [cyclicGaps_def]

/-- A single angle leaves one gap, the full circle. -/
@[simp]
theorem cyclicGaps_singleton (a : ℝ) : ({a} : Multiset ℝ).cyclicGaps = [2 * π] := by
  simp [cyclicGaps_def]

/-- A multiset of angles has as many cyclic gaps as entries, counted with multiplicity. -/
@[simp]
theorem length_cyclicGaps (θ : Multiset ℝ) : θ.cyclicGaps.length = card θ := by
  simp [cyclicGaps_def]

@[simp]
theorem cyclicGaps_eq_nil_iff {θ : Multiset ℝ} : θ.cyclicGaps = [] ↔ θ = 0 := by
  rw [← List.length_eq_zero_iff, length_cyclicGaps, card_eq_zero]

/-- The cyclic gaps of a nonempty multiset of angles add up to the full circle `2π`. -/
theorem sum_cyclicGaps {θ : Multiset ℝ} (hθ : θ ≠ 0) : θ.cyclicGaps.sum = 2 * π :=
  List.sum_cyclicGaps fun h ↦ hθ (by simpa [h] using (sort_eq θ (· ≤ ·)).symm)

/-- If no angle exceeds another by more than `2π`, for instance if all angles lie in one closed
period, then every cyclic gap is nonnegative. -/
theorem nonneg_of_mem_cyclicGaps {θ : Multiset ℝ} (h : ∀ x ∈ θ, ∀ y ∈ θ, x ≤ y + 2 * π)
    {g : ℝ} (hg : g ∈ θ.cyclicGaps) : 0 ≤ g :=
  List.nonneg_of_mem_cyclicGaps (sortedLE_sort θ)
    (fun x hx y hy ↦ h x ((mem_sort _).mp hx) y ((mem_sort _).mp hy)) hg

/-- A multiset of angles has at least as many zero cyclic gaps as it has entries beyond the first
copy of each distinct angle: each repetition of an angle gives a zero gap. -/
theorem card_sub_card_toFinset_le_count_zero_cyclicGaps (θ : Multiset ℝ) :
    card θ - θ.toFinset.card ≤ θ.cyclicGaps.count 0 := by
  simpa [cyclicGaps_def, card_toFinset] using
    List.length_sub_length_dedup_le_count_zero_cyclicGaps (sortedLE_sort θ)

/-- If any two angles are less than `2π` apart, for instance if all angles lie in one half-open
period, then the zero cyclic gaps number the angles minus the distinct angles: each repetition of
an angle gives one zero gap, and the wrap-around gap is positive. -/
theorem count_zero_cyclicGaps {θ : Multiset ℝ} (h : ∀ x ∈ θ, ∀ y ∈ θ, x < y + 2 * π) :
    θ.cyclicGaps.count 0 = card θ - θ.toFinset.card := by
  simpa [cyclicGaps_def, card_toFinset] using
    List.count_zero_cyclicGaps (sortedLE_sort θ) (by simpa using h)

end Multiset
