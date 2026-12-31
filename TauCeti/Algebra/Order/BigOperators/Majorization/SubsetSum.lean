/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization.RobinHood

/-!
# Majorization and lower bounds for subset sums

For vectors `x` and `y` with the same total, `x` is majorized by `y` exactly when every subset sum
`∑ i ∈ s, x i` is at least some subset sum of `y` of the same size. This file uses this form to
decide when a transfer that raises `x` keeps it below `y`.

It also contains an exchange argument. Fix `x`, `y` and an amount `d`, and call a subset `s`
*tight* if `∑ i ∈ s, x i - d` is smaller than all subset sums of `y` of the same size. A tight
subset that contains `j` and not `i` is an obstruction to transferring the amount `d` from `j` to
`i`. Suppose that the sums of a vector `c`, with values in any commutative group, vanish on all
tight subsets. Let `U` be a set of indices. If there is an obstruction for a largest coordinate
inside `U` and a smallest one outside `U`, then the sum of `c` over `U` vanishes.

## Main results

* `TauCeti.exists_card_eq_forall_sum_le`: a subset sum of given size is minimal on some subset.
* `TauCeti.majorizes_iff_forall_exists_sum_le`: majorization through lower bounds of subset sums.
* `TauCeti.Majorizes.robinHood_of_forall_exists_sum_le`: a criterion for a transfer to stay below
  `y`.
* `TauCeti.sum_eq_zero_of_forall_lt_sum`: the exchange argument.
-/

public section

open Finset

namespace TauCeti

/-- Among the finsets of the size of `s` there is one on which the sum of `y` is minimal. -/
theorem exists_card_eq_forall_sum_le {ι M : Type*} [Finite ι] [AddCommMonoid M] [LinearOrder M]
    (y : ι → M) (s : Finset ι) :
    ∃ t : Finset ι, #t = #s ∧ ∀ t' : Finset ι, #t' = #s → ∑ i ∈ t, y i ≤ ∑ i ∈ t', y i := by
  have := Fintype.ofFinite ι
  simpa using exists_min_image (powersetCard #s univ) (fun t ↦ ∑ i ∈ t, y i) ⟨s, by simp⟩

variable {ι M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
  {x y : ι → M}

/-- **Majorization through lower bounds of subset sums**: `x ≺ y` means that the totals agree and
that every subset sum of `x` is at least some subset sum of `y` of the same size. -/
theorem majorizes_iff_forall_exists_sum_le [Fintype ι] :
    Majorizes x y ↔ ∑ i, x i = ∑ i, y i ∧
      ∀ s : Finset ι, ∃ t : Finset ι, #t = #s ∧ ∑ i ∈ t, y i ≤ ∑ i ∈ s, x i := by
  rw [← majorizes_neg_iff, majorizes_iff]
  simp only [Pi.neg_apply, sum_neg_distrib, neg_inj]
  refine and_congr_right fun hsum ↦ ⟨fun h s ↦ ?_, fun h i ↦ maxSubsetSum_le_iff.mpr fun s hs ↦ ?_⟩
  · rcases (card_le_univ s).lt_or_eq with hs | hs
    · obtain ⟨t, ht, hle⟩ := le_maxSubsetSum_iff.mp
        ((sum_le_maxSubsetSum (i := ⟨#s, hs⟩) (a := -x) rfl).trans (h _))
      exact ⟨t, ht, by simpa using hle⟩
    · rw [card_eq_iff_eq_univ] at hs
      exact ⟨univ, by rw [hs], by rw [hs, hsum]⟩
  · obtain ⟨t, ht, hle⟩ := h s
    exact le_maxSubsetSum_iff.mpr ⟨t, ht.trans hs, by simpa using hle⟩

/-- Let `x ≺ y` and `0 ≤ d`. If every subset sum of `x` over a set that contains `i` and not `j`
exceeds some subset sum of `y` of the same size by at least `d`, then `x` stays below `y` when the
amount `d` is transferred from `i` to `j`. -/
theorem Majorizes.robinHood_of_forall_exists_sum_le [Fintype ι] [DecidableEq ι] (h : Majorizes x y)
    {i j : ι} {d : M} (hd : 0 ≤ d)
    (hs : ∀ s : Finset ι, i ∈ s → j ∉ s → ∃ t : Finset ι, #t = #s ∧
      ∑ l ∈ t, y l ≤ ∑ l ∈ s, x l - d) :
    Majorizes (robinHood x i j d) y := by
  have hsum (s : Finset ι) : ∑ l ∈ s, robinHood x i j d l =
      ∑ l ∈ s, x l - (if i ∈ s then d else 0) + if j ∈ s then d else 0 := by
    simp [robinHood_def, sum_add_distrib, sum_sub_distrib, sum_pi_single']
  rw [majorizes_iff_forall_exists_sum_le] at h ⊢
  refine ⟨by rw [sum_robinHood, h.1], fun s ↦ ?_⟩
  obtain ⟨t, ht, hle⟩ := h.2 s
  rw [hsum]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
  · exact ⟨t, ht, by simpa [hi, hj] using hle⟩
  · simpa [hi, hj] using hs s hi hj
  · exact ⟨t, ht, by simpa [hi, hj] using hle.trans (le_add_of_nonneg_right hd)⟩
  · exact ⟨t, ht, by simpa [hi, hj] using hle⟩

/-- The exchange argument for a single vector `z` and a bound `e`: if the sum of `c` vanishes on all
subsets on which the sum of `z` is below `e`, then it vanishes on `U`. -/
private theorem sum_eq_zero_of_forall_sum_lt [Finite ι] {G : Type*} [AddCommGroup G] {c : ι → G}
    {z : ι → M} {e : M} (hc : ∀ s : Finset ι, ∑ l ∈ s, z l < e → ∑ l ∈ s, c l = 0)
    {U : Finset ι} {i j : ι} (hiU : ∀ l ∉ U, z i ≤ z l) (hjU : ∀ l ∈ U, z l ≤ z j)
    {s : Finset ι} (hjs : j ∈ s) (his : i ∉ s) (hs : ∑ l ∈ s, z l < e) :
    ∑ l ∈ U, c l = 0 := by
  classical
  have := Fintype.ofFinite ι
  -- The sum of `z` over the set `L` of nonpositive coordinates is the least one.
  let L := univ.filter fun l ↦ z l ≤ 0
  have hL {l : ι} : l ∈ L ↔ z l ≤ 0 := by simp [L]
  have key (t : Finset ι) (ht : ∀ l ∈ t, l ∉ s → z l ≤ 0) (ht' : ∀ l ∈ s, l ∉ t → 0 ≤ z l) :
      ∑ l ∈ t, z l < e := by
    refine lt_of_le_of_lt ?_ hs
    rw [← sum_inter_add_sum_sdiff t s, ← sum_inter_add_sum_sdiff s t, inter_comm t s]
    refine add_le_add_right ?_ _
    exact (sum_nonpos fun l hl ↦ ht l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2).trans
      (sum_nonneg fun l hl ↦ ht' l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2)
  have hcL : ∑ l ∈ L, c l = 0 :=
    hc L (key L (fun l hl _ ↦ hL.mp hl) fun l _ hl ↦ (not_le.mp (hL.not.mp hl)).le)
  -- `c` vanishes at the elements of `L` outside `U`, and at the elements of `U` outside `L`.
  have hLU : ∑ l ∈ L \ U, c l = 0 := sum_eq_zero fun l hl ↦ by
    obtain ⟨hlL, hlU⟩ := mem_sdiff.mp hl
    have hi : i ∈ L := hL.mpr ((hiU l hlU).trans (hL.mp hlL))
    have hlt : ∑ l' ∈ L.erase l, z l' < e := by
      refine lt_of_le_of_lt ?_ (key (L.erase i) (fun l' hl' _ ↦ hL.mp (mem_of_mem_erase hl'))
        fun l' hl' h ↦ ?_)
      · rw [sum_erase_eq_sub hlL, sum_erase_eq_sub hi]
        exact sub_le_sub_left (hiU l hlU) _
      · have hne : l' ≠ i := fun h' ↦ his (h' ▸ hl')
        exact (not_le.mp fun h' ↦ h (mem_erase.mpr ⟨hne, hL.mpr h'⟩)).le
    simpa [sum_erase_eq_sub hlL, hcL] using hc _ hlt
  have hUL : ∑ l ∈ U \ L, c l = 0 := sum_eq_zero fun l hl ↦ by
    obtain ⟨hlU, hlL⟩ := mem_sdiff.mp hl
    have hjL : j ∉ L := fun h ↦ hlL (hL.mpr ((hjU l hlU).trans (hL.mp h)))
    have hlt : ∑ l' ∈ insert l L, z l' < e := by
      refine lt_of_le_of_lt ?_ (key (insert j L) (fun l' hl' h ↦ ?_) fun l' _ h ↦ ?_)
      · rw [sum_insert hlL, sum_insert hjL]
        gcongr
        exact hjU l hlU
      · rcases mem_insert.mp hl' with rfl | hl'
        · exact absurd hjs h
        · exact hL.mp hl'
      · exact (not_le.mp fun h' ↦ h (mem_insert_of_mem (hL.mpr h'))).le
    simpa [sum_insert hlL, hcL] using hc _ hlt
  have h := sum_inter_add_sum_sdiff L U c
  rw [hLU, add_zero, hcL] at h
  rw [← sum_inter_add_sum_sdiff U L, hUL, add_zero, inter_comm, h]

/-- **An exchange argument for tight subsets.** Let `x`, `y` be vectors and `d` an amount. Suppose
that the sum of `c` vanishes on every subset `s` for which `∑ l ∈ s, x l - d` is smaller than all
subset sums of `y` of size `#s`. Let `U` be a set of indices, `x i` at most all
coordinates of `x` outside `U`, and `x j` at least all coordinates in `U`. If one of these subsets
contains `j` and not `i`, then the sum of `c` over `U` vanishes. -/
theorem sum_eq_zero_of_forall_lt_sum [Finite ι] {G : Type*} [AddCommGroup G]
    {c : ι → G} {d : M}
    (hc : ∀ s : Finset ι, (∀ t : Finset ι, #t = #s → ∑ l ∈ s, x l - d < ∑ l ∈ t, y l) →
      ∑ l ∈ s, c l = 0) {U : Finset ι} {i j : ι} (hiU : ∀ l ∉ U, x i ≤ x l)
    (hjU : ∀ l ∈ U, x l ≤ x j) {s : Finset ι} (hjs : j ∈ s) (his : i ∉ s)
    (hs : ∀ t : Finset ι, #t = #s → ∑ l ∈ s, x l - d < ∑ l ∈ t, y l) : ∑ l ∈ U, c l = 0 := by
  have := Fintype.ofFinite ι
  -- A level `a` for `y` bounds its subset sums of all sizes, and this is sharp for the size of `s`.
  obtain ⟨a, ha⟩ := exists_sum_max_sub_add_eq_maxSubsetSum
    ⟨#s, (card_lt_univ_of_notMem his)⟩ (-y)
  set K := ∑ l, max ((-y) l - a) 0
  have hle (t : Finset ι) : -(K + #t • a) ≤ ∑ l ∈ t, y l := by
    have h : ∑ l ∈ t, ((-y) l - a) ≤ K :=
      (sum_le_sum fun l _ ↦ le_max_left _ _).trans
        (sum_le_univ_sum_of_nonneg fun l ↦ le_max_right _ _)
    rw [sum_sub_distrib, sum_const, sub_le_iff_le_add] at h
    simpa using neg_le_neg h
  have hsum (t : Finset ι) : ∑ l ∈ t, (x l + a) = ∑ l ∈ t, x l + #t • a := by
    rw [sum_add_distrib, sum_const]
  refine sum_eq_zero_of_forall_sum_lt (z := fun l ↦ x l + a) (e := d - K) (i := i) (j := j)
    (fun t ht ↦ hc t fun t' ht' ↦ ?_) (fun l hl ↦ by simpa using hiU l hl)
    (fun l hl ↦ by simpa using hjU l hl) hjs his ?_
  · refine lt_of_lt_of_le ?_ (hle t')
    rw [hsum, ← sub_pos] at ht
    rw [ht', ← sub_pos]
    convert ht using 1
    abel
  · obtain ⟨t, ht, hta⟩ := exists_sum_eq_maxSubsetSum ⟨#s, card_lt_univ_of_notMem his⟩ (-y)
    have h := hs t ht
    rw [← ha, Pi.neg_def, sum_neg_distrib, neg_eq_iff_eq_neg] at hta
    rw [hta] at h
    rw [hsum]
    rw [← sub_pos] at h ⊢
    convert h using 1
    simp only
    abel

end TauCeti
