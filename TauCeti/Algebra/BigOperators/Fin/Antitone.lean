/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.List.Sort
import TauCeti.Algebra.BigOperators.Group.List

/-!
# Sums and products along an antitone sequence

An antitone sequence `d : Fin r → α` takes each value `a` on a block of consecutive positions,
which starts after the `#{i | a < d i}` positions with a larger value and has length
`#{i | d i = a}`. So a product of terms `F (d k) k` depending on the value at `k` and on the
position `k` is the product over the values `a`, and over the offsets `j` in the block of `a`, of
`F a (#{i | a < d i} + j)`.

For a nonnegative antitone sequence, deleting the first `k` terms leaves the smallest sum among all
ways of deleting at most `k` terms.

## Main results

* `Antitone.prod_univ_eq_prod_image`, `Antitone.sum_univ_eq_sum_image`: the regrouping.
* `Antitone.sum_filter_le_sum_compl`: the sum over the indices from `k` on is at most the sum over
  the complement of any set of at most `k` indices.
-/

public section

open Finset

variable {α M : Type*} [LinearOrder α] [CommMonoid M]

/-- **Regrouping a product along an antitone sequence by the values.** For `d : Fin r → α`
antitone, the product of the `F (d k) k` is the product, over the values `a` of `d` and the
offsets `j < #{i | d i = a}`, of the `F a (#{i | a < d i} + j)`. -/
@[to_additive /-- **Regrouping a sum along an antitone sequence by the values.** For
`d : Fin r → α` antitone, the sum of the `F (d k) k` is the sum, over the values `a` of `d` and the
offsets `j < #{i | d i = a}`, of the `F a (#{i | a < d i} + j)`. -/]
theorem Antitone.prod_univ_eq_prod_image {r : ℕ} {d : Fin r → α} (hd : Antitone d)
    (F : α → ℕ → M) :
    ∏ k, F (d k) k = ∏ a ∈ univ.image d, ∏ j ∈ range #{i | d i = a}, F a (#{i | a < d i} + j) := by
  have hle (a : α) : #{i | a ≤ d i} = #{i | a < d i} + #{i | d i = a} := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun i _ h h' ↦ h.ne' h'), ← filter_or]
    simp only [le_iff_lt_or_eq, eq_comm]
  have h := hd.sortedGE_ofFn.prod_countP_sub_eq_prod_count fun a t ↦ F a (#{i | a ≤ d i} - t)
  rw [← (finCongr (List.length_ofFn (f := d))).symm.prod_comp] at h
  simp only [finCongr_symm, finCongr_apply, Fin.getElem_fin, Fin.val_cast, List.getElem_ofFn,
    Fin.eta, List.countP_ofFn, decide_eq_true_eq, List.count_ofFn] at h
  calc ∏ k, F (d k) k
      = ∏ k, F (d k) (#{i | d k ≤ d i} - (#{i | d k ≤ d i} - k)) := by
        refine prod_congr rfl fun k _ ↦ ?_
        have hk : (k : ℕ) < #{i | d k ≤ d i} :=
          (Fin.lt_card_filter_univ_iff_apply_of_imp _ fun i j hij hi ↦ hi.trans (hd hij)).2 le_rfl
        rw [Nat.sub_sub_self hk.le]
    _ = ∏ a ∈ (List.ofFn d).toFinset, ∏ j ∈ range #{i | d i = a},
          F a (#{i | a ≤ d i} - (j + 1)) := h
    _ = ∏ a ∈ univ.image d, ∏ j ∈ range #{i | d i = a}, F a (#{i | a < d i} + j) := by
        refine prod_congr (by ext; simp) fun a _ ↦ ?_
        rw [← prod_range_reflect]
        refine prod_congr rfl fun j hj ↦ ?_
        rw [mem_range] at hj
        rw [hle]
        congr 1
        omega

/-- For a nonnegative antitone tuple, the sum over the indices from `k` on is at most the sum over
the complement of a set of at most `k` indices. -/
theorem Antitone.sum_filter_le_sum_compl {M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] {n : ℕ} {f : Fin n → M} (hf : Antitone f) (hf0 : 0 ≤ f) {k : ℕ}
    {s : Finset (Fin n)} (hs : #s ≤ k) :
    ∑ i with k ≤ i.val, f i ≤ ∑ i ∈ sᶜ, f i := by
  -- The indices from `k` on that lie outside `s` contribute to both sides. The remaining indices on
  -- the left are at most as many as those on the right, and `f k` separates the two sets of values.
  have key : ∑ i ∈ s with k ≤ i.val, f i ≤ ∑ i ∈ sᶜ with ¬k ≤ i.val, f i := by
    rcases lt_or_ge k n with hk | hk
    · have hcard : #{i ∈ s | k ≤ i.val} ≤ #{i ∈ sᶜ | ¬k ≤ i.val} := by
        have hP : #{i : Fin n | i.val < k} = k := by
          rw [Fin.card_filter_val_lt, min_eq_right hk.le]
        calc #{i ∈ s | k ≤ i.val} ≤ #(s \ ({i | i.val < k} : Finset (Fin n))) :=
              card_le_card fun i hi ↦ by simpa using hi
          _ ≤ #(({i | i.val < k} : Finset (Fin n)) \ s) :=
              card_sdiff_le_card_sdiff_iff.2 (hs.trans_eq hP.symm)
          _ ≤ #{i ∈ sᶜ | ¬k ≤ i.val} := card_le_card fun i hi ↦ by simpa [and_comm] using hi
      calc ∑ i ∈ s with k ≤ i.val, f i ≤ #{i ∈ s | k ≤ i.val} • f ⟨k, hk⟩ :=
            sum_le_card_nsmul _ _ _ fun i hi ↦ hf (Fin.le_def.2 (mem_filter.1 hi).2)
        _ ≤ #{i ∈ sᶜ | ¬k ≤ i.val} • f ⟨k, hk⟩ := nsmul_le_nsmul_left (hf0 _) hcard
        _ ≤ ∑ i ∈ sᶜ with ¬k ≤ i.val, f i :=
            card_nsmul_le_sum _ _ _ fun i hi ↦
              hf (Fin.le_def.2 (not_le.1 (mem_filter.1 hi).2).le)
    · have hempty : ({i ∈ s | k ≤ i.val} : Finset (Fin n)) = ∅ :=
        filter_eq_empty_iff.2 fun i _ ↦ (i.isLt.trans_le hk).not_ge
      rw [hempty, sum_empty]
      exact sum_nonneg fun i _ ↦ hf0 i
  calc ∑ i with k ≤ i.val, f i = ∑ i ∈ s with k ≤ i.val, f i + ∑ i ∈ sᶜ with k ≤ i.val, f i := by
        simp only [sum_filter, sum_add_sum_compl]
    _ ≤ ∑ i ∈ sᶜ with ¬k ≤ i.val, f i + ∑ i ∈ sᶜ with k ≤ i.val, f i := add_le_add key le_rfl
    _ = ∑ i ∈ sᶜ, f i := by rw [add_comm, sum_filter_add_sum_filter_not]
