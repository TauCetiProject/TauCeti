/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Sort
import TauCeti.Algebra.BigOperators.Group.List

/-!
# Products along an antitone sequence, regrouped by the values

An antitone sequence `d : Fin r → α` takes each value `a` on a block of consecutive positions,
which starts after the `#{i | a < d i}` positions with a larger value and has length
`#{i | d i = a}`. So a product of terms `F (d k) k` depending on the value at `k` and on the
position `k` is the product over the values `a`, and over the offsets `j` in the block of `a`, of
`F a (#{i | a < d i} + j)`.

## Main results

* `Antitone.prod_univ_eq_prod_image`, `Antitone.sum_univ_eq_sum_image`: the regrouping.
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
