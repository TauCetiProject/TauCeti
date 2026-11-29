/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Fractional covers of finite set systems

A fractional cover assigns a nonnegative weight to each member of an indexed family of finite
sets. Every element in the union must receive total weight at least one. An ordinary cover
gives a fractional cover of the same cost by taking its indicator.

Weak duality bounds the total price of the elements by the cost of any fractional cover,
provided the prices are nonnegative and the elements of each set cost at most its budget.
This is the price bound used in the analysis of greedy set cover.

Let every element lie in at most `f` sets and let the costs be nonnegative. Then the sets `i`
with `1 ≤ f * x i` form a cover whose cost is at most `f` times the cost of the fractional
cover `x` (Hochbaum). For prices as in weak duality, call a set tight when its elements cost
exactly its budget. If every element lies in at most `f` tight sets, then the tight sets have
total cost at most `f` times the total price, and thus at most `f` times the cost of every
fractional cover (Bar-Yehuda and Even).

## Main statements

* `TauCeti.IsFractionalCover.sum_le_sum_mul`: weak duality.
* `TauCeti.exists_one_le_mul_and_mem`: an element that lies in at least one and at most `f`
  sets, with total weight at least one on these sets, lies in a set `i` with `1 ≤ f * x i`.
* `TauCeti.IsFractionalCover.finsum_cost_le_mul_of_card_le`: rounding by frequency, for
  nonnegative costs.
* `TauCeti.finsum_tight_cost_le_mul_sum`: the tight sets of a pricing cost at most `f` times the
  total price.
* `TauCeti.IsFractionalCover.finsum_tight_cost_le_mul`: the tight sets of a pricing cost at most
  `f` times the cost of a fractional cover.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, §1.3 to §1.5,
  pp. 19 to 24 (rounding by frequency: Lemma 1.5 and Theorem 1.6; weak duality: §1.4, p. 21;
  the pricing bound: proof of Theorem 1.8, p. 22).
-/

public section

namespace TauCeti

open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Nonnegative weights on the sets of `S` form a fractional cover if the weights of the sets
containing each element of the system sum to at least one. -/
@[mk_iff]
structure IsFractionalCover (S : ι → Finset α) (x : ι → ℝ) : Prop where
  /-- Each set has nonnegative weight, including an empty set. -/
  nonneg (i : ι) : 0 ≤ x i
  /-- Every element in a member of the family receives total weight at least one. -/
  one_le_sum (j : ι) (e : α) (he : e ∈ S j) : 1 ≤ ∑ i with e ∈ S i, x i

variable {S : ι → Finset α} {x c : ι → ℝ}

/-- When all sets are empty, the fractional covers are exactly the nonnegative weights. -/
@[simp] theorem isFractionalCover_empty_iff :
    IsFractionalCover (fun _ : ι ↦ (∅ : Finset α)) x ↔ ∀ i, 0 ≤ x i := by
  simp [isFractionalCover_iff]

/-- The indicator of a set of indices is a fractional cover exactly when the selected sets
cover every element of the system. -/
@[simp] theorem isFractionalCover_indicator_one_iff {J : Set ι} :
    IsFractionalCover S (J.indicator 1) ↔ ∀ j, ∀ e ∈ S j, ∃ i ∈ J, e ∈ S i := by
  classical
  have hnonneg (i : ι) : 0 ≤ J.indicator (1 : ι → ℝ) i :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i
  rw [isFractionalCover_iff, and_iff_right hnonneg]
  simp [Set.indicator_apply, Nat.one_le_cast, Finset.Nonempty, and_comm]

/-- Every cover has a fractional cover of the same cost. Thus a bound valid for every
fractional cover applies to every ordinary cover, even for signed set costs. -/
theorem exists_isFractionalCover_sum_mul_eq {J : Set ι}
    (hJ : ∀ j, ∀ e ∈ S j, ∃ i ∈ J, e ∈ S i) (c : ι → ℝ) :
    ∃ x, IsFractionalCover S x ∧ ∑ i, c i * x i = ∑ᶠ i ∈ J, c i := by
  refine ⟨J.indicator 1, isFractionalCover_indicator_one_iff.mpr hJ, ?_⟩
  rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  simp only [← Set.indicator_mul_right, Pi.one_apply, mul_one]

/-- Weak duality for set cover. If the prices on the union are nonnegative and each set's
total price is within its budget, their sum is at most the cost of any fractional cover. -/
theorem IsFractionalCover.sum_le_sum_mul (hx : IsFractionalCover S x) {y : α → ℝ}
    (hy : ∀ e ∈ univ.biUnion S, 0 ≤ y e) (hc : ∀ i, ∑ e ∈ S i, y e ≤ c i) :
    ∑ e ∈ univ.biUnion S, y e ≤ ∑ i, c i * x i := by
  calc
    _ ≤ ∑ e ∈ univ.biUnion S, y e * (∑ i with e ∈ S i, x i) := by
      refine sum_le_sum fun e he ↦ ?_
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
      exact le_mul_of_one_le_right (hy e he) (hx.one_le_sum j e hj)
    _ = ∑ i, (∑ e ∈ S i, y e) * x i := by
      simp_rw [mul_sum, sum_mul]
      apply sum_comm'
      intro e i
      simp only [mem_filter, mem_univ, true_and, and_true]
      exact and_iff_right_of_imp fun he ↦ subset_biUnion_of_mem S (mem_univ i) he
    _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (hx.nonneg i)

/-- Rounding by frequency, for one element. If `e` lies in at most `f` sets of the system and
the sets that contain `e` have total weight at least one, then one of them has weight at least
`1 / f`, that is, `1 ≤ f * x i`. -/
theorem exists_one_le_mul_and_mem {f : ℕ} {e : α} (hx : 1 ≤ ∑ i with e ∈ S i, x i)
    (hf : #{i | e ∈ S i} ≤ f) :
    ∃ i, 1 ≤ f * x i ∧ e ∈ S i := by
  have hne : ({i | e ∈ S i} : Finset ι).Nonempty :=
    nonempty_of_sum_ne_zero (zero_lt_one.trans_le hx).ne'
  obtain ⟨i, hi, h⟩ := exists_le_of_sum_le (f := fun _ ↦ (1 : ℝ)) (g := fun i ↦ f * x i) hne
    (calc ∑ _ ∈ {i | e ∈ S i}, (1 : ℝ) = #{i | e ∈ S i} := by simp
      _ ≤ f * 1 := by rw [mul_one]; exact_mod_cast hf
      _ ≤ f * ∑ i with e ∈ S i, x i := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg f)
      _ = ∑ i with e ∈ S i, f * x i := mul_sum ..)
  exact ⟨i, h, by simpa using hi⟩

/-- Rounding by frequency (Hochbaum). Let every element lie in at most `f` sets of the system
and let the costs be nonnegative. Then the sets `i` of a fractional cover `x` with
`1 ≤ f * x i` cover every element of the system, and their total cost is at most `f` times the
cost of `x`. -/
theorem IsFractionalCover.finsum_cost_le_mul_of_card_le (hx : IsFractionalCover S x)
    (hc : ∀ i, 0 ≤ c i) {f : ℕ} (hf : ∀ e, #{i | e ∈ S i} ≤ f) :
    (∀ j, ∀ e ∈ S j, ∃ i, 1 ≤ f * x i ∧ e ∈ S i) ∧
      ∑ᶠ i ∈ {i | 1 ≤ f * x i}, c i ≤ f * ∑ i, c i * x i := by
  refine ⟨fun j e he ↦ exists_one_le_mul_and_mem (hx.one_le_sum j e he) (hf e), ?_⟩
  rw [← coe_filter_univ, finsum_mem_coe_finset, mul_sum]
  calc ∑ i with 1 ≤ f * x i, c i ≤ ∑ i with 1 ≤ f * x i, f * (c i * x i) :=
        sum_le_sum fun i hi ↦ by
          rw [mul_left_comm]
          exact le_mul_of_one_le_right (hc i) (mem_filter.mp hi).2
    _ ≤ ∑ i, f * (c i * x i) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦
          mul_nonneg (Nat.cast_nonneg f) (mul_nonneg (hc i) (hx.nonneg i))

/-- Pricing, the double counting step. Let `y` be nonnegative prices on the union, and call a
set tight when its elements cost exactly its budget. If every element lies in at most `f` tight
sets, then the tight sets have total cost at most `f` times the total price. -/
theorem finsum_tight_cost_le_mul_sum {f : ℕ} {y : α → ℝ}
    (hf : ∀ e, #{i | ∑ a ∈ S i, y a = c i ∧ e ∈ S i} ≤ f)
    (hy₀ : ∀ e ∈ univ.biUnion S, 0 ≤ y e) :
    ∑ᶠ i ∈ {i | ∑ e ∈ S i, y e = c i}, c i ≤ f * ∑ e ∈ univ.biUnion S, y e := by
  rw [← coe_filter_univ, finsum_mem_coe_finset, mul_sum]
  calc ∑ i with ∑ e ∈ S i, y e = c i, c i
        = ∑ i with ∑ e ∈ S i, y e = c i,
            ∑ e ∈ (univ.biUnion S).bipartiteAbove (fun i e ↦ e ∈ S i) i, y e := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [bipartiteAbove, filter_mem_eq_inter,
          inter_eq_right.mpr (subset_biUnion_of_mem S (mem_univ i)), (mem_filter.mp hi).2]
    _ = ∑ e ∈ univ.biUnion S,
          ∑ _ ∈ ({i | ∑ e ∈ S i, y e = c i} : Finset ι).bipartiteBelow (fun i e ↦ e ∈ S i) e,
            y e :=
        sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow _ _
    _ ≤ ∑ e ∈ univ.biUnion S, f * y e := by
        refine sum_le_sum fun e he ↦ ?_
        rw [sum_const, nsmul_eq_mul, bipartiteBelow, filter_filter]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf e) (hy₀ e he)

/-- Pricing (Bar-Yehuda and Even). Let `y` be nonnegative prices on the union under which the
elements of each set cost at most its budget, and call a set tight when its elements cost
exactly its budget. If every element lies in at most `f` tight sets, then the tight sets have
total cost at most `f` times the cost of any fractional cover. -/
theorem IsFractionalCover.finsum_tight_cost_le_mul (hx : IsFractionalCover S x) {f : ℕ}
    {y : α → ℝ} (hf : ∀ e, #{i | ∑ a ∈ S i, y a = c i ∧ e ∈ S i} ≤ f)
    (hy₀ : ∀ e ∈ univ.biUnion S, 0 ≤ y e) (hy : ∀ i, ∑ e ∈ S i, y e ≤ c i) :
    ∑ᶠ i ∈ {i | ∑ e ∈ S i, y e = c i}, c i ≤ f * ∑ i, c i * x i :=
  (finsum_tight_cost_le_mul_sum hf hy₀).trans
    (mul_le_mul_of_nonneg_left (hx.sum_le_sum_mul hy₀ hy) (Nat.cast_nonneg f))

end TauCeti
