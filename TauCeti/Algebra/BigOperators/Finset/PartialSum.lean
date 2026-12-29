/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Abel
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Fintype.Sort

/-!
# Finite partial sums

This file contains basic facts about finite partial sums.

## Main definitions

* `TauCeti.prefixSum k x`: the sum of the first `k` coordinates of a tuple `x : Fin n → M`.

## Main results

* `TauCeti.prefixSum_succ`, `TauCeti.prefixSum_of_le`: the recurrence for prefix sums, and the
  prefix sum of full length is the total sum.
* `TauCeti.sum_sub_prefixSum`, `TauCeti.sum_sub_sum_filter_le_filter_lt`: successive differences
  of a function of the prefix sums (or of initial-segment sums along an injective ranking)
  telescope.
* `TauCeti.eq_of_forall_prefixSum_eq`, `TauCeti.monotone_prefixSum`: a tuple is determined by its
  prefix sums, which are monotone in the length for nonnegative tuples.
* `TauCeti.eq_of_sum_eq_of_forall_prefixSum_eq`: a tuple of length `n + 1` is determined by its sum
  and its prefix sums of lengths `1, …, n`.
* `TauCeti.prefixSum_val_add_one_eq_sum_Iic`: the prefix sum of length `i + 1` is the sum over the
  indices up to `i`.
* `TauCeti.prefixSum_eq_sum_castLE`, `TauCeti.prefixSum_comp_rev`: up to `n`, prefix sums are sums
  over the first indices, and prefix sums of a reversed tuple are suffix sums.
* `TauCeti.prefixSum_comp_rev_eq_sum_sub`: a reversed prefix sum is the total minus the
  complementary prefix sum.
* `TauCeti.prefixSum_neg_comp_rev`: a prefix sum of the reversed, negated tuple is the
  complementary prefix sum minus the total.
* `TauCeti.prefixSum_sub_neg_comp_rev`: the complementary prefix sum of the reversed,
  negated tuple is the original prefix sum minus the total sum.
* `TauCeti.prod_filter_val_lt_eq_prod_range`, `TauCeti.sum_filter_val_lt_eq_sum_range`: the
  product (sum) of a sequence over the indices `i : Fin n` with `i < k` is its partial product
  (sum) over `range`, capped at `n`.
* `TauCeti.prefixSum_eq_sum_range`, `TauCeti.prefixSum_eq_sum_range_dite`: prefix sums of a
  sequence restricted to `Fin n` are its partial sums over `range`, capped at `n`, and prefix sums
  of a tuple equal the `range` sum padded with `0` beyond `n`.
* `TauCeti.prefixSum_comp_castLE`: prefix sums of the restriction of a tuple to its first `m`
  coordinates are its prefix sums, capped at `m`.
* `TauCeti.prefixSum_sum`, `TauCeti.prefixSum_sub`, `TauCeti.prefixSum_single`: prefix sums of
  finite sums and differences of tuples, and of a tuple supported at one coordinate.
* `TauCeti.prefixSum_sum_single_castSucc_sub_single_succ`: prefix sums of a combination
  `∑ᵢ cᵢ (eᵢ - eᵢ₊₁)` of consecutive coordinate differences.
* `TauCeti.map_prefixSum`, `Int.cast_prefixSum`, `TauCeti.prefixSum_smul`: additive monoid
  homomorphisms, integer casts and distributive scalar actions commute with prefix sums.
* `TauCeti.sum_smul_by_parts_prefixSum`, `TauCeti.sum_smul_by_parts_prefixSum_extend`: summation
  by parts, writing `∑ᵢ yᵢ • xᵢ` through the prefix sums of `x`.
* `TauCeti.prefixSum_le_of_sum_le`: a tuple with smaller total sum and larger tail has smaller
  prefix sums.
* `Antitone.sum_le_prefixSum`: the sum of an antitone tuple over a set of indices is at most its
  prefix sum of the same length.
* `Antitone.sum_filter_le_sum_compl`: for a nonnegative antitone tuple, the sum over the indices
  from `k` on is at most the sum over the complement of any set of at most `k` indices.
* `Antitone.sum_le_add_prefixSum`: for an antitone tuple, the sum over a set that contains `i` is
  at most the coordinate `i` plus the prefix sum of length one less than the size of the set.
* `TauCeti.eq_zero_of_forall_sum_Iic_eq_zero`: a function on a locally finite order whose sums
  over all lower intervals `Iic k` vanish is zero.
* `TauCeti.sum_range_ite_sum_le_le`: stopping a sum of nonnegative terms before its partial sums
  first exceed `δ ≥ 0` gives at most `δ`.
* `TauCeti.exists_sum_Iio_le_and_lt_sum_Iic`: the partial sums over a finite linear order cross
  every nonnegative level below the total.
-/

public section

namespace TauCeti

open Finset

section PrefixSum

variable {M : Type*} [AddCommMonoid M] {n : ℕ}

/-- The prefix sum `∑_{i < k} x i` of the first `k` coordinates of `x`. For `n ≤ k` it is the
sum of all coordinates. -/
def prefixSum (k : ℕ) (x : Fin n → M) : M :=
  ∑ i : Fin n with i.val < k, x i

/-- The defining formula of `prefixSum` as a filtered sum. -/
theorem prefixSum_def (k : ℕ) (x : Fin n → M) :
    prefixSum k x = ∑ i : Fin n with i.val < k, x i := by
  rw [prefixSum]

@[simp]
theorem prefixSum_zero (x : Fin n → M) : prefixSum 0 x = 0 := by
  simp [prefixSum]

@[simp]
theorem prefixSum_zero_right (k : ℕ) : prefixSum k (0 : Fin n → M) = 0 := by
  simp [prefixSum]

/-- Each further coordinate adds its value to the prefix sum. -/
theorem prefixSum_succ {k : ℕ} (hk : k < n) (x : Fin n → M) :
    prefixSum (k + 1) x = prefixSum k x + x ⟨k, hk⟩ := by
  have hfilter : univ.filter (fun i : Fin n => (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (univ.filter fun i : Fin n => (i : ℕ) < k) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [prefixSum, prefixSum, hfilter, sum_insert (by simp), add_comm]

/-- The prefix sum of length one is the first coordinate. -/
@[simp]
theorem prefixSum_one (x : Fin (n + 1) → M) : prefixSum 1 x = x 0 := by
  rw [prefixSum_succ n.succ_pos, prefixSum_zero, zero_add, Fin.mk_zero]

/-- A prefix sum of length at least `n` is the total sum. -/
theorem prefixSum_of_le {k : ℕ} (hk : n ≤ k) (x : Fin n → M) : prefixSum k x = ∑ i, x i := by
  rw [prefixSum, filter_true_of_mem fun i _ ↦ i.isLt.trans_le hk]

/-- Successive differences of a function of the prefix sums telescope. -/
theorem sum_sub_prefixSum {G : Type*} [AddCommGroup G] (F : M → G) (k : ℕ) (x : Fin n → M) :
    ∑ i : Fin n with i.val < k, (F (prefixSum (i.val + 1) x) - F (prefixSum i.val x)) =
      F (prefixSum k x) - F 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < n
    · have h := prefixSum_succ hk fun i : Fin n ↦
        F (prefixSum (i.val + 1) x) - F (prefixSum i.val x)
      rw [prefixSum_def, prefixSum_def] at h
      rw [h, ih, prefixSum_succ hk x]
      exact sub_add_sub_cancel' _ _ _
    · rw [filter_congr (q := fun i : Fin n ↦ i.val < k) (fun i _ ↦ by omega), ih,
        prefixSum_of_le (by omega), prefixSum_of_le (by omega)]

/-- Ranking-indexed telescoping sum: for an injective ranking `o : ι → α` into a linear order and
a down-closed finset `T : Finset ι`, the sum over `k ∈ T` of
`F (∑ l with o l ≤ o k, x l) - F (∑ l with o l < o k, x l)` telescopes to
`F (∑ k ∈ T, x k) - F 0`. -/
theorem sum_sub_sum_filter_le_filter_lt {ι α G : Type*} [Fintype ι]
    [LinearOrder α] [AddCommGroup G] (F : M → G) {o : ι → α} (ho : Function.Injective o)
    (x : ι → M) (T : Finset ι) (hT : ∀ l ∉ T, ∀ k ∈ T, o k < o l) :
    ∑ k ∈ T, (F (∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), x l) -
        F (∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), x l)) =
      F (∑ k ∈ T, x k) - F 0 := by
  classical
  let _ : LinearOrder ι := LinearOrder.lift' o ho
  -- Under `LinearOrder.lift' o ho`, `≤` and `<` on `ι` are `o · ≤ o ·` and `o · < o ·`.
  have hlt_iff (a b : ι) : a < b ↔ o a < o b := Iff.rfl
  have hle_iff (a b : ι) : a ≤ b ↔ o a ≤ o b := Iff.rfl
  let e : ι ≃o Fin (Fintype.card ι) := (Fintype.orderIsoFinOfCardEq (α := ι) rfl).symm
  let y : Fin (Fintype.card ι) → M := x ∘ e.symm
  have hlt_eq (k : ι) :
      ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), x l = prefixSum (e k).val y := by
    rw [prefixSum_def]
    refine Finset.sum_equiv e.toEquiv (fun l ↦ ?_) (fun l _ ↦ by simp [y])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hlt_iff l k).symm.trans e.lt_iff_lt.symm
  have hle_eq (k : ι) :
      ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), x l = prefixSum ((e k).val + 1) y := by
    rw [prefixSum_succ (e k).isLt, ← hlt_eq k, Finset.filter_le_eq_insert_filter_lt ho k,
      Finset.sum_insert (by simp), add_comm]
    simp [y]
  have hT_down : ∀ a b : ι, a ≤ b → b ∈ T → a ∈ T := fun a b hab hb ↦
    by_contra fun ha ↦ ((hle_iff a b).mp hab |>.trans_lt (hT a ha b hb)).false
  have hT_eq := T.image_orderIso_eq_filter_lt e hT_down
  have hsumT : ∑ k ∈ T, x k = prefixSum T.card y := by
    rw [prefixSum_def, ← hT_eq, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [y]
  have htelesc := sum_sub_prefixSum F T.card y
  rw [← hsumT, ← hT_eq, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)] at htelesc
  exact (Finset.sum_congr rfl fun k _ ↦ by rw [hle_eq k, hlt_eq k]).trans htelesc

/-- A tuple is determined by its prefix sums. -/
theorem eq_of_forall_prefixSum_eq [IsLeftCancelAdd M] {x y : Fin n → M}
    (h : ∀ k, prefixSum k x = prefixSum k y) : x = y := by
  funext i
  have := h (i.val + 1)
  rwa [prefixSum_succ i.isLt, prefixSum_succ i.isLt, h, add_right_inj] at this

/-- A tuple of length `n + 1` is determined by its sum and its prefix sums of lengths
`1, …, n`. -/
theorem eq_of_sum_eq_of_forall_prefixSum_eq [IsLeftCancelAdd M] {x y : Fin (n + 1) → M}
    (hsum : ∑ i, x i = ∑ i, y i)
    (h : ∀ i : Fin n, prefixSum (i.val + 1) x = prefixSum (i.val + 1) y) : x = y := by
  refine eq_of_forall_prefixSum_eq fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    by_cases hk : k < n
    · exact h ⟨k, hk⟩
    · rw [prefixSum_of_le (by omega), prefixSum_of_le (by omega), hsum]

/-- The prefix sum of length `i + 1` is the sum over the indices up to `i`. -/
theorem prefixSum_val_add_one_eq_sum_Iic (x : Fin n → M) (i : Fin n) :
    prefixSum (i.val + 1) x = ∑ j ∈ Iic i, x j := by
  rw [prefixSum_def]
  congr 1
  ext j
  simp

/-- For `k ≤ n`, the prefix sum of length `k` is the sum over the first `k` indices of `Fin n`. -/
theorem prefixSum_eq_sum_castLE {k : ℕ} (hk : k ≤ n) (x : Fin n → M) :
    prefixSum k x = ∑ j : Fin k, x (Fin.castLE hk j) := by
  have hmap := sum_map univ (Fin.castLEEmb hk) x
  simp only [Fin.castLEEmb_apply] at hmap
  rw [prefixSum_def, ← hmap]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
  exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩

/-- For `k ≤ n`, the prefix sum of length `k` of `i ↦ x i.rev` is the suffix sum over indices
`n - k ≤ j`. -/
theorem prefixSum_comp_rev {k : ℕ} (hk : k ≤ n) (x : Fin n → M) :
    prefixSum k (fun i ↦ x i.rev) = ∑ j : Fin n with n - k ≤ j.val, x j := by
  rw [prefixSum_def, sum_filter, sum_filter]
  refine (sum_congr rfl fun i _ ↦ ?_).trans
    (Equiv.sum_comp Fin.revPerm fun j : Fin n ↦ if n - k ≤ j.val then x j else 0)
  simp only [Fin.revPerm_apply, Fin.val_rev]
  by_cases hi : i.val < k
  · rw [ite_eq_left hi, ite_eq_left (by omega)]
  · rw [ite_eq_right hi, ite_eq_right (by have := i.isLt; omega)]

/-- Capping the length of a prefix sum at `n` does not change it. -/
@[simp]
theorem prefixSum_min (k : ℕ) (x : Fin n → M) : prefixSum (min k n) x = prefixSum k x := by
  rcases le_total k n with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk, prefixSum_of_le le_rfl, prefixSum_of_le hk]

/-- The prefix sum of length `n - k` of a reversed, negated tuple is the prefix sum of length
`k` of the original tuple minus its total sum. -/
theorem prefixSum_sub_neg_comp_rev {G : Type*} [AddCommGroup G] (k : ℕ) (x : Fin n → G) :
    prefixSum (n - k) (fun i ↦ -x i.rev) = prefixSum k x - ∑ i, x i := by
  rw [prefixSum_comp_rev (Nat.sub_le n k) (fun i ↦ -x i), Nat.sub_sub_eq_min, min_comm n k,
    sum_neg_distrib]
  have hsplit : prefixSum (min k n) x + (∑ i : Fin n with min k n ≤ i.val, x i) = ∑ i, x i := by
    simpa only [prefixSum_def, not_lt] using
      sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ i.val < min k n) x
  rw [← prefixSum_min k x, ← hsplit, sub_add_cancel_left]

/-- The prefix sum of length `k` of a reversed, negated tuple is the prefix sum of length `n - k` of
the original tuple minus its total sum. -/
theorem prefixSum_neg_comp_rev {G : Type*} [AddCommGroup G] (k : ℕ) (x : Fin n → G) :
    prefixSum k (fun i ↦ -x i.rev) = prefixSum (n - k) x - ∑ i, x i := by
  have h := prefixSum_sub_neg_comp_rev (n - k) x
  rwa [Nat.sub_sub_eq_min, min_comm n k, prefixSum_min] at h

/-- The prefix sum of a reversed tuple is the total sum minus the complementary prefix sum. -/
theorem prefixSum_comp_rev_eq_sum_sub {G : Type*} [AddCommGroup G] (k : ℕ) (x : Fin n → G) :
    prefixSum k (fun i ↦ x i.rev) = ∑ i, x i - prefixSum (n - k) x := by
  have h := prefixSum_sub_neg_comp_rev (n - k) x
  rw [Nat.sub_sub_eq_min, min_comm n k, prefixSum_min] at h
  simpa only [prefixSum, sum_neg_distrib, neg_eq_iff_eq_neg, neg_sub] using h

/-- The product of a sequence `f : ℕ → N` over the indices `i : Fin n` with `i < k` is its
partial product over `range`, capped at `n`. -/
@[to_additive /-- The sum of a sequence `f : ℕ → M` over the indices `i : Fin n` with `i < k` is
its partial sum over `range`, capped at `n`. -/]
theorem prod_filter_val_lt_eq_prod_range {N : Type*} [CommMonoid N] (k : ℕ) (f : ℕ → N) :
    ∏ i : Fin n with i.val < k, f i = ∏ i ∈ range (min k n), f i := by
  rw [prod_filter, Fin.prod_univ_eq_prod_range (fun i ↦ if i < k then f i else 1),
    ← prod_filter]
  congr 1
  ext i
  simp [lt_min_iff, and_comm]

/-- The prefix sums of the first `n` terms of a sequence `f : ℕ → M` are its partial sums, capped
at `n`. -/
theorem prefixSum_eq_sum_range (k : ℕ) (f : ℕ → M) :
    prefixSum k (fun i : Fin n ↦ f i) = ∑ i ∈ range (min k n), f i :=
  sum_filter_val_lt_eq_sum_range k f

/-- The prefix sum of length `k` of a tuple `x : Fin n → M` equals the `range k` sum padded with
`0` beyond `n`. -/
theorem prefixSum_eq_sum_range_dite (k : ℕ) (x : Fin n → M) :
    prefixSum k x = ∑ i ∈ range k, if h : i < n then x ⟨i, h⟩ else 0 := by
  let f : ℕ → M := fun i ↦ if h : i < n then x ⟨i, h⟩ else 0
  have hx : x = fun i : Fin n ↦ f i := funext fun i ↦ by
    dsimp only [f]; rw [dite_eq_left i.isLt]
  calc
    prefixSum k x = prefixSum k (fun i : Fin n ↦ f i) := congrArg (prefixSum k) hx
    _ = ∑ i ∈ range (min k n), f i := prefixSum_eq_sum_range k f
    _ = ∑ i ∈ range k, f i :=
      sum_subset (range_mono (min_le_left k n)) fun i hi hni ↦ by
        rw [mem_range] at hi hni
        exact dite_eq_right (by omega)

/-- The prefix sums of the restriction of `x` to its first `m` coordinates are the prefix sums of
`x`, capped at `m`. -/
theorem prefixSum_comp_castLE {m : ℕ} (h : m ≤ n) (k : ℕ) (x : Fin n → M) :
    prefixSum k (x ∘ Fin.castLE h) = prefixSum (min k m) x := by
  rw [← prefixSum_min k (x ∘ Fin.castLE h), prefixSum_eq_sum_range_dite,
    prefixSum_eq_sum_range_dite]
  refine sum_congr rfl fun i hi ↦ ?_
  have him : i < m := (mem_range.1 hi).trans_le (min_le_right k m)
  simp [him, him.trans_le h, Fin.castLE]

/-- Prefix sums are additive in the tuple. -/
@[simp]
theorem prefixSum_add (k : ℕ) (x y : Fin n → M) :
    prefixSum k (x + y) = prefixSum k x + prefixSum k y := by
  simp [prefixSum, sum_add_distrib]

/-- Prefix sums of a finite sum of tuples are the sums of their prefix sums. -/
@[simp]
theorem prefixSum_sum {ι : Type*} (s : Finset ι) (k : ℕ) (x : ι → Fin n → M) :
    prefixSum k (∑ j ∈ s, x j) = ∑ j ∈ s, prefixSum k (x j) := by
  simp only [prefixSum, Finset.sum_apply]
  exact sum_comm

/-- The prefix sum of length `k` of the tuple supported at `a` with value `m` is `m` when `a` is
among the first `k` coordinates, and `0` otherwise. -/
@[simp]
theorem prefixSum_single [DecidableEq (Fin n)] (k : ℕ) (a : Fin n) (m : M) :
    prefixSum k (Pi.single a m) = if (a : ℕ) < k then m else 0 := by
  simp [prefixSum]

/-- Prefix sums are subtractive in the tuple. -/
@[simp]
theorem prefixSum_sub {G : Type*} [SubtractionCommMonoid G] (k : ℕ) (x y : Fin n → G) :
    prefixSum k (x - y) = prefixSum k x - prefixSum k y := by
  simp [prefixSum, sum_sub_distrib]

/-- The prefix sums of the combination `∑ᵢ cᵢ (eᵢ - eᵢ₊₁)` of consecutive coordinate differences:
the prefix sum of length `k` is `c (k - 1)` when `1 ≤ k ≤ n`, and `0` otherwise. -/
theorem prefixSum_sum_single_castSucc_sub_single_succ {G : Type*} [AddCommGroup G]
    (c : Fin n → G) (k : ℕ) :
    prefixSum k (∑ i, (Pi.single i.castSucc (c i) - Pi.single i.succ (c i))) =
      ∑ i : Fin n with i.val + 1 = k, c i := by
  rw [prefixSum_sum, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [prefixSum_sub, prefixSum_single, prefixSum_single, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | simp

/-- Additive monoid homomorphisms commute with prefix sums. -/
theorem map_prefixSum {N F : Type*} [AddCommMonoid N] [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (k : ℕ) (x : Fin n → M) : f (prefixSum k x) = prefixSum k fun i ↦ f (x i) :=
  map_sum f x _

/-- The integer cast commutes with prefix sums. -/
@[simp, norm_cast]
theorem _root_.Int.cast_prefixSum {R : Type*} [AddCommGroupWithOne R] (k : ℕ) (x : Fin n → ℤ) :
    ((prefixSum k x : ℤ) : R) = prefixSum k fun i ↦ (x i : R) :=
  map_prefixSum (Int.castAddHom R) k x

/-- Prefix sums commute with scalar multiplication of the tuple. -/
@[simp]
theorem prefixSum_smul {R : Type*} [DistribSMul R M] (k : ℕ) (c : R) (x : Fin n → M) :
    prefixSum k (c • x) = c • prefixSum k x :=
  (map_prefixSum (DistribSMul.toAddMonoidHom M c) k x).symm

/-- Prefix sums are monotone in the tuple for the coordinatewise order. -/
theorem prefixSum_mono [Preorder M] [IsOrderedAddMonoid M] (k : ℕ) {x y : Fin n → M}
    (h : x ≤ y) : prefixSum k x ≤ prefixSum k y :=
  sum_le_sum fun i _ ↦ h i

/-- The prefix sums of a nonnegative tuple are monotone in the length. -/
theorem monotone_prefixSum [Preorder M] [IsOrderedAddMonoid M] {x : Fin n → M} (hx : 0 ≤ x) :
    Monotone fun k ↦ prefixSum k x :=
  fun _ _ h ↦ sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ by simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega)
    (fun i _ _ ↦ hx i)

/-- The prefix sums of an antitone tuple are concave in the length: the increment from `k + 1`
to `k + 2` is at most the increment from `k` to `k + 1`. -/
theorem prefixSum_add_prefixSum_add_two_le [Preorder M] [IsOrderedAddMonoid M] {x : Fin n → M}
    (hx : Antitone x) {k : ℕ} (hk : k + 2 ≤ n) :
    prefixSum k x + prefixSum (k + 2) x ≤ prefixSum (k + 1) x + prefixSum (k + 1) x := by
  have h₁ := prefixSum_succ (k := k) (by omega) x
  have h₂ : prefixSum (k + 2) x = prefixSum (k + 1) x + x ⟨k + 1, by omega⟩ :=
    prefixSum_succ (by omega) x
  calc prefixSum k x + prefixSum (k + 2) x
      = prefixSum (k + 1) x + (prefixSum k x + x ⟨k + 1, by omega⟩) := by
        rw [h₂, add_left_comm]
    _ ≤ prefixSum (k + 1) x + (prefixSum k x + x ⟨k, by omega⟩) := by
        gcongr; exact hx (Fin.mk_le_mk.mpr (by omega))
    _ = prefixSum (k + 1) x + prefixSum (k + 1) x := by rw [← h₁]

/-- If `y` has at least the total sum of `x` and lies below `x` from coordinate `k` on, then the
prefix sum of length `k` of `x` is at most that of `y`. -/
theorem prefixSum_le_of_sum_le [Preorder M] [IsOrderedCancelAddMonoid M] {k : ℕ}
    {x y : Fin n → M} (hsum : ∑ i, x i ≤ ∑ i, y i) (h : ∀ i : Fin n, k ≤ (i : ℕ) → y i ≤ x i) :
    prefixSum k x ≤ prefixSum k y := by
  have htail : ∑ i : Fin n with ¬i.val < k, y i ≤ ∑ i : Fin n with ¬i.val < k, x i :=
    sum_le_sum fun i hi ↦ h i (not_lt.1 (mem_filter.1 hi).2)
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ (i : ℕ) < k) x,
    ← sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ (i : ℕ) < k) y] at hsum
  rw [prefixSum_def, prefixSum_def]
  exact le_of_add_le_add_right (hsum.trans (add_le_add le_rfl htail))

/-- The sum of an antitone tuple over a set of indices is at most its prefix sum of the same
length.

Adapted from `sum_le_sumInitial_of_antitone` in `CKMA/Analysis/Convex/Majorization.lean` of the
lean-CKMA project. -/
theorem _root_.Antitone.sum_le_prefixSum [Preorder M] [IsOrderedAddMonoid M] {f : Fin n → M}
    (hf : Antitone f) (s : Finset (Fin n)) : ∑ i ∈ s, f i ≤ prefixSum #s f := by
  have hk : #s ≤ n := by simpa using s.card_le_univ
  let e := s.orderEmbOfFin rfl
  -- The `j`-th smallest element of `s` is at least `j`.
  have hle (j : Fin #s) : Fin.castLE hk j ≤ e j := by
    simpa [Fin.le_iff_val_le_val, e] using s.val_le_val_orderEmbOfFin rfl j
  calc ∑ i ∈ s, f i = ∑ j : Fin #s, f (e j) := by
        conv_lhs => rw [← map_orderEmbOfFin_univ s rfl, sum_map]
        simp only [RelEmbedding.coe_toEmbedding, e]
    _ ≤ ∑ j : Fin #s, f (Fin.castLE hk j) := sum_le_sum fun j _ ↦ hf (hle j)
    _ = prefixSum #s f := (prefixSum_eq_sum_castLE hk f).symm

/-- For a nonnegative antitone tuple, the sum over the indices from `k` on is at most the sum over
the complement of a set of at most `k` indices. -/
theorem _root_.Antitone.sum_filter_le_sum_compl [Preorder M] [IsOrderedAddMonoid M]
    {f : Fin n → M} (hf : Antitone f) (hf0 : 0 ≤ f) {k : ℕ} {s : Finset (Fin n)} (hs : #s ≤ k) :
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

/-- For an antitone tuple, the sum over a set `s` that contains `i` is at most the coordinate `i`
plus the prefix sum of length `#s - 1`. -/
theorem _root_.Antitone.sum_le_add_prefixSum [Preorder M] [IsOrderedAddMonoid M] {u : Fin n → M}
    (hu : Antitone u) {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    ∑ l ∈ s, u l ≤ u i + prefixSum (#s - 1) u := by
  rw [← add_sum_erase s u hi, ← card_erase_of_mem hi]
  exact add_le_add le_rfl (hu.sum_le_prefixSum _)

/-- Prefix sums of length `k` only see the coordinates below `k`. -/
theorem prefixSum_congr {k : ℕ} {x y : Fin n → M} (h : ∀ i : Fin n, (i : ℕ) < k → x i = y i) :
    prefixSum k x = prefixSum k y :=
  sum_congr rfl fun i hi ↦ h i (mem_filter.1 hi).2

/-- Up to the length of the shorter tuple, prefix sums do not see the last coordinate. -/
theorem prefixSum_init {k : ℕ} (hk : k ≤ n) (x : Fin (n + 1) → M) :
    prefixSum k (Fin.init x) = prefixSum k x := by
  simp only [prefixSum, sum_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
    not_lt.2 hk, ite_false, add_zero, Fin.init_def]

/-- Padding with zeros does not change prefix sums. -/
@[simp]
theorem prefixSum_append_zero {m : ℕ} (k : ℕ) (x : Fin n → M) :
    prefixSum k (Fin.append x (0 : Fin m → M)) = prefixSum k x := by
  simp [prefixSum, sum_filter, Fin.sum_univ_add]

/-- **Summation by parts** for prefix sums: for coefficients `y : ℕ → R`,
`∑ᵢ yᵢ xᵢ = ∑ₖ (yₖ - yₖ₊₁) (x₀ + ⋯ + xₖ) + yₙ (x₀ + ⋯ + xₙ₋₁)`. -/
theorem sum_smul_by_parts_prefixSum {R : Type*} [Ring R] {G : Type*} [AddCommGroup G] [Module R G]
    (y : ℕ → R) (x : Fin n → G) :
    ∑ i : Fin n, y i • x i =
      ∑ k : Fin n, (y k - y (k + 1)) • prefixSum (k + 1) x + y n • ∑ i, x i := by
  -- Induct on the length `k ≤ n` of the prefix being summed.
  suffices h : ∀ k ≤ n, prefixSum k (fun i ↦ y i • x i) =
      prefixSum k (fun j : Fin n ↦ (y j - y (j + 1)) • prefixSum (j + 1) x) + y k • prefixSum k x by
    simpa only [prefixSum_of_le le_rfl] using h n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := hk
    rw [prefixSum_succ hk', prefixSum_succ hk', ih hk'.le, prefixSum_succ hk' x]
    simp only [sub_smul, smul_add]
    abel

/-- **Summation by parts** for prefix sums with weights `y : Fin n → R`: extending `y` by zero
to `ℕ`, `∑ᵢ yᵢ xᵢ = ∑ₖ (yₖ - yₖ₊₁) (x₀ + ⋯ + xₖ)`. -/
theorem sum_smul_by_parts_prefixSum_extend {R : Type*} [Ring R] {G : Type*} [AddCommGroup G]
    [Module R G] (y : Fin n → R) (x : Fin n → G) :
    ∑ i, y i • x i = ∑ k : Fin n,
      (Function.extend Fin.val y 0 k - Function.extend Fin.val y 0 (k + 1)) •
        prefixSum (k + 1) x := by
  have hY (j : Fin n) : Function.extend Fin.val y 0 j = y j :=
    Fin.val_injective.extend_apply y 0 j
  have hYN : Function.extend Fin.val y (0 : ℕ → R) n = 0 :=
    Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ j.isLt.ne hj
  simpa [hY, hYN] using sum_smul_by_parts_prefixSum (Function.extend Fin.val y 0) x

end PrefixSum

/-- **A function all of whose sums over the lower intervals `Iic k` vanish is zero.** The index
type is any partial order whose lower intervals are finite, such as `Fin n` or `ℕ`. -/
theorem eq_zero_of_forall_sum_Iic_eq_zero {ι M : Type*} [PartialOrder ι] [LocallyFiniteOrderBot ι]
    [AddCommMonoid M] {y : ι → M} (hy : ∀ k, ∑ j ∈ Iic k, y j = 0) : y = 0 := by
  funext k
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    have h := hy k
    rw [Iic_eq_cons_Iio, sum_cons, sum_eq_zero fun j hj ↦ ih j (mem_Iio.mp hj), add_zero] at h
    exact h

/-- **A stopped sum is at most its threshold.** For nonnegative terms `p j` and `0 ≤ δ`, the terms
whose partial sum `∑_{i ≤ j} p i` is still at most `δ` add up to at most `δ`. -/
theorem sum_range_ite_sum_le_le {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [IsOrderedAddMonoid M] {p : ℕ → M} {δ : M} (hp : ∀ j, 0 ≤ p j) (hδ : 0 ≤ δ) (N : ℕ) :
    ∑ j ∈ range N, (if ∑ i ∈ range (j + 1), p i ≤ δ then p j else 0) ≤ δ := by
  induction N with
  | zero => simpa using hδ
  | succ N ih =>
    rw [sum_range_succ]
    split_ifs with h
    · calc _ ≤ ∑ j ∈ range N, p j + p N := by
            gcongr with j
            split_ifs
            exacts [le_rfl, hp j]
        _ ≤ δ := by rwa [← sum_range_succ]
    · simpa using ih

/-- **The partial sums cross every nonnegative level below the total.** If `0 ≤ s`
and `s` is less than the sum of `w` over a finite linear order, then some term `w t` takes the
partial sums from at most `s` to more than `s`. The terms need not be nonnegative. -/
theorem exists_sum_Iio_le_and_lt_sum_Iic {ι M : Type*} [LinearOrder ι] [Fintype ι]
    [LocallyFiniteOrderBot ι] [AddCommMonoid M] [LinearOrder M] {w : ι → M} {s : M}
    (hs : 0 ≤ s) (hs' : s < ∑ i, w i) : ∃ t, ∑ i ∈ Iio t, w i ≤ s ∧ s < ∑ i ∈ Iic t, w i := by
  have hne : (univ : Finset ι).Nonempty := nonempty_of_sum_ne_zero (hs.trans_lt hs').ne'
  obtain ⟨t, ht, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := ι))
    {t | s < ∑ i ∈ Iic t, w i} ⟨univ.max' hne, by
      rwa [Set.mem_ofPred_eq, eq_univ_of_forall fun i ↦ mem_Iic.2 (le_max' _ i (mem_univ i))]⟩
  refine ⟨t, ?_, ht⟩
  obtain h | h := (Iio t).eq_empty_or_nonempty
  · simpa [h] using hs
  · -- the predecessor `m` of `t` does not cross the level
    have hm := mem_Iio.1 (max'_mem _ h)
    have hIio : Iio t = Iic ((Iio t).max' h) := ext fun i ↦
      ⟨fun hi ↦ mem_Iic.2 (le_max' _ i hi), fun hi ↦ mem_Iio.2 ((mem_Iic.1 hi).trans_lt hm)⟩
    rw [hIio]
    exact not_lt.1 fun h ↦ hmin _ h hm

end TauCeti
