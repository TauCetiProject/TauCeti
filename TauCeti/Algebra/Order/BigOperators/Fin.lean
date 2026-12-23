/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Order.Monotone.Monovary
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Order estimates for sums and products of finite sequences

Pairwise minima and distances give lower bounds for `∑ i, i * s i` independent of the
row order in determinant valuation estimates. See `Fin.sum_sum_min_eq`
and `Fin.sum_sum_Iio_min_eq_sub_sum_abs_sub`.

A nonnegative finite sequence in which every term is at most half of the previous one sums to at
most twice its first term. In Roth's lemma this bounds the sum of the weights `rᵢ` by `2 r₀`.

The partial products of a sequence of terms at least `1`, and the partial sums of a nonnegative
sequence, are monotone, so each partial product through an entry is at most the full product.
For terms greater than `1` (positive terms) they are strictly monotone, and for terms at least `a`
a later partial product (sum) exceeds an earlier one by a factor of (by) at least `a`.

A nonnegative monotone sequence of length `D * k` bounds the `D`-th power of the product of `k`
of its terms, the `j`-th of which is taken no later than position `D * j`. This converts bounds
for vectors selected from an ordered family, such as a family of successive minima, into a bound
by the product of the whole family. In the same way, a monotone sequence of terms at least `1`
bounds the `(n - i)`-th power of its `i`-th term, the length of the tail it starts, by the product
of the whole sequence. So if that product is at most `B ^ k`, every term starting a tail of at
least `k` terms is at most `B`.

Padding two samples with the same observations adds the same amount to both sums, so
monovariance of the sums of two functions over samples of one size passes to all smaller sizes.

In comparisons with the path graph, the squared difference across each edge bounds the sum
of the squared consecutive gaps it crosses when the vertices are ordered by value.

## Main results

* `Fin.sum_le_two_pow_of_le`: if `rₙ ≤ δₙᵢ + ∑_{k < n} r_k` for every `n`, then
  `∑ₖ r_k ≤ 2^(M−1−i)` (the column bound for inverses of unit lower triangular matrices).
* `Fin.sum_le_two_mul_of_two_mul_succ_le`: if `0 ≤ rᵢ` and `2 rᵢ₊₁ ≤ rᵢ`, then
  `∑ᵢ rᵢ ≤ 2 r₀`.
* `Fin.monotone_partialProd`, `Fin.monotone_partialSum`: the partial products of entries at least
  `1` (the partial sums of nonnegative entries) are monotone.
* `Fin.strictMono_partialProd`, `Fin.strictMono_partialSum`: the partial products of entries
  greater than `1` (the partial sums of positive entries) are strictly monotone.
* `Fin.partialProd_mul_le_of_lt`, `Fin.partialSum_add_le_of_lt`: if every entry is at least `1`
  (nonnegative) and at least `a`, then a later partial product (sum) exceeds an earlier one by a
  factor of (by) at least `a`.
* `Fin.partialProd_castSucc_mul_le`, `Fin.partialSum_castSucc_add_le`: for entries at least `1`
  (nonnegative entries), the partial product (sum) through the `i`-th entry is at most the full
  product (sum).
* `Fin.prod_pow_le_prod_of_monotone`: if `c` is nonnegative and monotone on `Fin (D * k)` and
  `s j ≤ D * j`, then `(∏ⱼ c (s j)) ^ D ≤ ∏ᵢ cᵢ`.
* `Fin.pow_sub_le_prod_of_monotone`: if `c : Fin n → R` is monotone with `1 ≤ cⱼ`, then
  `cᵢ ^ (n - i) ≤ ∏ⱼ cⱼ`.
* `Fin.le_of_prod_le_pow_of_monotone`: if moreover `∏ⱼ cⱼ ≤ B ^ k` with `0 ≤ B` and `k ≠ 0`, then
  `cᵢ ≤ B` whenever `i + k ≤ n`.
* `Fin.monovary_sum_of_le`: if the sums of `f` and `g` over samples of size `m` vary together,
  so do their sums over samples of every size `n ≤ m`.
* `Monotone.sum_sq_succ_sub_castSucc_le` shows that for monotone `g`, the sum of squared
  consecutive gaps from `i` to `j` is at most `(g i - g j) ^ 2`.
-/

public section

namespace Fin

/-- A nonnegative sequence whose terms at least halve at each step sums to at most twice its
first term. -/
theorem sum_le_two_mul_of_two_mul_succ_le {R : Type*} [NonAssocSemiring R] [Preorder R]
    [AddLeftMono R] {n : ℕ} {r : Fin (n + 1) → R} (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i : Fin n, 2 * r i.succ ≤ r i.castSucc) : ∑ i, r i ≤ 2 * r 0 := by
  induction n with
  | zero =>
    rw [sum_univ_one, two_mul]
    exact le_add_of_nonneg_right (hr 0)
  | succ n ih =>
    have hs := ih (r := fun i ↦ r i.succ) (fun i ↦ hr _) fun i ↦ by
      rw [succ_castSucc]
      exact h i.succ
    have h0 := h 0
    rw [castSucc_zero] at h0
    rw [sum_univ_succ, two_mul]
    gcongr
    exact hs.trans h0

/-- Selecting `k` terms of a nonnegative monotone sequence of length `D * k`, the `j`-th at
position at most `D * j`, the product of the selected terms raised to the power `D` is at most the
product of the whole sequence: the `j`-th block of `D` consecutive terms bounds the `D`-th power of
the `j`-th selected term from above. -/
theorem prod_pow_le_prod_of_monotone {R : Type*} [CommMonoidWithZero R] [Preorder R]
    [PosMulMono R] {D k : ℕ} {c : Fin (D * k) → R} (hc0 : ∀ i, 0 ≤ c i)
    (hc : Monotone c) {s : Fin k → Fin (D * k)} (hs : ∀ j, (s j : ℕ) ≤ D * j) :
    (∏ j, c (s j)) ^ D ≤ ∏ i, c i := by
  obtain rfl | hD := D.eq_zero_or_pos
  · -- `Fin (0 * k)` is empty, so both sides are `1`.
    have : IsEmpty (Fin (0 * k)) := ⟨fun i ↦ by simpa using i.isLt⟩
    simp
  let e : Fin k × Fin D ≃ Fin (D * k) := finProdFinEquiv.trans (finCongr (Nat.mul_comm k D))
  have he (p : Fin k × Fin D) : (e p : ℕ) = p.2 + D * p.1 := by simp [e]
  have hD' : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  rw [← e.prod_comp, Fintype.prod_prod_type, ← Finset.prod_pow]
  refine Finset.prod_le_prod_of_nonneg_of_le (fun j _ ↦ ?_) fun j _ ↦ ?_
  · rw [← Fin.prod_const]
    exact Finset.prod_nonneg_of_nonempty hD' fun _ _ ↦ hc0 _
  rw [← Fin.prod_const]
  refine Finset.prod_le_prod_of_nonneg_of_le (fun _ _ ↦ hc0 _) fun t _ ↦ hc ?_
  rw [Fin.le_iff_val_le_val, he]
  exact (hs j).trans (Nat.le_add_left _ _)

/-- The partial products of entries at least `1` are monotone. -/
@[to_additive /-- The partial sums of nonnegative entries are monotone. -/]
theorem monotone_partialProd {M : Type*} [Monoid M] [Preorder M] [MulLeftMono M] {n : ℕ}
    {f : Fin n → M} (hf : ∀ i, 1 ≤ f i) : Monotone (partialProd f) :=
  monotone_iff_le_succ.2 fun i ↦ by
    rw [partialProd_succ]
    exact le_mul_of_one_le_right' (hf i)

/-- The partial products of entries greater than `1` are strictly monotone. -/
@[to_additive /-- The partial sums of positive entries are strictly monotone. -/]
theorem strictMono_partialProd {M : Type*} [Monoid M] [Preorder M] [MulLeftStrictMono M] {n : ℕ}
    {f : Fin n → M} (hf : ∀ i, 1 < f i) : StrictMono (partialProd f) :=
  strictMono_iff_lt_succ.2 fun i ↦ by
    rw [partialProd_succ]
    exact lt_mul_of_one_lt_right' _ (hf i)

/-- If every entry is at least `1` and at least `a`, then a later partial product exceeds an
earlier one by a factor of at least `a`. -/
@[to_additive /-- If every entry is nonnegative and at least `a`, then a later partial sum exceeds
an earlier one by at least `a`. -/]
theorem partialProd_mul_le_of_lt {M : Type*} [Monoid M] [Preorder M] [MulLeftMono M] {n : ℕ}
    {f : Fin n → M} {a : M} (hf : ∀ i, 1 ≤ f i) (ha : ∀ i, a ≤ f i) {i j : Fin (n + 1)}
    (hij : i < j) : partialProd f i * a ≤ partialProd f j := by
  induction j using Fin.induction with
  | zero => exact absurd hij (not_lt_zero i)
  | succ m ih =>
    rw [partialProd_succ]
    rcases (le_castSucc_iff.2 hij).lt_or_eq with h | rfl
    · exact (ih h).trans (le_mul_of_one_le_right' (hf m))
    · exact mul_le_mul_right (ha m) _

/-- For entries at least `1`, the partial product through the `i`-th entry is at most the full
product. -/
@[to_additive /-- For nonnegative entries, the partial sum through the `i`-th entry is at most the
full sum. -/]
theorem partialProd_castSucc_mul_le {M : Type*} [Monoid M] [Preorder M] [MulLeftMono M] {n : ℕ}
    {f : Fin n → M} (hf : ∀ i, 1 ≤ f i) (i : Fin n) :
    partialProd f i.castSucc * f i ≤ partialProd f (last n) := by
  rw [← partialProd_succ]
  exact monotone_partialProd hf (le_last _)

/-- In a monotone sequence `c : Fin n → R` of terms at least `1`, the `i`-th term raised to the
power `n - i` is at most the product of the whole sequence: the `n - i` terms from position `i`
on are at least `c i`, and the others are at least `1`. Both hypotheses are needed: `(1 / 2, 2)`
has last term `2` above its product `1`, and `(4, 1)` has `4 ^ 2` above its product `4`. -/
theorem pow_sub_le_prod_of_monotone {R : Type*} [CommMonoidWithZero R] [Preorder R]
    [ZeroLEOneClass R] [PosMulMono R] {n : ℕ} {c : Fin n → R} (hc1 : ∀ i, 1 ≤ c i)
    (hc : Monotone c) (i : Fin n) : c i ^ (n - i) ≤ ∏ j, c j := by
  have hc0 (j : Fin n) : 0 ≤ c j := zero_le_one.trans (hc1 j)
  calc c i ^ (n - i) = ∏ _j ∈ Finset.Ici i, c i := by rw [Finset.prod_const, card_Ici]
    _ ≤ ∏ j ∈ Finset.Ici i, c j :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hc0 i) fun _ hj ↦ hc (Finset.mem_Ici.1 hj)
    _ ≤ ∏ j, c j :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _) (fun j _ ↦ hc0 j)
          fun j _ _ ↦ hc1 j

/-- **Ordered-product root bound.** In a monotone sequence `c : Fin n → R` of terms at least `1`
whose product is at most `B ^ k`, with `0 ≤ B` and `k ≠ 0`, every term `c i` with `i + k ≤ n` is at
most `B`: its tail has at least `k` terms, each at least `c i`. For the sequence `(1, 2, 4, 8)`,
with product `64 = 8 ^ 2`, this bounds the first three terms by `8`; the bound `B` itself need not
be attained. -/
theorem le_of_prod_le_pow_of_monotone {R : Type*} [CommMonoidWithZero R] [LinearOrder R]
    [ZeroLEOneClass R] [PosMulStrictMono R] [MulPosMono R] {n k : ℕ} {c : Fin n → R} {B : R}
    (hc1 : ∀ i, 1 ≤ c i) (hc : Monotone c) (hB : 0 ≤ B) (hk : k ≠ 0) (hprod : ∏ j, c j ≤ B ^ k)
    {i : Fin n} (hi : (i : ℕ) + k ≤ n) : c i ≤ B :=
  (pow_le_pow_iff_left₀ (zero_le_one.trans (hc1 i)) hB hk).1 <|
    (pow_le_pow_right₀ (hc1 i) (by omega)).trans
      ((pow_sub_le_prod_of_monotone hc1 hc i).trans hprod)

open Finset in
/-- **Doubling bound for partial sums.** If `r n ≤ δₙᵢ + ∑_{k < n} r k` for every `n`, then
`∑ₖ r k ≤ 2^(M−1−i)`. -/
theorem sum_le_two_pow_of_le {α : Type*} [Semiring α] [PartialOrder α] [IsOrderedAddMonoid α]
    {M : ℕ} {r : Fin M → α} (i : Fin M)
    (hr : ∀ n : Fin M, r n ≤ (if n = i then 1 else 0) + ∑ k ∈ Iio n, r k) :
    ∑ k, r k ≤ 2 ^ (M - 1 - (i : ℕ)) := by
  let T (m : ℕ) : α := ∑ k ∈ univ.filter (fun k : Fin M ↦ (k : ℕ) < m), r k
  have hT : ∀ m ≤ M, T m ≤ if m ≤ (i : ℕ) then 0 else 2 ^ (m - 1 - (i : ℕ)) := by
    intro m
    induction m with
    | zero => intro _; simp [T]
    | succ m ih =>
      intro hm
      let n : Fin M := ⟨m, hm⟩
      have hsplit : T (m + 1) = T m + r n := by
        have hs : univ.filter (fun k : Fin M ↦ (k : ℕ) < m + 1) =
            insert n (univ.filter fun k : Fin M ↦ (k : ℕ) < m) := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_insert, n, Fin.ext_iff]
          omega
        simp only [T]
        rw [hs, sum_insert (by simp [n]), add_comm]
      have hIio : Iio n = univ.filter (fun k : Fin M ↦ (k : ℕ) < m) := by
        ext k
        simp [Fin.lt_def, n]
      have hn : r n ≤ (if n = i then 1 else 0) + T m := by
        simpa only [hIio] using hr n
      have ih' := ih (by omega)
      rw [hsplit]
      rcases lt_trichotomy m i with hmi | hmi | hmi
      · have hni : n ≠ i := fun h ↦ (ne_of_lt hmi) (congrArg Fin.val h)
        have ih'' : T m ≤ 0 := by simpa [hmi.le] using ih'
        have hn' : r n ≤ 0 := (by simpa [hni] using hn : r n ≤ T m).trans ih''
        simp only [show m + 1 ≤ (i : ℕ) from hmi, ↓reduceIte]
        simpa using add_le_add ih'' hn'
      · have hni : n = i := Fin.ext hmi
        have ih'' : T m ≤ 0 := by simpa [hmi.le] using ih'
        have hnT : r n ≤ 1 + T m := by simpa [hni] using hn
        have hn' : r n ≤ 1 := by simpa using hnT.trans (add_le_add le_rfl ih'')
        simp only [show ¬m + 1 ≤ (i : ℕ) by omega, ↓reduceIte,
          show m + 1 - 1 - (i : ℕ) = 0 by omega, pow_zero]
        simpa using add_le_add ih'' hn'
      · have hni : n ≠ i := fun h ↦ (ne_of_gt hmi) (congrArg Fin.val h)
        have ih'' : T m ≤ 2 ^ (m - 1 - (i : ℕ)) := by
          simpa [show ¬m ≤ (i : ℕ) by omega] using ih'
        have hn' : r n ≤ 2 ^ (m - 1 - (i : ℕ)) := (by simpa [hni] using hn : r n ≤ T m).trans ih''
        simp only [show ¬m + 1 ≤ (i : ℕ) by omega, ↓reduceIte,
          show m + 1 - 1 - (i : ℕ) = (m - 1 - (i : ℕ)) + 1 by omega, pow_succ, mul_two]
        exact add_le_add ih'' hn'
  have hM := hT M le_rfl
  have hMi : ¬M ≤ (i : ℕ) := by omega
  simp only [hMi, ↓reduceIte] at hM
  calc ∑ k, r k = T M := by
        simp only [T]
        rw [filter_true_of_mem fun k _ ↦ k.isLt]
    _ ≤ _ := hM

/-- Monovariance of the sums of two functions over samples of size `m` gives monovariance over
samples of every smaller size `n`: both samples are padded with the same `m - n` observations,
which adds the same amount to each sum. -/
theorem monovary_sum_of_le {X A B : Type*} [AddCommMonoid A] [PartialOrder A]
    [IsOrderedCancelAddMonoid A] [AddCommMonoid B] [PartialOrder B] [IsOrderedCancelAddMonoid B]
    {f : X → A} {g : X → B} {m n : ℕ} (hnm : n ≤ m)
    (h : Monovary (fun x : Fin m → X ↦ ∑ i, f (x i)) (fun x : Fin m → X ↦ ∑ i, g (x i))) :
    Monovary (fun x : Fin n → X ↦ ∑ i, f (x i)) (fun x : Fin n → X ↦ ∑ i, g (x i)) := by
  intro x y hxy
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hxy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hpad := h (i := Fin.append x fun _ : Fin k ↦ x ⟨0, hn⟩)
    (j := Fin.append y fun _ : Fin k ↦ x ⟨0, hn⟩)
  simpa [Fin.sum_univ_add] using hpad (by simpa [Fin.sum_univ_add] using hxy)

/-- For a sequence `a` of size `n + 2` starting with a nonnegative entry and with its last
entry at least its penultimate entry, if `(a 0 * ∏ j, a j) ^ 2 < δ ^ (n + 3)` for nonnegative
`δ`, some reverse pair among the first `n + 1` terms has product less than `δ`. -/
theorem exists_mul_rev_lt_of_prod_sq_lt {R : Type*} [CommMonoidWithZero R] [LinearOrder R]
    [ZeroLEOneClass R] [PosMulMono R] {n : ℕ} {a : Fin (n + 2) → R}
    (hlast : a (0 : Fin (n + 1)).rev.castSucc ≤ a (Fin.last (n + 1))) (ha : 0 ≤ a 0)
    {δ : R} (hδ : 0 ≤ δ) (hsmall : (a 0 * ∏ j, a j) ^ 2 < δ ^ (n + 3)) :
    ∃ i : Fin (n + 1), i ≤ i.rev ∧ a i.castSucc * a i.rev.castSucc < δ := by
  have : MulPosMono R := PosMulMono.toMulPosMono
  by_contra! h
  have hpair (i : Fin (n + 1)) : δ ≤ a i.castSucc * a i.rev.castSucc := by
    rcases le_total i i.rev with hi | hi
    · exact h i hi
    · simpa only [Fin.rev_rev, mul_comm] using h i.rev (by simpa only [Fin.rev_rev] using hi)
  have hp : δ ^ (n + 1) ≤ (∏ i : Fin (n + 1), a i.castSucc) ^ 2 := by
    have H := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ hδ) (fun i _ ↦ hpair i)
    have hr : (∏ i : Fin (n + 1), a i.rev.castSucc) = ∏ i : Fin (n + 1), a i.castSucc :=
      Equiv.prod_comp Fin.revPerm (fun i : Fin (n + 1) ↦ a i.castSucc)
    simpa [Finset.prod_mul_distrib, hr, pow_two] using H
  have hends : δ ≤ a 0 * a (Fin.last (n + 1)) := by
    refine (hpair 0).trans ?_
    simpa only [Fin.castSucc_zero] using mul_le_mul_of_nonneg_left hlast ha
  apply hsmall.not_ge
  calc
    δ ^ (n + 3) = δ ^ 2 * δ ^ (n + 1) := by rw [← pow_add]; congr 1; omega
    _ ≤ (a 0 * a (Fin.last (n + 1))) ^ 2 * (∏ i : Fin (n + 1), a i.castSucc) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ hδ hends _) hp (pow_nonneg hδ _) (pow_nonneg (hδ.trans hends) _)
    _ = (a 0 * ∏ i, a i) ^ 2 := by rw [Fin.prod_univ_castSucc a, ← mul_pow]; congr 1; ac_rfl

end Fin

open Finset in
/-- For a nondecreasing sequence, the sum of the squares of the consecutive differences between
two indices is at most the square of the difference of the values at these indices. -/
theorem Monotone.sum_sq_succ_sub_castSucc_le {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    {m : ℕ} {g : Fin (m + 1) → R} (hg : Monotone g) (i j : Fin (m + 1)) :
    ∑ k : Fin m with i ≤ k.castSucc ∧ k.succ ≤ j, (g k.succ - g k.castSucc) ^ 2 ≤
      (g i - g j) ^ 2 := by
  rcases lt_or_ge i j with hij | hij
  · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr (hij.trans_le (Fin.le_last _)).ne
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr ((Fin.zero_le _).trans_lt hij).ne'
    have hab := Fin.castSucc_lt_succ_iff.mp hij
    simp only [Fin.castSucc_le_castSucc_iff, Fin.succ_le_succ_iff, filter_le_le_eq_Icc]
    refine (sum_sq_le_sq_sum_of_nonneg fun k _ ↦ sub_nonneg.2 (hg k.castSucc_le_succ)).trans ?_
    rw [Fin.sum_Icc_sub hab g, ← neg_sub, neg_sq]
  · refine (sum_eq_zero fun k hk ↦ ?_).trans_le (pow_nonneg (sub_nonneg.2 (hg hij)) 2)
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hk
    exact (Fin.castSucc_lt_succ.not_ge (h₂.trans (hij.trans h₁))).elim

open Finset

section Weighted
variable {n : ℕ}

/-- The diagonal and the two equal triangles in the sum of pairwise minima. -/
theorem Fin.sum_sum_min_eq {K : Type*} [AddCommMonoid K] [LinearOrder K] (s : Fin n → K) :
    (∑ i, ∑ j, min (s i) (s j)) =
      ∑ i, s i + 2 • ∑ i, ∑ j ∈ Iio i, min (s i) (s j) := by
  let f (i j : Fin n) := if j < i then min (s i) (s j) else 0
  have he (i j : Fin n) : min (s i) (s j) = (if j = i then s i else 0) + f i j + f j i := by
    rcases lt_trichotomy j i with h | rfl | h
    · simp [f, h, h.ne, h.not_gt]
    · simp [f]
    · simp [f, h, h.ne', h.not_gt, min_comm]
  conv_lhs => simp only [he]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [sum_comm (f := fun i j ↦ f j i), add_assoc, two_nsmul]
  have hh (i : Fin n) : (univ.filter fun j ↦ j < i) = Iio i := by ext; simp
  simp only [f, ← sum_filter, hh]

/-- Express the sum over unordered pairs by the pairwise distances. -/
theorem Fin.sum_sum_Iio_min_eq_sub_sum_abs_sub
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (s : Fin n → K) :
    (∑ i, ∑ j ∈ Iio i, min (s i) (s j)) =
      ((n : K) - 1) / 2 * ∑ i, s i - (∑ i, ∑ j, |s i - s j|) / 4 := by
  have he (i j : Fin n) : |s i - s j| = s i + s j - 2 * min (s i) (s j) := by
    rcases le_total (s i) (s j) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul, ← mul_sum]
  rw [Fin.sum_sum_min_eq, two_nsmul]
  ring

variable {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- The sum of pairwise minima is the sum of all proper prefix sums of the sorted tuple. -/
theorem Fin.sum_sum_Iio_min_eq_sum_prefixSum_sort (s : Fin n → K) :
    (∑ i, ∑ j ∈ Iio i, min (s i) (s j)) =
      ∑ k ∈ range n, TauCeti.prefixSum k (s ∘ Tuple.sort s) := by
  let e := Tuple.sort s
  have ha : Monotone (s ∘ e) := Tuple.monotone_sort s
  have hp (i : Fin n) : (∑ j, min (s (e i)) (s (e j))) = ∑ j, min (s (e i)) (s j) :=
    Equiv.sum_comp e (fun j ↦ min (s (e i)) (s j))
  have he := Fin.sum_sum_min_eq (s ∘ e)
  simp only [Function.comp_apply, hp, Equiv.sum_comp e s] at he
  rw [Equiv.sum_comp e (fun i ↦ ∑ j, min (s i) (s j)), Fin.sum_sum_min_eq] at he
  rw [sum_range]
  refine (nsmul_right_injective (M := K) (by decide : 2 ≠ 0) (add_left_cancel he)).trans ?_
  refine sum_congr rfl fun i _ ↦ ?_
  have h : (univ.filter fun j : Fin n ↦ j.val < i.val) = Iio i := by ext; simp
  rw [TauCeti.prefixSum_def, h]
  exact sum_congr rfl fun j hj ↦ min_eq_right (ha (mem_Iio.mp hj).le)

variable {K : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

private theorem prefix_le_sum {m : ℕ} (a : Fin n → K) (ha : Monotone a)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    ∑ i : Fin n with i.val < m, a i ≤ ∑ j, a (f j) := by
  let e := Tuple.sort f
  have he : StrictMono (f ∘ e) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp e.injective)
  have hl (i : Fin m) : i.val ≤ (f (e i)).val := by
    have hc : (Iio i).card ≤ (Iio (f (e i))).card :=
      card_le_card_of_injOn (f ∘ e) (fun _ hx ↦ mem_Iio.mpr (he (mem_Iio.mp hx))) he.injective.injOn
    simpa using hc
  have hm : m ≤ n := by simpa using Fintype.card_le_of_injective _ hf
  rw [← Equiv.sum_comp e (fun j ↦ a (f j))]
  refine le_trans (b := ∑ i : Fin m, a (i.castLE hm)) (le_of_eq ?_) ?_
  · symm
    refine sum_bij (fun i _ ↦ i.castLE hm) (by simp) (by simp) ?_ (by simp)
    exact fun i hi ↦ ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩
  · exact sum_le_sum fun i _ ↦ ha (show i.castLE hm ≤ f (e i) from hl i)

/-- The first `m` entries of the sorted tuple have the least sum among all selections of
`m` distinct positions. -/
theorem Fin.prefixSum_sort_le_sum_of_injective (s : Fin n → K) (m : ℕ)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    TauCeti.prefixSum m (s ∘ Tuple.sort s) ≤ ∑ j, s (f j) := by
  let e := Tuple.sort s
  rw [TauCeti.prefixSum_def]
  simpa [e] using prefix_le_sum (s ∘ e) (Tuple.monotone_sort s)
    (e.symm ∘ f) (e.symm.injective.comp hf)

end Weighted
