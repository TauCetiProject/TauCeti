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
public import Mathlib.Algebra.Order.Ring.Defs
public import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Order.Monotone.Monovary
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.GroupWithZero.Basic
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Order estimates for sums and products of finite sequences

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

The initial sum of a sequence with `B kᵢ ≤ kᵢ₊₁` satisfies
`(B - 1) ∑_{i < j} kᵢ ≤ kⱼ - k₀`, without sign assumptions. Retaining `k₀`
gives strict separation for positive lacunary frequencies. For separated integer weights,
signed sums have unique representations; without separation, a signed sum is bounded by
its last nonzero term and the sum of the preceding weights.

In comparisons with the path graph, the squared difference across each edge bounds the sum
of the squared consecutive gaps it crosses when the vertices are ordered by value.

## Main results

* `Fin.sum_le_two_pow_of_le`: if `rₙ ≤ δₙᵢ + ∑_{k < n} r_k` for every `n`, then
  `∑ₖ r_k ≤ 2^(M−1−i)` (the column bound for inverses of unit lower triangular matrices).
* `Fin.sum_le_two_mul_of_two_mul_succ_le`: if `0 ≤ rᵢ` and `2 rᵢ₊₁ ≤ rᵢ`, then
  `∑ᵢ rᵢ ≤ 2 r₀`.
* `Fin.sub_one_mul_sum_Iio_le_sub_of_mul_le`: the initial-sum bound from successive
  ratio inequalities.
* `Fin.two_mul_sum_Iio_lt_of_three_le`: ratio at least three implies strict separation.
* `Fin.eq_of_sum_mul_eq_of_two_mul_sum_Iio_lt`: uniqueness of separated signed sums.
* `Fin.abs_sum_mul_bounds_of_forall_gt_eq_zero`: bounds around the last nonzero signed term.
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

/-- Telescoping the inequalities `B * kᵢ ≤ kᵢ₊₁` bounds an initial sum, retaining the
initial term. Neither `B` nor the sequence needs to be positive. -/
theorem sub_one_mul_sum_Iio_le_sub_of_mul_le {R : Type*} [NonAssocRing R] [Preorder R]
    [IsOrderedAddMonoid R] {n : ℕ} (k : Fin (n + 1) → R) {B : R}
    (hB : ∀ i : Fin n, B * k i.castSucc ≤ k i.succ) (j : Fin (n + 1)) :
    (B - 1) * ∑ i ∈ Finset.Iio j, k i ≤ k j - k 0 := by
  let f (i : ℕ) := if h : i < n + 1 then k ⟨i, h⟩ else 0
  have hf (i : Fin (n + 1)) : f i.val = k i := by simp only [f, dite_eq_left i.isLt]
  have hs : ∑ i ∈ Finset.Iio j, k i = ∑ i ∈ Finset.Ico 0 j.val, f i := by
    rw [← Finset.range_eq_Ico, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio,
      Finset.sum_map]
    simp only [Fin.valEmbedding_apply, hf]
  have h := TauCeti.sub_one_mul_sum_Ico_add_le_of_mul_le (f := f) (c := B)
    (Nat.zero_le j.val) (fun i hi ↦ by
      have hij : i < j.val := (Finset.mem_Ico.mp hi).2
      have hin : i < n := by omega
      simpa only [f, dite_eq_left (by omega : i < n + 1),
        dite_eq_left (by omega : i + 1 < n + 1), Fin.castSucc_mk, Fin.succ_mk] using hB ⟨i, hin⟩)
  rw [← hs, hf j] at h
  have hf0 : f 0 = k 0 := by simpa only [Fin.val_zero] using hf 0
  rw [hf0] at h
  exact le_sub_iff_add_le.mpr h

/-- A positive sequence with successive ratio at least three has each term greater
than twice the sum of its predecessors. -/
theorem two_mul_sum_Iio_lt_of_three_le {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {k : Fin (n + 1) → R}
    (hk0 : 0 < k 0) {B : R} (hB : 3 ≤ B)
    (hlac : ∀ i : Fin n, B * k i.castSucc ≤ k i.succ) :
    ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j := by
  have hk : ∀ i, 0 < k i := by
    intro i
    induction i using Fin.induction with
    | zero => exact hk0
    | succ i ih =>
      exact (mul_pos ((by norm_num : (0 : R) < 3).trans_le hB) ih).trans_le (hlac i)
  intro j
  have hs := sub_one_mul_sum_Iio_le_sub_of_mul_le k hlac j
  have hS : 0 ≤ ∑ i ∈ Finset.Iio j, k i :=
    Finset.sum_nonneg fun i _ ↦ (hk i).le
  have h2 : (2 : R) ≤ B - 1 := le_sub_iff_add_le.mpr (by convert hB using 1; norm_num)
  exact (mul_le_mul_of_nonneg_right h2 hS).trans_lt (hs.trans_lt (sub_lt_self _ hk0))

/-- If all terms after `j` vanish, a finite sum is its `j`-th term plus the sum
of the preceding terms. -/
theorem sum_eq_add_sum_Iio_of_forall_gt_eq_zero {M : Type*} [AddCommMonoid M] {n : ℕ}
    (j : Fin n) (f : Fin n → M) (h : ∀ i, j < i → f i = 0) :
    ∑ i, f i = f j + ∑ i ∈ Finset.Iio j, f i := by
  rw [← Finset.sum_insert (f := f) (by simp : j ∉ Finset.Iio j)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact h i (by simpa using hi)

/-- Under strict separation by twice each preceding sum, signed sums with digits
in `{-1, 0, 1}` have unique representations. -/
theorem eq_of_sum_mul_eq_of_two_mul_sum_Iio_lt {n : ℕ} {k : Fin n → ℤ}
    (hgap : ∀ j, 2 * ∑ i ∈ Finset.Iio j, k i < k j)
    {ε ε' : Fin n → ℤ} (hε : ∀ i, |ε i| ≤ 1) (hε' : ∀ i, |ε' i| ≤ 1)
    (heq : ∑ i, ε i * k i = ∑ i, ε' i * k i) : ε = ε' := by
  have hk : ∀ i, 0 < k i := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have : 0 ≤ ∑ j ∈ Finset.Iio i, k j :=
        Finset.sum_nonneg fun j hj ↦ (ih j (Finset.mem_Iio.mp hj)).le
      linarith [hgap i]
  by_contra hne
  let c := fun i ↦ ε i - ε' i
  have hc0 : c ≠ 0 := by
    intro h
    apply hne
    funext i
    exact sub_eq_zero.mp (congrFun h i)
  obtain ⟨j, hjne, hz⟩ := TauCeti.exists_ne_zero_forall_gt_eq_zero c hc0
  have hc (i) : |c i| ≤ 2 := (abs_sub _ _).trans (by linarith [hε i, hε' i])
  have hcj : 1 ≤ |c j| := by
    have : 0 < |c j| := abs_pos.mpr hjne
    omega
  have hsum := j.sum_eq_add_sum_Iio_of_forall_gt_eq_zero (fun i ↦ c i * k i)
    (fun i hi ↦ by rw [hz i hi, zero_mul])
  have hsum0 : ∑ i, c i * k i = 0 := by
    simpa [c, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr heq
  have hb : |∑ i ∈ Finset.Iio j, c i * k i| ≤ 2 * ∑ i ∈ Finset.Iio j, k i := by
    calc
      _ ≤ ∑ i ∈ Finset.Iio j, |c i * k i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iio j, 2 * k i := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_pos (hk i)]
        exact mul_le_mul_of_nonneg_right (hc i) (hk i).le
      _ = _ := (Finset.mul_sum ..).symm
  have he : ∑ i ∈ Finset.Iio j, c i * k i = -(c j * k j) := by omega
  rw [he, abs_neg, abs_mul, abs_of_pos (hk j)] at hb
  have := mul_le_mul_of_nonneg_right hcj (hk j).le
  have := hgap j
  linarith

/-- For nonnegative weights and digits of absolute value at most one, if `j` is the last
index with a nonzero digit and `|ε j| = 1`, the absolute value of the signed sum lies
within `∑ i ∈ Finset.Iio j, k i` of `k j`. -/
theorem abs_sum_mul_bounds_of_forall_gt_eq_zero {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {k : Fin n → R}
    (hk : ∀ i, 0 ≤ k i) {ε : Fin n → R} (hε : ∀ i, |ε i| ≤ 1)
    (j : Fin n) (hj : |ε j| = 1) (hz : ∀ i, j < i → ε i = 0) :
    k j - ∑ i ∈ Finset.Iio j, k i ≤ |∑ i, ε i * k i| ∧
      |∑ i, ε i * k i| ≤ k j + ∑ i ∈ Finset.Iio j, k i := by
  have hs := j.sum_eq_add_sum_Iio_of_forall_gt_eq_zero (fun i ↦ ε i * k i)
    (fun i hi ↦ by simp [hz i hi])
  have hd : |ε j * k j| = k j := by rw [abs_mul, hj, abs_of_nonneg (hk j), one_mul]
  have hb : |∑ i ∈ Finset.Iio j, ε i * k i| ≤ ∑ i ∈ Finset.Iio j, k i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hk i)]
    simpa using mul_le_mul_of_nonneg_right (hε i) (hk i)
  constructor
  · have h := abs_sub_abs_le_abs_sub (ε j * k j) (∑ i, ε i * k i)
    have he : ε j * k j - ∑ i, ε i * k i = -(∑ i ∈ Finset.Iio j, ε i * k i) := by
      rw [hs]
      abel
    rw [he, abs_neg, hd] at h
    exact sub_le_iff_le_add.mpr
      ((sub_le_iff_le_add.mp (h.trans hb)).trans_eq (add_comm _ _))
  · have h := abs_add_le (ε j * k j) (∑ i ∈ Finset.Iio j, ε i * k i)
    rw [← hs, hd] at h
    exact h.trans (add_le_add le_rfl hb)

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
