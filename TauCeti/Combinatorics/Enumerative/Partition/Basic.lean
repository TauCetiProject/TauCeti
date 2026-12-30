/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Algebra.BigOperators.Multiset.PowSum
import TauCeti.Algebra.Ring.Parity
import TauCeti.Data.Multiset.Filter
import TauCeti.Data.Multiset.Replicate
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Data.Nat.Pow

/-!
# Named partitions

This file records some partitions of `n` that are referred to by name.  Two of them are the
extremes: `Nat.Partition.ones n = (1ⁿ)`, the finest partition, into `n` parts equal to `1`, is the
opposite extreme to Mathlib's coarsest partition `Nat.Partition.indiscrete n = (n)`, whose parts
are the single part `n` when `n ≠ 0`, and none when `n = 0`.  The third is
`Nat.Partition.singletonSecondRow n = (n+1, 1)`, the partition of `n+2` with two parts whose
second part is a single box; it is written at `n+2` so that both parts are positive with no
hypothesis on `n`.

It also records `TauCeti.parts_equivCast`: transporting a partition along an equality of the number
being partitioned leaves its parts alone, and `TauCeti.sigmaPartition_ext`: partitions of possibly
different numbers with the same parts are equal in `Σ n, n.Partition`. A partition of `n` has at
most `n` parts (`Nat.Partition.card_parts_le`), and at most `n / (u + 1)` parts when every part
exceeds `u` (`Nat.Partition.add_one_mul_card_parts_le`), while every positive power of its parts
sums to at least `n` (`Nat.Partition.le_sum_pow_parts`). The first column of its Young diagram has
one cell for each part (`Nat.Partition.sum_map_min_one`). The product of the signs `(-1)^(i + 1)`
over the parts `i` is `(-1)^(n - ℓ)`, for `ℓ` the number of parts
(`Nat.Partition.prod_map_neg_one_pow_add_one`). Two partitions, even of different numbers,
have the same parts exactly when their positive-part counts agree
(`Nat.Partition.parts_eq_iff_count_succ`); zero never occurs as a part, so filtering the parts by
positivity keeps them all (`Nat.Partition.filter_pos_parts`), a partition has no parts only when
partitioning zero (`Nat.Partition.parts_eq_zero_iff`), so that any partition with a part is one of a
nonzero number (`Nat.Partition.ne_zero_of_mem_parts`), it has at most one part only when it is the
coarsest partition (`Nat.Partition.card_parts_le_one_iff`), and every part equals one only when it
is the finest partition (`Nat.Partition.eq_ones_iff`). Unless a partition of `n` is the single
part `(n)`, all of its parts are smaller than `n` (`Nat.Partition.lt_of_mem_parts`). Finally,
`Nat.Partition.sum_sort_parts` and `Nat.Partition.sort_parts_injective` say that the decreasingly
sorted parts of a partition of `n` sum to `n` and determine the partition,
`Nat.Partition.partsEquiv` identifies the partitions of `n` with the multisets of positive
integers summing to `n`, of which there are therefore only finitely many
(`Nat.Partition.finite_setOf_forall_pos_sum_eq`), and `Nat.Partition.map_add_map_sub_parts` says
that lowering every part by `c` and raising it back recovers the parts when every part is at least
`c`.
Lowering every part by `c` thus identifies the partitions of `n + c k` into `k` parts larger than
`l + c` with the partitions of `n` into `k` parts larger than `l`, also when a shift-invariant
condition is imposed on the parts
(`Nat.Partition.card_filter_forall_add_lt_eq_card_filter_forall_lt`).
Removing the first column of the Young diagram, `Nat.Partition.removeFirstColumnEquiv`, identifies
the partitions of `m + b` into exactly `b` parts with the partitions of `m` into at most `b` parts.

For `k ≠ 1`, the sum of the `k`-th powers of the parts equals `n` exactly for `(1ⁿ)`
(`Nat.Partition.sum_pow_parts_eq_self_iff`). Away from this partition, the sum is at least
`n + 2ᵏ - 2` for `k > 0` (`Nat.Partition.add_two_pow_le_sum_pow_parts_add_two`). For `k ≠ 1`,
the equation `∑ᵢ μᵢᵏ + 2 = n + 2ᵏ` characterizes `(2, 1ⁿ⁻²)`, even at `k = 0` when the sum
counts parts (`Nat.Partition.sum_pow_parts_add_two_eq_iff`). At `k = 2`, the excess over `n`
counts ordered pairs of distinct cells in the same row
(`Nat.Partition.sum_sq_parts_eq_add_two_mul_sum_choose_two`).

Counting parts with multiplicity, `Nat.Partition.sum_mul_count_parts` says that `d` times the
multiplicity of `d`, summed over `d ∈ [1, n]`, is `n`, and for a partition whose parts satisfy a
predicate `S` the sum may be restricted to the `d` with `S d`
(`Nat.Partition.sum_mul_count_parts_of_mem_restricted`). Likewise a product over the parts is a
product of powers over `d ∈ [1, n]`, the exponents being the multiplicities
(`Nat.Partition.prod_map_parts_eq_prod_pow_count`, with the additive form
`Nat.Partition.sum_map_parts_eq_sum_count_nsmul`). For `0 < a` and `j a ≤ n`, removing `j`
copies of `a` is an equivalence `Nat.Partition.partitionWithReplicatePartEquiv` from the
partitions of `n` with at least `j` parts equal to `a` onto the partitions of `n - j a`,
generalizing Mathlib's `Nat.Partition.partitionWithPartEquiv` from `j = 1`. Write `p_S(m)` for
the number of partitions of `m` with parts in `S`. For a permitted part `d > 0` (that is, `S d`),
the partitions of `n` with parts in `S` and at least `j` parts equal to `d` are counted by
`p_S(n - j d)` if `j d ≤ n`, and there are none otherwise
(`Nat.Partition.card_restricted_le_count`). Summing over `j`, for a permitted part `d` (`S d`), the
number of parts equal to `d`, summed over the partitions of `n` with parts in `S`, is
`∑_{1 ≤ j ≤ n / d} p_S(n - j d)` (`Nat.Partition.sum_count_parts_restricted`).
-/

public section

namespace TauCeti

/-- **Transporting a partition along an equality of the number being partitioned does not change
its parts.** -/
theorem parts_equivCast {m l : ℕ} (h : m = l) (p : m.Partition) :
    (Equiv.cast (congrArg Nat.Partition h) p).parts = p.parts := by
  subst h; rfl

/-- **Partitions with the same parts are equal**, even as partitions of a priori different numbers:
the number partitioned is the sum of the parts. -/
@[ext]
theorem sigmaPartition_ext {μ ν : Σ n, _root_.Nat.Partition n} (h : μ.2.parts = ν.2.parts) :
    μ = ν := by
  obtain ⟨n, μ⟩ := μ
  obtain ⟨m, ν⟩ := ν
  obtain rfl : n = m := μ.parts_sum.symm.trans (h ▸ ν.parts_sum)
  obtain rfl : μ = ν := _root_.Nat.Partition.ext h
  rfl

namespace Nat.Partition

/-- The partition `(1ⁿ)` of `n` into `n` parts, each equal to `1`.

This is the finest partition of `n`, opposite to Mathlib's coarsest `Nat.Partition.indiscrete n`,
whose parts are the single part `n` when `n ≠ 0`, and none when `n = 0`.

The parts are exposed only through `Nat.Partition.ones_parts`. -/
def ones (n : ℕ) : n.Partition :=
  _root_.Nat.Partition.ofSums n (Multiset.replicate n 1) (by simp)

@[simp]
theorem ones_parts (n : ℕ) : (ones n).parts = Multiset.replicate n 1 := by
  simp [ones, Multiset.filter_eq_self, Multiset.mem_replicate]

/-- The product of the factorials of the parts of the coarsest partition `(n)` is `n !`.

For `n = 0` this is the empty product, and `0! = 1` agrees with it. -/
@[simp]
theorem prod_map_factorial_indiscrete (n : ℕ) :
    ((_root_.Nat.Partition.indiscrete n).parts.map Nat.factorial).prod = n.factorial := by
  cases n <;> simp

/-- The partition `(n+1, 1)` of `n+2`: two parts, the second a single box.

This is the shape usually written `(n-1, 1)` at `n`; writing it at `n+2` keeps both parts positive
with no hypothesis on `n`.  It is the unique shape with two rows whose second row is a single box,
and the coarsest shape other than `Nat.Partition.indiscrete`.

The parts are exposed only through `Nat.Partition.singletonSecondRow_parts`. -/
def singletonSecondRow (n : ℕ) : (n + 2).Partition :=
  _root_.Nat.Partition.ofSums (n + 2) {n + 1, 1} (by simp)

/-- The parts of `(n+1, 1)`. -/
@[simp]
theorem singletonSecondRow_parts (n : ℕ) : (singletonSecondRow n).parts = {n + 1, 1} := by
  simp [singletonSecondRow, Multiset.filter_eq_self]

/-- The decreasingly sorted parts of `(n+1, 1)`. -/
theorem sort_parts_singletonSecondRow (n : ℕ) :
    (singletonSecondRow n).parts.sort (· ≥ ·) = [n + 1, 1] := by
  rw [singletonSecondRow_parts, Multiset.insert_eq_cons,
    Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

end Nat.Partition

end TauCeti

namespace Nat.Partition

/-- A partition is into distinct odd parts exactly when its parts are odd and pairwise
distinct. -/
theorem mem_oddDistincts {n : ℕ} {μ : n.Partition} :
    μ ∈ oddDistincts n ↔ (∀ i ∈ μ.parts, Odd i) ∧ μ.parts.Nodup := by
  simp only [oddDistincts, odds, distincts, restricted, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and, Nat.not_even_iff_odd]

/-- A partition has no parts if and only if it is a partition of zero. -/
@[simp]
theorem parts_eq_zero_iff {n : ℕ} (p : n.Partition) : p.parts = 0 ↔ n = 0 :=
  ⟨fun h => by simpa [h] using p.parts_sum.symm, fun hn => by subst hn; simp⟩

/-- Every partition of a nonzero integer has at least one part. -/
theorem parts_ne_zero {n : ℕ} (p : n.Partition) (hn : n ≠ 0) : p.parts ≠ 0 :=
  mt p.parts_eq_zero_iff.mp hn

/-- A partition with at least one part is a partition of a nonzero number. -/
theorem ne_zero_of_mem_parts {n m : ℕ} {p : n.Partition} (hm : m ∈ p.parts) : n ≠ 0 := by
  rintro rfl
  simp at hm

/-- Zero has multiplicity zero in every partition. -/
@[simp]
theorem count_parts_zero {n : ℕ} (p : n.Partition) : p.parts.count 0 = 0 :=
  Multiset.count_eq_zero.mpr fun h => (p.parts_pos h).ne' rfl

/-- Every part of a partition is positive, so keeping the positive parts keeps them all. -/
@[simp]
theorem filter_pos_parts {n : ℕ} (p : n.Partition) : p.parts.filter (0 < ·) = p.parts :=
  Multiset.filter_eq_self.mpr fun _ => p.parts_pos

/-- Two partitions have the same parts if and only if every positive number occurs in them with
the same multiplicity, even when the numbers being partitioned are not assumed equal. -/
theorem parts_eq_iff_count_succ {m n : ℕ} {p : m.Partition} {q : n.Partition} :
    p.parts = q.parts ↔ ∀ k, p.parts.count (k + 1) = q.parts.count (k + 1) := by
  refine ⟨fun h k => by rw [h], fun h => Multiset.ext.mpr fun k => ?_⟩
  cases k with
  | zero => simp
  | succ k => exact h k

/-- If every part of a partition of `n` is larger than `u`, then the partition has at most
`n / (u + 1)` parts: `(u + 1)` times the number of parts is at most `n`. -/
theorem add_one_mul_card_parts_le {n u : ℕ} (μ : n.Partition) (h : ∀ i ∈ μ.parts, u < i) :
    (u + 1) * μ.parts.card ≤ n := by
  simpa [μ.parts_sum, Nat.mul_comm] using μ.parts.card_nsmul_le_sum (a := u + 1) h

/-- **A partition of `n` has at most `n` parts**, since every part is at least `1`. -/
theorem card_parts_le {n : ℕ} (μ : n.Partition) : μ.parts.card ≤ n := by
  simpa using μ.add_one_mul_card_parts_le (u := 0) fun _ hx => μ.parts_pos hx

/-- Complementing a selection of occurrences complements its sum in the total degree. -/
theorem sum_parts_sub {n : ℕ} (μ : n.Partition) {u : Multiset ℕ} (hu : u ≤ μ.parts) :
    (μ.parts - u).sum = n - u.sum := by
  have h := congrArg Multiset.sum (Multiset.sub_add_cancel hu)
  rw [Multiset.sum_add, μ.parts_sum] at h
  exact Nat.eq_sub_of_add_eq h

/-- **The first column of a partition has one cell for each part**: every part is at least `1`, so
truncating the parts at `1` and summing counts them. -/
@[simp]
theorem sum_map_min_one {n : ℕ} (μ : n.Partition) :
    (μ.parts.map (min 1)).sum = Multiset.card μ.parts := by
  rw [Multiset.map_congr rfl fun i hi => min_eq_left (μ.parts_pos hi), Multiset.map_const',
    Multiset.sum_replicate, smul_eq_mul, mul_one]

/-- **The sign of a partition**: the product of `(-1)^(i + 1)` over the parts `i` of a partition of
`n` with `ℓ` parts is `(-1)^(n - ℓ)`, the sign of a permutation whose cycle type is the
partition. -/
theorem prod_map_neg_one_pow_add_one {M : Type*} [CommMonoid M] [HasDistribNeg M] {n : ℕ}
    (μ : n.Partition) :
    (μ.parts.map fun i => (-1 : M) ^ (i + 1)).prod = (-1) ^ (n - μ.parts.card) := by
  have h : (μ.parts.map (· + 1)).sum = μ.parts.card + n := by
    simp [Multiset.sum_map_add, μ.parts_sum, add_comm]
  rw [Multiset.prod_map_pow_eq_pow_sum, h,
    TauCeti.neg_one_pow_add_eq_sub μ.card_parts_le]

/-- A partition of `n` has at most one part if and only if it is the coarsest partition
`Nat.Partition.indiscrete n`. -/
@[simp]
theorem card_parts_le_one_iff {n : ℕ} (p : n.Partition) :
    p.parts.card ≤ 1 ↔ p = indiscrete n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact iff_of_true (by simp) (Subsingleton.elim _ _)
  refine ⟨fun hle => Nat.Partition.ext ?_, by rintro rfl; simp [indiscrete_parts hn]⟩
  -- A nonempty multiset with at most one element is a singleton `{a}`, and `a` is the sum `n`.
  obtain ⟨a, ha⟩ :=
    Multiset.card_eq_one.mp (hle.antisymm (Multiset.card_pos.mpr (p.parts_ne_zero hn)))
  have hsum : a = n := by rw [← p.parts_sum, ha, Multiset.sum_singleton]
  rw [ha, indiscrete_parts hn, hsum]

/-- A partition of `n` is the finest partition `(1ⁿ)` if and only if every part equals `1`. -/
theorem eq_ones_iff {n : ℕ} (p : n.Partition) :
    p = TauCeti.Nat.Partition.ones n ↔ ∀ x ∈ p.parts, x = 1 := by
  refine ⟨fun h x hx => ?_, fun h => Nat.Partition.ext ?_⟩
  · rw [h, TauCeti.Nat.Partition.ones_parts] at hx
    exact Multiset.eq_of_mem_replicate hx
  · simpa only [p.parts_sum, Nat.div_one, TauCeti.Nat.Partition.ones_parts] using
      Multiset.eq_replicate_sum_div_of_forall_eq h (Multiset.count_eq_zero.mp p.count_parts_zero)

/-- For every positive exponent `k`, the sum of the `k`-th powers of the parts of a partition of
`n` is at least `n`. -/
theorem le_sum_pow_parts {n k : ℕ} (μ : n.Partition) (hk : k ≠ 0) :
    n ≤ (μ.parts.map (· ^ k)).sum :=
  μ.parts_sum.ge.trans <| Multiset.sum_le_sum_map _ fun x _ => Nat.le_self_pow hk x

section PowerSums

variable {n : ℕ} (μ : n.Partition)

/-- The sum of the squares of the parts of a partition of `n` equals `n` plus twice the sum of
`x.choose 2` over its parts `x`. -/
theorem sum_sq_parts_eq_add_two_mul_sum_choose_two :
    (μ.parts.map (· ^ 2)).sum = n + 2 * (μ.parts.map (·.choose 2)).sum := by
  simp_rw [Nat.sq_eq_add_two_mul_choose_two]
  rw [Multiset.sum_map_add, Multiset.map_id', parts_sum, Multiset.sum_map_mul_left]

/-- For every exponent `k ≠ 1`, the sum of the `k`-th powers of the parts of a partition of `n`
equals `n` if and only if it is the finest partition `(1ⁿ)`. -/
theorem sum_pow_parts_eq_self_iff {k : ℕ} (hk : k ≠ 1) :
    (μ.parts.map (· ^ k)).sum = n ↔ μ = TauCeti.Nat.Partition.ones n := by
  refine ⟨fun h => (eq_ones_iff μ).mpr fun x hx => ?_, fun h => by
    simp [h, TauCeti.Nat.Partition.ones_parts]⟩
  by_contra hx1
  have hx2 : 1 < x := by have := μ.parts_pos hx; omega
  have heq : (μ.parts.map (· ^ k)).sum = (μ.parts.map id).sum := by
    rw [Multiset.map_id, parts_sum, h]
  rcases eq_or_ne k 0 with rfl | hk0
  · have hlt := Multiset.sum_lt_sum (s := μ.parts) (f := (· ^ 0)) (g := id)
      (fun y hy => μ.parts_pos hy) ⟨x, hx, by simpa using hx2⟩
    exact hlt.ne heq
  · have hxpow : x < x ^ k := by simpa using Nat.pow_lt_pow_right hx2 (by omega : 1 < k)
    have hlt := Multiset.sum_lt_sum (s := μ.parts) (f := id) (g := (· ^ k))
      (fun y _ => Nat.le_self_pow hk0 y) ⟨x, hx, hxpow⟩
    exact hlt.ne heq.symm

private theorem exists_cons_of_ne_ones (h : μ ≠ TauCeti.Nat.Partition.ones n) :
    ∃ (x : ℕ) (s : Multiset ℕ), 2 ≤ x ∧ μ.parts = x ::ₘ s ∧ x + s.sum = n := by
  rw [Ne, eq_ones_iff] at h
  push Not at h
  obtain ⟨x, hx, hne⟩ := h
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hx
  refine ⟨x, s, by have := μ.parts_pos hx; omega, hs, ?_⟩
  simpa only [hs, Multiset.sum_cons] using μ.parts_sum

/-- Away from the finest partition `(1ⁿ)`, for every positive exponent `k`, the sum of the `k`-th
powers of the parts of a partition of `n` satisfies `n + 2 ^ k ≤ ∑ᵢ μᵢᵏ + 2`. -/
theorem add_two_pow_le_sum_pow_parts_add_two {k : ℕ} (hk : k ≠ 0)
    (h : μ ≠ TauCeti.Nat.Partition.ones n) :
    n + 2 ^ k ≤ (μ.parts.map (· ^ k)).sum + 2 := by
  obtain ⟨x, s, hx, hs, hsum⟩ := exists_cons_of_ne_ones μ h
  have hle : s.sum ≤ (s.map (· ^ k)).sum :=
    Multiset.sum_le_sum_map _ fun y _ => Nat.le_self_pow hk y
  have hxpow : 2 ^ k + x ≤ x ^ k + 2 := by
    rcases hx.eq_or_lt with rfl | hx
    · exact le_rfl
    rcases eq_or_ne k 1 with rfl | hk1
    · simp [add_comm]
    exact (Nat.pow_add_lt_pow_add hx hx.le (by omega : 1 < k)).le
  simp only [hs, Multiset.map_cons, Multiset.sum_cons]
  omega

/-- For every exponent `k ≠ 1`, the sum of the `k`-th powers of the parts of a partition of `n`
satisfies `∑ᵢ μᵢᵏ + 2 = n + 2 ^ k` if and only if its parts are `(2, 1ⁿ⁻²)`. Both sides are false
for `n < 2`. -/
theorem sum_pow_parts_add_two_eq_iff {k : ℕ} (hk : k ≠ 1) :
    (μ.parts.map (· ^ k)).sum + 2 = n + 2 ^ k ↔
      μ.parts = 2 ::ₘ Multiset.replicate (n - 2) 1 := by
  constructor
  · intro h
    have hne : μ ≠ TauCeti.Nat.Partition.ones n := by
      intro hones
      rw [(sum_pow_parts_eq_self_iff μ hk).mpr hones, Nat.add_left_cancel_iff] at h
      exact hk (Nat.pow_right_injective (le_refl 2) (by simpa using h.symm))
    obtain ⟨x, s, hx2, hs, hsum⟩ := exists_cons_of_ne_ones μ hne
    let ν : s.sum.Partition := ⟨s, fun hy => μ.parts_pos (by simp [hs, hy]), rfl⟩
    have hmap : x ^ k + (s.map (· ^ k)).sum + 2 = n + 2 ^ k := by simpa [hs] using h
    have hx_eq : x = 2 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · have hcard : s.card ≤ s.sum := ν.card_parts_le
        simp only [pow_zero, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
          mul_one] at hmap
        omega
      · by_contra hxne
        have hle : s.sum ≤ (s.map (· ^ k)).sum := ν.le_sum_pow_parts hk0
        have := Nat.pow_add_lt_pow_add (hx2.lt_of_ne (Ne.symm hxne)) hx2 (by omega : 1 < k)
        omega
    have hspow : (s.map (· ^ k)).sum = s.sum := by subst hx_eq; omega
    have hν : ν = TauCeti.Nat.Partition.ones s.sum := (sum_pow_parts_eq_self_iff ν hk).mp hspow
    have hsparts : s = Multiset.replicate s.sum 1 := by
      simpa [ν, TauCeti.Nat.Partition.ones_parts] using congrArg Partition.parts hν
    have hssum : s.sum = n - 2 := by omega
    rw [hs, hx_eq, hsparts, hssum]
  · intro h
    have hsum := congrArg Multiset.sum h
    simp only [parts_sum, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    simp only [h, Multiset.map_cons, Multiset.map_replicate, one_pow, Multiset.sum_cons,
      Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

end PowerSums

/-- A partition of `n` is the same as a multiset of positive integers summing to `n`: the
equivalence sends a partition to its parts, and its inverse is the structure constructor. -/
def partsEquiv (n : ℕ) : n.Partition ≃ {s : Multiset ℕ // (∀ i ∈ s, 0 < i) ∧ s.sum = n} where
  toFun μ := ⟨μ.parts, fun _ => μ.parts_pos, μ.parts_sum⟩
  invFun s := ⟨s.val, fun hi => s.property.1 _ hi, s.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The image of a partition under `Nat.Partition.partsEquiv` is its multiset of parts. -/
@[simp]
theorem coe_partsEquiv_apply {n : ℕ} (μ : n.Partition) :
    (partsEquiv n μ : Multiset ℕ) = μ.parts := (rfl)

/-- The partition with a given multiset of positive parts has these parts. -/
@[simp]
theorem parts_partsEquiv_symm_apply {n : ℕ}
    (s : {s : Multiset ℕ // (∀ i ∈ s, 0 < i) ∧ s.sum = n}) :
    ((partsEquiv n).symm s).parts = s := (rfl)

/-- There are only finitely many multisets of positive integers with a given sum. -/
theorem finite_setOf_forall_pos_sum_eq (n : ℕ) :
    {s : Multiset ℕ | (∀ i ∈ s, 0 < i) ∧ s.sum = n}.Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (partsEquiv n))

/-- Every part of a partition of `n` is smaller than `n`, unless the partition is the single
part `(n)`. -/
theorem lt_of_mem_parts {n i : ℕ} {μ : n.Partition} (hμ : μ.parts ≠ {n}) (hi : i ∈ μ.parts) :
    i < n := by
  refine (le_of_mem_parts hi).lt_of_ne fun hin => hμ ?_
  subst hin
  -- Removing the part `i` leaves a partition of `0`, which has no parts.
  have h0 := (partitionWithPartEquiv (μ.parts_pos hi) le_rfl ⟨μ, hi⟩).parts_eq_zero_iff.mpr
    (Nat.sub_self _)
  rw [partitionWithPartEquiv_apply_parts] at h0
  rw [← Multiset.cons_erase hi, h0, Multiset.cons_zero]

/-- The decreasingly sorted parts of a partition of `n` sum to `n`. -/
@[simp]
theorem sum_sort_parts {n : ℕ} (μ : n.Partition) : (μ.parts.sort (· ≥ ·)).sum = n := by
  rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]

/-- A partition is determined by its decreasingly sorted parts. -/
theorem sort_parts_injective {n : ℕ} :
    Function.Injective fun μ : n.Partition => μ.parts.sort (· ≥ ·) :=
  fun μ ν h => Nat.Partition.ext <| by simpa using congrArg ((↑) : List ℕ → Multiset ℕ) h

/-- If every part of a partition is at least `c`, subtracting `c` from each part and adding it
back recovers the parts. -/
theorem map_add_map_sub_parts {n c : ℕ} (μ : n.Partition) (h : ∀ i ∈ μ.parts, c ≤ i) :
    (μ.parts.map (· - c)).map (· + c) = μ.parts := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id μ.parts]
  exact Multiset.map_congr rfl fun i hi => Nat.sub_add_cancel (h i hi)

/-- Subtracting one from each part of a partition and adding it back recovers the parts. -/
theorem map_add_one_map_sub_one_parts {n : ℕ} (μ : n.Partition) :
    (μ.parts.map (· - 1)).map (· + 1) = μ.parts :=
  μ.map_add_map_sub_parts fun _ hi => μ.parts_pos hi

/-- **Removing the first column** of the Young diagram: lowering every part by one and dropping the
parts that become zero identifies the partitions of `m + b` into exactly `b` parts with the
partitions of `m` into at most `b` parts. The inverse adds a first column of `b` cells: it pads the
parts with `b - ℓ` zeros, where `ℓ` is the number of parts, and raises every part by one. -/
def removeFirstColumnEquiv (m b : ℕ) :
    {μ : (m + b).Partition // Multiset.card μ.parts = b} ≃
      {ν : m.Partition // Multiset.card ν.parts ≤ b} where
  toFun μ := ⟨ofSums m (μ.val.parts.map (· - 1)) (by
      have h := congrArg Multiset.sum μ.val.map_add_one_map_sub_one_parts
      simp [Multiset.sum_map_add, μ.val.parts_sum, μ.prop] at h
      omega), by
    simpa [μ.prop] using
      Multiset.card_le_card (Multiset.filter_le (· ≠ 0) (μ.val.parts.map (· - 1)))⟩
  invFun ν := ⟨⟨(ν.val.parts + Multiset.replicate (b - Multiset.card ν.val.parts) 0).map (· + 1),
      fun hi => by
        obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hi
        omega, by
        have := ν.prop
        simp [Multiset.sum_map_add, ν.val.parts_sum]
        omega⟩, by
      have := ν.prop
      simp only [Multiset.card_map, Multiset.card_add, Multiset.card_replicate]
      omega⟩
  left_inv μ := by
    -- The parts of `μ` lowered by one are the nonzero ones together with `b - ℓ` zeros.
    have hc := congrArg Multiset.card
      (Multiset.filter_ne_add_replicate_count (μ.val.parts.map (· - 1)) 0)
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_map, μ.prop] at hc
    refine Subtype.ext (Nat.Partition.ext ?_)
    conv_rhs => rw [← μ.val.map_add_one_map_sub_one_parts]
    dsimp only
    rw [ofSums_parts, show b - Multiset.card ((μ.val.parts.map (· - 1)).filter (· ≠ 0)) =
      (μ.val.parts.map (· - 1)).count 0 by omega, Multiset.filter_ne_add_replicate_count]
  right_inv ν := by
    refine Subtype.ext (Nat.Partition.ext ?_)
    simp only [ofSums_parts, Multiset.map_map, Function.comp_def, Nat.add_sub_cancel,
      Multiset.map_id', Multiset.filter_add]
    rw [Multiset.filter_eq_self.2 fun i hi => (ν.val.parts_pos hi).ne',
      Multiset.filter_eq_nil.2 fun i hi => by simp [Multiset.eq_of_mem_replicate hi], add_zero]

/-- Removing the first column lowers every part by one and drops the parts that become zero. -/
@[simp]
theorem removeFirstColumnEquiv_apply_parts {m b : ℕ}
    (μ : {μ : (m + b).Partition // Multiset.card μ.parts = b}) :
    (removeFirstColumnEquiv m b μ : m.Partition).parts =
      (μ.val.parts.map (· - 1)).filter (· ≠ 0) := by
  dsimp only [removeFirstColumnEquiv, Equiv.coe_fn_mk]
  exact ofSums_parts _ _ _

/-- Adding a first column of `b` cells pads the parts with zeros to `b` parts and raises every part
by one. -/
@[simp]
theorem removeFirstColumnEquiv_symm_apply_parts {m b : ℕ}
    (ν : {ν : m.Partition // Multiset.card ν.parts ≤ b}) :
    ((removeFirstColumnEquiv m b).symm ν : (m + b).Partition).parts =
      (ν.val.parts + Multiset.replicate (b - Multiset.card ν.val.parts) 0).map (· + 1) := by
  dsimp [removeFirstColumnEquiv]

open Finset in
/-- **Lowering every part by `c`** identifies the partitions of `n + c k` into `k` parts, all
larger than `l + c`, with the partitions of `n` into `k` parts, all larger than `l`. The same
condition `P` on the parts may be imposed on both sides, provided raising every part by `c` does not
change it. -/
theorem card_filter_forall_add_lt_eq_card_filter_forall_lt (k l c n : ℕ) (P : Multiset ℕ → Prop)
    [DecidablePred P] (hP : ∀ s, P (s.map (· + c)) ↔ P s) :
    #{μ : (n + c * k).Partition |
        P μ.parts ∧ Multiset.card μ.parts = k ∧ ∀ i ∈ μ.parts, l + c < i} =
      #{ν : n.Partition | P ν.parts ∧ Multiset.card ν.parts = k ∧ ∀ i ∈ ν.parts, l < i} := by
  have sum_map_add (s : Multiset ℕ) : (s.map (· + c)).sum = s.sum + c * Multiset.card s := by
    simp [Multiset.sum_map_add, Nat.mul_comm]
  -- Every part of `μ` exceeds `c`, so lowering the parts by `c` is undone by raising them.
  have hc {μ : (n + c * k).Partition} (hμ : ∀ i ∈ μ.parts, l + c < i) :
      (μ.parts.map (· - c)).map (· + c) = μ.parts :=
    μ.map_add_map_sub_parts fun i hi => by have := hμ i hi; omega
  refine card_bij'
    (fun μ hμ => ⟨μ.parts.map (· - c), fun hi => ?pos, ?sum⟩)
    (fun ν hν => ⟨ν.parts.map (· + c), fun hi => ?pos', ?sum'⟩) ?mem ?mem' ?inv ?inv'
  case pos =>
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hi
    have := (mem_filter.1 hμ).2.2.2 a ha
    omega
  case pos' =>
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hi
    have := ν.parts_pos ha
    omega
  case sum =>
    obtain ⟨-, -, hk, hl⟩ := mem_filter.1 hμ
    have h := congrArg Multiset.sum (hc hl)
    rw [sum_map_add, Multiset.card_map, hk, μ.parts_sum] at h
    omega
  case sum' => rw [sum_map_add, ν.parts_sum, (mem_filter.1 hν).2.2.1]
  case mem =>
    intro μ hμ
    obtain ⟨-, hP', hk, hl⟩ := mem_filter.1 hμ
    refine mem_filter.2 ⟨mem_univ _, (hP _).1 (by rwa [hc hl]), by simpa using hk, fun i hi => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hi
    have := hl a ha
    omega
  case mem' =>
    intro ν hν
    obtain ⟨-, hP', hk, hl⟩ := mem_filter.1 hν
    refine mem_filter.2 ⟨mem_univ _, (hP _).2 hP', by simpa using hk, fun i hi => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hi
    have := hl a ha
    omega
  case inv => exact fun μ hμ => Nat.Partition.ext (hc (mem_filter.1 hμ).2.2.2)
  case inv' =>
    intro ν _
    ext1
    simp [Multiset.map_map]


section Multiplicity

open Finset

/-- **A product over the parts of a partition of `n`, by multiplicity**: the product of `f i` over
the parts `i` is the product of `f i ^ mᵢ` over `i ∈ [1, n]`, where `mᵢ` is the multiplicity of
`i`. -/
@[to_additive sum_map_parts_eq_sum_count_nsmul
/-- **A sum over the parts of a partition of `n`, by multiplicity**: the sum of `f i` over the parts
`i` is the sum of `mᵢ • f i` over `i ∈ [1, n]`, where `mᵢ` is the multiplicity of `i`. -/]
theorem prod_map_parts_eq_prod_pow_count {M : Type*} [CommMonoid M] {n : ℕ} (μ : n.Partition)
    (f : ℕ → M) : (μ.parts.map f).prod = ∏ i ∈ Icc 1 n, f i ^ μ.parts.count i := by
  rw [prod_multiset_map_count]
  refine prod_subset (fun i hi => ?_) fun i _ hi => ?_
  · rw [Multiset.mem_toFinset] at hi
    exact mem_Icc.2 ⟨μ.parts_pos hi, μ.le_of_mem_parts hi⟩
  · rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 hi), pow_zero]

/-- **The parts of a partition, counted with multiplicity, sum to `n`**: summing `d` times the
multiplicity of `d` over `d ∈ [1, n]` gives `n`. -/
theorem sum_mul_count_parts {n : ℕ} (μ : n.Partition) :
    ∑ d ∈ Icc 1 n, d * μ.parts.count d = n := by
  simpa [mul_comm, μ.parts_sum] using (μ.sum_map_parts_eq_sum_count_nsmul id).symm

/-- For a partition with parts in `S`, the sum in `Nat.Partition.sum_mul_count_parts` may be
restricted to the permitted values `d ∈ [1, n]`: the parts, counted with multiplicity, still sum
to `n`. -/
theorem sum_mul_count_parts_of_mem_restricted {n : ℕ} {S : ℕ → Prop} [DecidablePred S]
    {μ : n.Partition} (hμ : μ ∈ restricted n S) :
    ∑ d ∈ Icc 1 n with S d, d * μ.parts.count d = n := by
  rw [sum_filter_of_ne fun d _ h => ?_, sum_mul_count_parts]
  simp only [restricted, mem_filter, mem_univ, true_and] at hμ
  exact hμ d (Multiset.count_ne_zero.1 (right_ne_zero_of_mul h))

/-- The parts of a partition of `n` with at least `j` parts equal to `a` contain `j` copies of `a`,
so `j a ≤ n`. -/
theorem mul_le_of_le_count {n a j : ℕ} {μ : n.Partition} (h : j ≤ μ.parts.count a) :
    j * a ≤ n := by
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 h)
  have := congrArg Multiset.sum ht
  rw [μ.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
  lia

/-- **Removing copies of a part.** For `0 < a` and `j a ≤ n`, the partitions of `n` with at least
`j` parts equal to `a` are equivalent to the partitions of `n - j a`: the forward map removes `j`
copies of `a`, and the inverse adds them back. For `j = 1` this is
`Nat.Partition.partitionWithPartEquiv`. -/
def partitionWithReplicatePartEquiv {n a j : ℕ} (ha : 0 < a) (h : j * a ≤ n) :
    {μ : n.Partition // j ≤ μ.parts.count a} ≃ (n - j * a).Partition where
  toFun μ :=
    { parts := μ.val.parts - Multiset.replicate j a
      parts_pos := fun hi => μ.val.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
      parts_sum := by
        have hle := Multiset.le_count_iff_replicate_le.1 μ.property
        have := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
        rw [Multiset.sum_add, μ.val.parts_sum, Multiset.sum_replicate, smul_eq_mul] at this
        lia }
  invFun ν :=
    ⟨{ parts := Multiset.replicate j a + ν.parts
       parts_pos := by grind [Multiset.eq_of_mem_replicate, ν.parts_pos]
       parts_sum := by
         rw [Multiset.sum_add, ν.parts_sum, Multiset.sum_replicate, smul_eq_mul]
         lia },
      by simp⟩
  left_inv μ := Subtype.ext <| Nat.Partition.ext <|
    add_tsub_cancel_of_le (Multiset.le_count_iff_replicate_le.1 μ.property)
  right_inv ν := Nat.Partition.ext <| add_tsub_cancel_left _ _

/-- The forward map of `Nat.Partition.partitionWithReplicatePartEquiv` removes `j` copies of `a`
from the parts. -/
@[simp]
theorem partitionWithReplicatePartEquiv_apply_parts {n a j : ℕ} (ha : 0 < a) (h : j * a ≤ n)
    (μ : {μ : n.Partition // j ≤ μ.parts.count a}) :
    (partitionWithReplicatePartEquiv ha h μ).parts = μ.val.parts - Multiset.replicate j a := by
  dsimp [partitionWithReplicatePartEquiv]

/-- The inverse of `Nat.Partition.partitionWithReplicatePartEquiv` adds `j` copies of `a` to the
parts. -/
@[simp]
theorem partitionWithReplicatePartEquiv_symm_apply_parts {n a j : ℕ} (ha : 0 < a)
    (h : j * a ≤ n) (ν : (n - j * a).Partition) :
    ((partitionWithReplicatePartEquiv ha h).symm ν).val.parts =
      Multiset.replicate j a + ν.parts := by
  dsimp [partitionWithReplicatePartEquiv]

/-- **Removing copies of a permitted part.** For `d > 0` with `S d`, the partitions of `n` with
parts in `S` and at least `j` parts equal to `d` are counted by `p_S(n - j d)` if `j d ≤ n`, and
there are none otherwise. -/
theorem card_restricted_le_count {n d : ℕ} (j : ℕ) (S : ℕ → Prop) [DecidablePred S]
    (hd : 0 < d) (hSd : S d) :
    #{μ ∈ restricted n S | j ≤ μ.parts.count d} =
      if j * d ≤ n then #(restricted (n - j * d) S) else 0 := by
  split_ifs with h
  · set e := partitionWithReplicatePartEquiv hd h
    refine card_bij' (fun μ hμ => e ⟨μ, (mem_filter.1 hμ).2⟩) (fun ν _ => (e.symm ν).val)
      ?_ ?_ ?_ ?_
    · intro μ hμ
      simp only [restricted, mem_filter, mem_univ, true_and] at hμ ⊢
      intro i hi
      exact hμ.1 i (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
    · intro ν hν
      simp only [restricted, mem_filter, mem_univ, true_and] at hν ⊢
      refine ⟨?_, (e.symm ν).property⟩
      rw [partitionWithReplicatePartEquiv_symm_apply_parts]
      grind [Multiset.eq_of_mem_replicate]
    · intro μ hμ
      simp
    · intro ν hν
      simp
  · exact Finset.card_eq_zero.2 (filter_eq_empty_iff.2 fun μ _ hμ => h (mul_le_of_le_count hμ))

/-- **Total multiplicity of a permitted part.** For `d` with `S d`, the number of parts equal
to `d`, summed over the partitions of `n` with parts in `S`, is `∑_{1 ≤ j ≤ n / d} p_S(n - j d)`. -/
theorem sum_count_parts_restricted {n d : ℕ} (S : ℕ → Prop) [DecidablePred S] (hSd : S d) :
    ∑ μ ∈ restricted n S, μ.parts.count d =
      ∑ j ∈ Icc 1 (n / d), #(restricted (n - j * d) S) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [count_parts_zero]
  -- The multiplicity of `d` in `μ` is the number of `j ∈ [1, n / d]` with `j ≤ count d μ`.
  have hcount (μ : n.Partition) :
      μ.parts.count d = #{j ∈ Icc 1 (n / d) | j ≤ μ.parts.count d} := by
    have hle : μ.parts.count d ≤ n / d :=
      (Nat.le_div_iff_mul_le hd).2 (mul_le_of_le_count le_rfl)
    rw [show {j ∈ Icc 1 (n / d) | j ≤ μ.parts.count d} = Icc 1 (μ.parts.count d) by
      ext j; simp only [mem_filter, mem_Icc]; lia, Nat.card_Icc, Nat.add_sub_cancel]
  rw [sum_congr rfl fun μ _ => hcount μ]
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← card_filter, card_restricted_le_count j S hd hSd,
    ite_eq_left ((Nat.le_div_iff_mul_le hd).1 (mem_Icc.1 hj).2)]

end Multiplicity

end Nat.Partition
