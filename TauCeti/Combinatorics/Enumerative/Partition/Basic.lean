/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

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
sums to at least `n` (`Nat.Partition.le_sum_pow_parts`). Two partitions, even of different numbers,
have the same parts exactly when their positive-part counts agree
(`Nat.Partition.parts_eq_iff_count_succ`); zero never occurs as a part, so filtering the parts by
positivity keeps them all (`Nat.Partition.filter_pos_parts`), a partition has no parts only when
partitioning zero (`Nat.Partition.parts_eq_zero_iff`), and it has at most one part only when it is
the coarsest partition (`Nat.Partition.card_parts_le_one_iff`). Finally,
`Nat.Partition.sum_sort_parts` and `Nat.Partition.sort_parts_injective` say that the decreasingly
sorted parts of a partition of `n` sum to `n` and determine the partition, and
`Nat.Partition.map_add_map_sub_parts` says that lowering every part by `c` and raising it back
recovers the parts when every part is at least `c`. Lowering every part by `c` thus identifies the
partitions of `n + c k` into `k` parts larger than `l + c` with the partitions of `n` into `k` parts
larger than `l`, also when a shift-invariant condition is imposed on the parts
(`Nat.Partition.card_filter_forall_add_lt_eq_card_filter_forall_lt`).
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

/-- A partition has no parts if and only if it is a partition of zero. -/
@[simp]
theorem parts_eq_zero_iff {n : ℕ} (p : n.Partition) : p.parts = 0 ↔ n = 0 :=
  ⟨fun h => by simpa [h] using p.parts_sum.symm, fun hn => by subst hn; simp⟩

/-- Every partition of a nonzero integer has at least one part. -/
theorem parts_ne_zero {n : ℕ} (p : n.Partition) (hn : n ≠ 0) : p.parts ≠ 0 :=
  mt p.parts_eq_zero_iff.mp hn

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

/-- For every positive exponent `k`, the sum of the `k`-th powers of the parts of a partition of
`n` is at least `n`. -/
theorem le_sum_pow_parts {n k : ℕ} (μ : n.Partition) (hk : k ≠ 0) :
    n ≤ (μ.parts.map (· ^ k)).sum :=
  μ.parts_sum.ge.trans <| Multiset.sum_le_sum_map _ fun x _ => Nat.le_self_pow hk x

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

end Nat.Partition
