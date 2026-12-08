/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.RogersRamanujan
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.RestrictedGenFun

/-!
# Partitions with gaps at least two

A partition has *gaps at least two* (`Nat.Partition.IsGapTwo`) if any two of its parts differ by
at least `2`; in particular its parts are distinct. These are the partitions on the sum side of the
Rogers–Ramanujan identities. Counted by the number `k` of parts, with all parts larger than `l`,
they have generating series

`∑ₙ #{gap-two partitions of n with k parts, all larger than l} Xⁿ = X ^ (k² + l k) / (X; X)_k`,

as an identity of formal power series over every commutative ring. Summing over `k` with `l = 0`
and `l = 1` shows that the coefficients of the two Rogers–Ramanujan series
`∑ₖ X ^ (k²) / (X; X)_k` and `∑ₖ X ^ (k² + k) / (X; X)_k` count the partitions with gaps at least
two, and those with gaps at least two and all parts at least `2`.

With the formal Rogers–Ramanujan identities, which invert the products of `1 - Xᵏ` over `k`
congruent to `±1` and to `±2` modulo `5`, this gives the counting form of both identities: for
every `n`, including `0`, the gap-two partitions of `n` are as many as the partitions of `n` into
parts congruent to `±1` modulo `5`, and the gap-two partitions of `n` with all parts at least `2`
are as many as the partitions of `n` into parts congruent to `±2` modulo `5`.

Removing the smallest part `l + 1`, or lowering every part by one, gives the two recursions
behind the closed form `X ^ (k² + l k) / (X; X)_k`, which follows by induction on the number of
parts.

## Main definitions

* `Nat.Partition.IsGapTwo`: the parts, in increasing order, pairwise differ by at least `2`.
* `Nat.Partition.IsPlusMinusOneMod5`: every part has remainder `1` or `4` modulo `5`.
* `Nat.Partition.gapTwoGenFun R k l`: the series counting gap-two partitions with `k` parts, all
  larger than `l`.

## Main results

* `Nat.Partition.isGapTwo_iff_isChain`: it suffices that successive parts differ by at least `2`.
* `Nat.Partition.IsGapTwo.nodup`: the parts of a gap-two partition are distinct.
* `Nat.Partition.gapTwoGenFun_mul_qPochhammer` and
  `Nat.Partition.gapTwoGenFun_eq_X_pow_mul_invOfUnit`: the closed form `X ^ (k² + l k) / (X; X)_k`.
* `TauCeti.coeff_rogersRamanujanSeries_eq_card_isGapTwo` and
  `TauCeti.coeff_rogersRamanujanSeriesTwo_eq_card_isGapTwo`: the coefficients of the two
  Rogers–Ramanujan series count partitions with gaps at least two.
* `Nat.Partition.isPlusMinusOneMod5_iff_mem_restricted`: agreement with Mathlib's
  `Nat.Partition.restricted` for the residues `1` and `4` modulo `5`.
* `Nat.Partition.card_isGapTwo_eq_card_isPlusMinusOneMod5` and
  `Nat.Partition.card_isGapTwo_and_two_le_eq_card_mod_five_eq_two_or_three`: the counting
  forms of the two Rogers–Ramanujan identities.

## References

* G. E. Andrews, *The Theory of Partitions*, Encyclopedia of Mathematics and its Applications 2,
  Addison–Wesley, 1976, Chapter 7.
* I. Pak, *Partition bijections, a survey*, Ramanujan J. 12 (2006), §7.1.
-/

public section

open Finset PowerSeries

namespace Nat.Partition

variable {n : ℕ}

/-- A partition has **gaps at least two** if any two of its parts, listed in increasing order,
differ by at least `2`. Equal parts are compared too, so a gap-two partition has distinct parts. -/
def IsGapTwo (p : n.Partition) : Prop :=
  (p.parts.sort (· ≤ ·)).Pairwise fun a b ↦ a + 2 ≤ b

instance : DecidablePred (IsGapTwo (n := n)) :=
  fun p ↦ inferInstanceAs (Decidable ((p.parts.sort (· ≤ ·)).Pairwise fun a b ↦ a + 2 ≤ b))

/-- Unfolds `Nat.Partition.IsGapTwo` to the increasing list of parts. -/
theorem isGapTwo_def (p : n.Partition) :
    p.IsGapTwo ↔ (p.parts.sort (· ≤ ·)).Pairwise fun a b ↦ a + 2 ≤ b :=
  Iff.rfl

/-- A partition has gaps at least two exactly when successive parts, in increasing order,
differ by at least `2`. -/
theorem isGapTwo_iff_isChain (p : n.Partition) :
    p.IsGapTwo ↔ (p.parts.sort (· ≤ ·)).IsChain fun a b ↦ a + 2 ≤ b := by
  have : Trans (fun a b : ℕ ↦ a + 2 ≤ b) (fun a b ↦ a + 2 ≤ b) (fun a b ↦ a + 2 ≤ b) :=
    ⟨fun h h' ↦ by omega⟩
  exact List.isChain_iff_pairwise.symm

/-- A partition has gaps at least two exactly when any two of its parts, taken with multiplicity,
differ by at least `2`; the order in which the parts are listed is irrelevant. -/
theorem isGapTwo_iff_pairwise (p : n.Partition) :
    p.IsGapTwo ↔ p.parts.Pairwise fun a b ↦ a + 2 ≤ b ∨ b + 2 ≤ a := by
  have : Std.Symm (fun a b : ℕ ↦ a + 2 ≤ b ∨ b + 2 ≤ a) := ⟨fun _ _ h ↦ h.symm⟩
  rw [← p.parts.sort_eq (· ≤ ·), Multiset.pairwise_coe_iff_pairwise, isGapTwo_def]
  refine ⟨fun h ↦ h.imp Or.inl, fun h ↦ ?_⟩
  exact (h.and (p.parts.pairwise_sort (· ≤ ·))).imp fun h ↦ by omega

/-- The parts of a partition with gaps at least two are distinct. -/
theorem IsGapTwo.nodup {p : n.Partition} (h : p.IsGapTwo) : p.parts.Nodup := by
  rw [← p.parts.sort_eq (· ≤ ·), Multiset.coe_nodup]
  exact h.imp fun h ↦ by omega

/-- A partition has **parts congruent to `±1` modulo five** if every part has remainder `1` or `4`
modulo `5`. These are the partitions on the product side of the first Rogers–Ramanujan identity. -/
def IsPlusMinusOneMod5 (p : n.Partition) : Prop :=
  ∀ i ∈ p.parts, i % 5 = 1 ∨ i % 5 = 4

instance : DecidablePred (IsPlusMinusOneMod5 (n := n)) :=
  fun p ↦ inferInstanceAs (Decidable (∀ i ∈ p.parts, i % 5 = 1 ∨ i % 5 = 4))

/-- Unfolds `Nat.Partition.IsPlusMinusOneMod5` to the remainders of the parts. -/
theorem isPlusMinusOneMod5_def (p : n.Partition) :
    p.IsPlusMinusOneMod5 ↔ ∀ i ∈ p.parts, i % 5 = 1 ∨ i % 5 = 4 :=
  Iff.rfl

/-- A partition has parts congruent to `±1` modulo five exactly when it lies in Mathlib's set of
partitions restricted to the parts with remainder `1` or `4` modulo `5`. -/
theorem isPlusMinusOneMod5_iff_mem_restricted (p : n.Partition) :
    p.IsPlusMinusOneMod5 ↔ p ∈ restricted n (fun i ↦ i % 5 = 1 ∨ i % 5 = 4) := by
  simp only [restricted, mem_filter, mem_univ, true_and, isPlusMinusOneMod5_def]

/-- Adding `c` to every part preserves gaps at least two, read off the increasing list. -/
private theorem pairwise_sort_map_add (s : Multiset ℕ) (c : ℕ) :
    ((s.map (· + c)).sort (· ≤ ·)).Pairwise (fun a b ↦ a + 2 ≤ b) ↔
      (s.sort (· ≤ ·)).Pairwise (fun a b ↦ a + 2 ≤ b) := by
  rw [← Multiset.map_sort (· + c) s (· ≤ ·) (· ≤ ·) (fun _ _ _ _ ↦ by omega), List.pairwise_map]
  exact ⟨fun h ↦ h.imp fun h ↦ by omega, fun h ↦ h.imp fun h ↦ by omega⟩

section GenFun

variable (R : Type*) [Semiring R]

/-- The series whose coefficient of `Xⁿ` is the number of partitions of `n` with gaps at least
two, exactly `k` parts, and all parts larger than `l`. -/
noncomputable def gapTwoGenFun (k l : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (#{p : n.Partition | p.IsGapTwo ∧ Multiset.card p.parts = k ∧ ∀ i ∈ p.parts, l < i} : R)

variable {R}

/-- The coefficient of `Xⁿ` in `gapTwoGenFun R k l` counts the partitions of `n` with gaps at
least two, `k` parts, and all parts larger than `l`. -/
@[simp]
theorem coeff_gapTwoGenFun (k l n : ℕ) :
    coeff n (gapTwoGenFun R k l) =
      #{p : n.Partition | p.IsGapTwo ∧ Multiset.card p.parts = k ∧ ∀ i ∈ p.parts, l < i} :=
  coeff_mk _ _

/-- The finite set counted by `gapTwoGenFun`. -/
private abbrev gapTwoSet (k l n : ℕ) : Finset n.Partition :=
  {p | p.IsGapTwo ∧ Multiset.card p.parts = k ∧ ∀ i ∈ p.parts, l < i}

/-- Lowering every part by `c` identifies gap-two partitions of `n + c k` with `k` parts larger
than `l + c` and gap-two partitions of `n` with `k` parts larger than `l`. -/
private theorem card_gapTwoSet_add (k l c n : ℕ) :
    #(gapTwoSet k (l + c) (n + c * k)) = #(gapTwoSet k l n) := by
  have sum_map_add (s : Multiset ℕ) : (s.map (· + c)).sum = s.sum + c * Multiset.card s := by
    rw [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
      smul_eq_mul, Nat.mul_comm]
  -- On `gapTwoSet k (l + c) _` every part is at least `c`, so lowering by `c` is invertible.
  have map_add_map_sub {p : (n + c * k).Partition} (hp : p ∈ gapTwoSet k (l + c) (n + c * k)) :
      (p.parts.map (· - c)).map (· + c) = p.parts := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun j hj ↦ ?_).trans (Multiset.map_id' _)
    have := (mem_filter.mp hp).2.2.2 j hj
    simp only [Function.comp_apply]
    omega
  refine card_bij'
    (fun p hp ↦ ⟨p.parts.map (· - c), fun hi ↦ ?pos, ?sum⟩)
    (fun q hq ↦ ⟨q.parts.map (· + c), fun hi ↦ ?pos', ?sum'⟩) ?mem ?mem' ?inv ?inv'
  case pos =>
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
    have := (mem_filter.mp hp).2.2.2 j hj; omega
  case pos' =>
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
    have := q.parts_pos hj; omega
  case sum' => rw [sum_map_add, q.parts_sum, (mem_filter.mp hq).2.2.1]
  case sum =>
    have h := congrArg Multiset.sum (map_add_map_sub hp)
    rw [sum_map_add, Multiset.card_map, (mem_filter.mp hp).2.2.1, p.parts_sum] at h
    omega
  case mem =>
    intro p hp
    obtain ⟨-, hgap, hk, hl⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_univ _, ?_, by simp [hk], fun i hi ↦ ?_⟩
    · rwa [isGapTwo_def, ← map_add_map_sub hp, pairwise_sort_map_add] at hgap
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
      have := hl j hj; omega
  case mem' =>
    intro q hq
    obtain ⟨-, hgap, hk, hl⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨mem_univ _, (pairwise_sort_map_add q.parts c).mpr hgap, by simp [hk],
      fun i hi ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
    have := hl j hj; omega
  case inv => exact fun p hp ↦ Nat.Partition.ext (map_add_map_sub hp)
  case inv' =>
    intro q _
    ext1
    simp [Multiset.map_map]

/-- Lowering every part by `c`: the series with parts larger than `l + c` is `X ^ (c k)` times
the series with parts larger than `l`. -/
private theorem gapTwoGenFun_add (k l c : ℕ) :
    gapTwoGenFun R k (l + c) = X ^ (c * k) * gapTwoGenFun R k l := by
  ext n
  rw [coeff_X_pow_mul', coeff_gapTwoGenFun, coeff_gapTwoGenFun]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Nat.add_sub_cancel, ← card_gapTwoSet_add k l c m]
  · rw [Finset.card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_), Nat.cast_zero]
    rintro p - ⟨-, hk, hl⟩
    have := Multiset.card_nsmul_le_sum (s := p.parts) (a := c) fun i hi ↦ by
      have := hl i hi; omega
    rw [hk, p.parts_sum, smul_eq_mul] at this
    exact h (by rw [Nat.mul_comm]; exact this)

/-- Removing the smallest part `l + 1` identifies gap-two partitions of `n + (l + 1)` with
`k + 1` parts larger than `l`, one of them equal to `l + 1`, with gap-two partitions of `n` with
`k` parts larger than `l + 2`. -/
private theorem card_filter_mem_gapTwoSet (k l n : ℕ) :
    #{p ∈ gapTwoSet (k + 1) l (n + (l + 1)) | l + 1 ∈ p.parts} = #(gapTwoSet k (l + 2) n) := by
  refine card_bij'
    (fun p hp ↦ ⟨p.parts.erase (l + 1), fun hi ↦ p.parts_pos (Multiset.mem_of_mem_erase hi), ?sum⟩)
    (fun q hq ↦ ⟨(l + 1) ::ₘ q.parts, fun hi ↦ ?pos', ?sum'⟩) ?mem ?mem' ?inv ?inv'
  case sum =>
    have h := congrArg Multiset.sum (Multiset.cons_erase (mem_filter.mp hp).2)
    rw [Multiset.sum_cons, p.parts_sum] at h
    omega
  case pos' =>
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · omega
    · exact q.parts_pos hi
  case sum' => rw [Multiset.sum_cons, q.parts_sum, Nat.add_comm]
  case mem =>
    intro p hp
    obtain ⟨hp, hmem⟩ := mem_filter.mp hp
    obtain ⟨-, hgap, hk, hl⟩ := mem_filter.mp hp
    have hsort : p.parts.sort (· ≤ ·) = (l + 1) :: (p.parts.erase (l + 1)).sort (· ≤ ·) := by
      conv_lhs => rw [← Multiset.cons_erase hmem]
      exact Multiset.sort_cons _ _ _ fun b hb ↦ hl b (Multiset.mem_of_mem_erase hb)
    rw [isGapTwo_def, hsort, List.pairwise_cons] at hgap
    refine mem_filter.mpr ⟨mem_univ _, hgap.2, ?_, fun i hi ↦ ?_⟩
    · simp [Multiset.card_erase_of_mem hmem, hk]
    · have := hgap.1 i ((Multiset.mem_sort _).mpr hi); omega
  case mem' =>
    intro q hq
    obtain ⟨-, hgap, hk, hl⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, by simp [hk], fun i hi ↦ ?_⟩,
      Multiset.mem_cons_self _ _⟩
    · rw [isGapTwo_def, Multiset.sort_cons _ _ _ fun b hb ↦ by have := hl b hb; omega,
        List.pairwise_cons]
      exact ⟨fun b hb ↦ by have := hl b ((Multiset.mem_sort _).mp hb); omega, hgap⟩
    · rcases Multiset.mem_cons.mp hi with rfl | hi
      · omega
      · have := hl i hi; omega
  case inv =>
    intro p hp
    ext1
    exact Multiset.cons_erase (mem_filter.mp hp).2
  case inv' =>
    intro q _
    ext1
    exact Multiset.erase_cons_head _ _

/-- Splitting off the partitions whose smallest part is `l + 1`. -/
private theorem gapTwoGenFun_succ (k l : ℕ) :
    gapTwoGenFun R (k + 1) l =
      gapTwoGenFun R (k + 1) (l + 1) + X ^ (l + 1) * gapTwoGenFun R k (l + 2) := by
  ext n
  have hnot : {p ∈ gapTwoSet (k + 1) l n | l + 1 ∉ p.parts} = gapTwoSet (k + 1) (l + 1) n := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨⟨hg, hk, hl⟩, hm⟩ ↦ ⟨hg, hk, fun i hi ↦ ?_⟩,
      fun ⟨hg, hk, hl⟩ ↦ ⟨⟨hg, hk, fun i hi ↦ by have := hl i hi; omega⟩, fun hm ↦ ?_⟩⟩
    · have := hl i hi
      refine lt_of_le_of_ne this fun h ↦ hm ?_
      rwa [h]
    · exact lt_irrefl _ (hl _ hm)
  have hmem : (#{p ∈ gapTwoSet (k + 1) l n | l + 1 ∈ p.parts} : R) =
      if l + 1 ≤ n then (#(gapTwoSet k (l + 2) (n - (l + 1))) : R) else 0 := by
    split_ifs with h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [Nat.add_sub_cancel, card_filter_mem_gapTwoSet]
    · rw [Finset.card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_), Nat.cast_zero]
      rintro p - hm
      exact h (p.parts_sum ▸ Multiset.le_sum_of_mem hm)
  have hsplit := card_filter_add_card_filter_not (s := gapTwoSet (k + 1) l n)
    (fun p ↦ l + 1 ∈ p.parts)
  simp only [hnot] at hsplit
  rw [map_add, coeff_X_pow_mul', coeff_gapTwoGenFun, coeff_gapTwoGenFun, coeff_gapTwoGenFun,
    ← hsplit, Nat.cast_add, hmem, add_comm]

/-- With no parts, only the empty partition of `0` is counted. -/
private theorem gapTwoGenFun_zero (l : ℕ) : gapTwoGenFun R 0 l = 1 := by
  ext n
  rw [coeff_gapTwoGenFun, coeff_one]
  have hfilter : ({p : n.Partition | p.IsGapTwo ∧ Multiset.card p.parts = 0 ∧
      ∀ i ∈ p.parts, l < i} : Finset n.Partition) = univ.filter fun p ↦ p.parts = 0 := by
    ext p
    simp only [mem_filter, mem_univ, true_and, Multiset.card_eq_zero]
    refine ⟨fun h ↦ h.2.1, fun h ↦ ⟨?_, h, by simp [h]⟩⟩
    rw [isGapTwo_def, h, Multiset.sort_zero]
    exact List.Pairwise.nil
  rw [hfilter]
  split_ifs with hn
  · subst hn
    rw [filter_true_of_mem fun p _ ↦ (Nat.Partition.parts_eq_zero_iff p).mpr rfl,
      Finset.card_univ, Fintype.card_unique, Nat.cast_one]
  · rw [Finset.card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_), Nat.cast_zero]
    exact fun p _ hp ↦ hn ((Nat.Partition.parts_eq_zero_iff p).mp hp)

end GenFun

section Ring

variable {R : Type*} [CommRing R]

/-- **The gap-two generating series by number of parts**, in division-free form:
`gapTwoGenFun R k l * (X; X)_k = X ^ (k² + l k)`. -/
theorem gapTwoGenFun_mul_qPochhammer (k l : ℕ) :
    gapTwoGenFun R k l * TauCeti.qPochhammer X X k = X ^ (k ^ 2 + l * k) := by
  induction k generalizing l with
  | zero => simp [gapTwoGenFun_zero]
  | succ k ih =>
    -- Both recursions give `(1 - X ^ (k + 1)) G_{k+1,l} = X ^ (l + 1 + 2 k) G_{k,l}`.
    have hrec := gapTwoGenFun_succ (R := R) k l
    rw [gapTwoGenFun_add (R := R) (k + 1) l 1, gapTwoGenFun_add (R := R) k l 2] at hrec
    have hexp : (k + 1) ^ 2 + l * (k + 1) = (l + 1 + 2 * k) + (k ^ 2 + l * k) := by ring
    rw [TauCeti.qPochhammer_succ, hexp, pow_add, ← ih l]
    linear_combination TauCeti.qPochhammer X X k * hrec

/-- **The gap-two generating series by number of parts**: the partitions with gaps at least two,
`k` parts, and all parts larger than `l` have generating series `X ^ (k² + l k) / (X; X)_k`. -/
theorem gapTwoGenFun_eq_X_pow_mul_invOfUnit (k l : ℕ) :
    gapTwoGenFun R k l = X ^ (k ^ 2 + l * k) * (TauCeti.qPochhammer X X k).invOfUnit 1 := by
  have hunit : TauCeti.qPochhammer (X : R⟦X⟧) X k * (TauCeti.qPochhammer X X k).invOfUnit 1 = 1 :=
    mul_invOfUnit _ _ (by simp [TauCeti.qPochhammer_def])
  rw [← gapTwoGenFun_mul_qPochhammer, mul_assoc, hunit, mul_one]

end Ring

end Nat.Partition

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- Summing the gap-two counts over the possible numbers `k ≤ n` of parts. -/
private theorem card_eq_sum_card_gapTwoSet {n : ℕ} (l : ℕ) :
    #{p : n.Partition | p.IsGapTwo ∧ ∀ i ∈ p.parts, l < i} =
      ∑ k ∈ range (n + 1),
        #{p : n.Partition | p.IsGapTwo ∧ Multiset.card p.parts = k ∧ ∀ i ∈ p.parts, l < i} := by
  rw [card_eq_sum_card_fiberwise (f := fun p : n.Partition ↦ Multiset.card p.parts)
    (t := range (n + 1)) fun p _ ↦ mem_range.mpr (Nat.lt_succ_of_le p.card_parts_le)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [filter_filter]
  congr 1
  exact filter_congr fun p _ ↦ by tauto

/-- **The coefficients of the first Rogers–Ramanujan series count partitions with gaps at least
two**: the coefficient of `Xⁿ` in `∑ₖ X ^ (k²) / (X; X)_k` is the number of partitions of `n` whose
parts pairwise differ by at least `2`. -/
theorem coeff_rogersRamanujanSeries_eq_card_isGapTwo (n : ℕ) :
    coeff n (rogersRamanujanSeries R) = #{p : n.Partition | p.IsGapTwo} := by
  have hset : ({p : n.Partition | p.IsGapTwo} : Finset n.Partition) =
      ({p : n.Partition | p.IsGapTwo ∧ ∀ i ∈ p.parts, 0 < i} : Finset n.Partition) :=
    filter_congr fun p _ ↦ (and_iff_left fun _ hi ↦ p.parts_pos hi).symm
  rw [coeff_rogersRamanujanSeries, hset, card_eq_sum_card_gapTwoSet, Nat.cast_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← Nat.Partition.coeff_gapTwoGenFun, Nat.Partition.gapTwoGenFun_eq_X_pow_mul_invOfUnit,
    zero_mul, add_zero]

/-- **The coefficients of the second Rogers–Ramanujan series count partitions with gaps at least
two and parts at least two**: the coefficient of `Xⁿ` in `∑ₖ X ^ (k² + k) / (X; X)_k` is the number
of partitions of `n` whose parts are at least `2` and pairwise differ by at least `2`. -/
theorem coeff_rogersRamanujanSeriesTwo_eq_card_isGapTwo (n : ℕ) :
    coeff n (rogersRamanujanSeriesTwo R) =
      #{p : n.Partition | p.IsGapTwo ∧ ∀ i ∈ p.parts, 2 ≤ i} := by
  have hset : ({p : n.Partition | p.IsGapTwo ∧ ∀ i ∈ p.parts, 2 ≤ i} : Finset n.Partition) =
      ({p : n.Partition | p.IsGapTwo ∧ ∀ i ∈ p.parts, 1 < i} : Finset n.Partition) :=
    filter_congr fun _ _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by omega
  rw [coeff_rogersRamanujanSeriesTwo, hset, card_eq_sum_card_gapTwoSet, Nat.cast_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← Nat.Partition.coeff_gapTwoGenFun, Nat.Partition.gapTwoGenFun_eq_X_pow_mul_invOfUnit,
    one_mul]

end TauCeti

namespace Nat.Partition

/-- If the coefficient of `Xⁿ` in the inverse of the residue product of the starts
`s ⊆ (0, 5)` with stride `5` is the natural number `c`, then `c` counts the partitions of `n`
into parts with remainder in `s` modulo `5`. -/
private theorem eq_card_mod_five_mem {n c : ℕ} {s : Finset ℕ} (hs : s ⊆ Ioo 0 5) {F : ℤ⟦X⟧}
    (hF : F = (TauCeti.formalQPochhammerResidueProduct ℤ s 5).invOfUnit 1) (hc : coeff n F = c) :
    c = #{p : n.Partition | ∀ i ∈ p.parts, i % 5 ∈ s} := by
  rw [hF, TauCeti.coeff_invOfUnit_formalQPochhammerResidueProduct hs, restricted] at hc
  exact_mod_cast hc.symm

/-- **The first Rogers–Ramanujan identity, counting form**: for every `n`, including `0`, the
partitions of `n` with gaps at least two are as many as the partitions of `n` into parts
congruent to `±1` modulo `5`. -/
theorem card_isGapTwo_eq_card_isPlusMinusOneMod5 (n : ℕ) :
    #{p : n.Partition | p.IsGapTwo} = #{p : n.Partition | p.IsPlusMinusOneMod5} := by
  rw [eq_card_mod_five_mem (s := {1, 4}) (by decide)
    (TauCeti.rogersRamanujanSeries_eq_invOfUnit_formalQPochhammerResidueProduct ℤ)
    (TauCeti.coeff_rogersRamanujanSeries_eq_card_isGapTwo ℤ n)]
  simp only [isPlusMinusOneMod5_def, mem_insert, mem_singleton]

/-- **The second Rogers–Ramanujan identity, counting form**: for every `n`, including `0`, the
partitions of `n` with gaps at least two and all parts at least `2` are as many as the
partitions of `n` into parts congruent to `±2` modulo `5`. -/
theorem card_isGapTwo_and_two_le_eq_card_mod_five_eq_two_or_three (n : ℕ) :
    #{p : n.Partition | p.IsGapTwo ∧ ∀ i ∈ p.parts, 2 ≤ i} =
      #{p : n.Partition | ∀ i ∈ p.parts, i % 5 = 2 ∨ i % 5 = 3} := by
  rw [eq_card_mod_five_mem (s := {2, 3}) (by decide)
    (TauCeti.rogersRamanujanSeriesTwo_eq_invOfUnit_formalQPochhammerResidueProduct ℤ)
    (TauCeti.coeff_rogersRamanujanSeriesTwo_eq_card_isGapTwo ℤ n)]
  simp only [mem_insert, mem_singleton]

end Nat.Partition
