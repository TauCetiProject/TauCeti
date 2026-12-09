/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# The divisor-sum recurrence for partition numbers

Write `p_S(n)` for the number of partitions of `n` whose parts satisfy a predicate `S`, and
`σ_S(k)` for the sum of the divisors of `k` satisfying `S`. This file proves
`n p_S(n) = ∑_{k=1}^{n} σ_S(k) p_S(n - k)` (DLMF 26.10.11), together with its specializations to
all partitions, `n p(n) = ∑_{k=1}^{n} σ(k) p(n - k)` (DLMF 27.14.7), and to partitions into
distinct parts, where `σ_S` becomes the sum of the odd divisors (DLMF 26.10.6). Its coefficientwise
restatement is the formal identity `X Π_S' = Π_S · ∑ σ_S(k) Xᵏ` for `Π_S = ∑ p_S(n) Xⁿ`, which is
how the recurrence enters the logarithmic derivative of the Euler product `∏ (1 - Xᵏ)`.

The proof is the combinatorial one asked for in Aigner, *A Course in Enumeration*, Exercise
3.77, rather than the classical one through the logarithmic derivative of the product formula.
Removing `j` copies of a part `d` is a bijection from the partitions of `n` with at least `j`
parts equal to `d` onto the partitions of `n - j d`; summing over `j`, the total number of parts
equal to `d` over all partitions of `n` with parts in `S` is `∑_{1 ≤ j ≤ n / d} p_S(n - j d)`
when `S d`. Since `n` is the sum of the parts, `n p_S(n)` is `∑_{d ∈ S} d` times that total, and
collecting the terms with `j d = k` gives the recurrence.

## Main definitions

* `Nat.Partition.partitionWithReplicatePartEquiv`: for `0 < a` and `j a ≤ n`, the partitions of
  `n` with at least `j` parts equal to `a` are equivalent to the partitions of `n - j a`, by
  removing `j` copies of `a`. For `j = 1` this is Mathlib's `Nat.Partition.partitionWithPartEquiv`.

## Main results

* `Nat.Partition.card_restricted_le_count`: the partitions of `n` with parts in `S` and at least
  `j` parts equal to `d` are counted by `p_S(n - j d)` if `j d ≤ n`, and there are none otherwise.
* `Nat.Partition.sum_count_parts_restricted`: the number of parts equal to `d`, summed over the
  partitions of `n` with parts in `S`, is `∑_{1 ≤ j ≤ n / d} p_S(n - j d)`.
* `Nat.Partition.mul_card_restricted_eq_sum`: the divisor-sum recurrence for `p_S`.
* `Nat.Partition.mul_card_eq_sum_sigma`: the case of all partitions, with `σ = σ₁`.
* `Nat.Partition.mul_card_distincts_eq_sum`: the case of partitions into distinct parts.
* `Nat.Partition.X_mul_derivative_powerSeriesMk_card_restricted`: the formal form
  `X Π_S' = Π_S · ∑ σ_S(k) Xᵏ` over every commutative semiring.

## References

* F. W. J. Olver et al., *NIST Digital Library of Mathematical Functions* (DLMF), 26.10.6,
  26.10.11 and 27.14.7.
* M. Aigner, *A Course in Enumeration*, Springer GTM 238, 2007, Exercise 3.77, p. 134.
-/

public section

open Finset PowerSeries

namespace Nat.Partition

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
       parts_pos := fun hi => by
         rcases Multiset.mem_add.1 hi with hi | hi
         · rwa [Multiset.eq_of_mem_replicate hi]
         · exact ν.parts_pos hi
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
theorem card_restricted_le_count {n d : ℕ} (j : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hd : 0 < d) (hpd : p d) :
    #{μ ∈ restricted n p | j ≤ μ.parts.count d} =
      if j * d ≤ n then #(restricted (n - j * d) p) else 0 := by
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
      refine ⟨fun i hi => ?_, (e.symm ν).property⟩
      rw [partitionWithReplicatePartEquiv_symm_apply_parts] at hi
      rcases Multiset.mem_add.1 hi with hi | hi
      · rwa [Multiset.eq_of_mem_replicate hi]
      · exact hν i hi
    · intro μ hμ
      simp
    · intro ν hν
      simp
  · exact Finset.card_eq_zero.2 (filter_eq_empty_iff.2 fun μ _ hμ => h (mul_le_of_le_count hμ))

/-- **Total multiplicity of a permitted part.** For `d` with `S d`, the number of parts equal
to `d`, summed over the partitions of `n` with parts in `S`, is `∑_{1 ≤ j ≤ n / d} p_S(n - j d)`. -/
theorem sum_count_parts_restricted {n d : ℕ} (p : ℕ → Prop) [DecidablePred p] (hpd : p d) :
    ∑ μ ∈ restricted n p, μ.parts.count d =
      ∑ j ∈ Icc 1 (n / d), #(restricted (n - j * d) p) := by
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
  rw [← card_filter, card_restricted_le_count j p hd hpd,
    ite_eq_left ((Nat.le_div_iff_mul_le hd).1 (mem_Icc.1 hj).2)]

/-- The sum of the parts of a partition of `n` with parts in `S`, counted with multiplicity, as a
sum over the permitted values `d ∈ [1, n]`. -/
private theorem sum_mul_count_eq {n : ℕ} {p : ℕ → Prop} [DecidablePred p] {μ : n.Partition}
    (hμ : μ ∈ restricted n p) :
    ∑ d ∈ Icc 1 n with p d, d * μ.parts.count d = n := by
  conv_rhs => rw [← μ.parts_sum]
  rw [Finset.sum_multiset_count_of_subset μ.parts {d ∈ Icc 1 n | p d}]
  · simp only [smul_eq_mul, mul_comm]
  · intro i hi
    rw [Multiset.mem_toFinset] at hi
    simp only [restricted, mem_filter, mem_univ, true_and] at hμ
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨μ.parts_pos hi, μ.le_of_mem_parts hi⟩, hμ i hi⟩

/-- **The divisor-sum recurrence for restricted partitions** (DLMF 26.10.11). For every `n` and
every predicate `S`, `n p_S(n) = ∑_{k=1}^{n} σ_S(k) p_S(n - k)`, where `σ_S(k)` is the sum of the
divisors of `k` satisfying `S`. -/
theorem mul_card_restricted_eq_sum (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    n * #(restricted n p) =
      ∑ k ∈ Icc 1 n, (∑ d ∈ k.divisors with p d, d) * #(restricted (n - k) p) := by
  -- Exchange the sums over `k` and over its divisors `d`.
  have hswap : ∑ k ∈ Icc 1 n, (∑ d ∈ k.divisors with p d, d) * #(restricted (n - k) p) =
      ∑ d ∈ Icc 1 n with p d, ∑ k ∈ Icc 1 n with d ∣ k, d * #(restricted (n - k) p) := by
    simp_rw [sum_mul]
    refine sum_comm' fun k d => ?_
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨hdk, -⟩, hpd⟩
      exact ⟨⟨⟨h1, h2⟩, hdk⟩, ⟨Nat.pos_of_dvd_of_pos hdk h1, (Nat.le_of_dvd h1 hdk).trans h2⟩, hpd⟩
    · rintro ⟨⟨⟨h1, h2⟩, hdk⟩, -, hpd⟩
      exact ⟨⟨h1, h2⟩, ⟨hdk, by lia⟩, hpd⟩
  rw [hswap, card_eq_sum_ones, mul_sum, mul_one]
  -- Write `n` as the sum of the parts of each partition, then sum each part's multiplicity.
  rw [sum_congr rfl fun μ hμ => (sum_mul_count_eq hμ).symm, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.1 (mem_filter.1 hd).1).1
  rw [← mul_sum, sum_count_parts_restricted p (mem_filter.1 hd).2, mul_sum]
  -- The multiples `k` of `d` in `[1, n]` are the numbers `j d` with `j ∈ [1, n / d]`.
  symm
  refine sum_nbij' (· / d) (· * d) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left _ hd0]
    exact ⟨Nat.pos_of_mul_pos_left h1, (Nat.le_div_iff_mul_le hd0).2 (by lia)⟩
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj ⊢
    exact ⟨⟨Nat.mul_pos hj.1 hd0, (Nat.le_div_iff_mul_le hd0).1 hj.2⟩, dvd_mul_left _ _⟩
  · intro k hk
    exact Nat.div_mul_cancel (mem_filter.1 hk).2
  · intro j _
    exact Nat.mul_div_cancel _ hd0
  · intro k hk
    rw [Nat.div_mul_cancel (mem_filter.1 hk).2]

/-- **The divisor-sum recurrence for the partition numbers** (DLMF 27.14.7):
`n p(n) = ∑_{k=1}^{n} σ(k) p(n - k)`. -/
theorem mul_card_eq_sum_sigma (n : ℕ) :
    n * Fintype.card n.Partition =
      ∑ k ∈ Icc 1 n, ArithmeticFunction.sigma 1 k * Fintype.card (n - k).Partition := by
  have h (m : ℕ) : Fintype.card m.Partition = #(restricted m fun _ => True) := by
    simp [restricted]
  simp_rw [h, mul_card_restricted_eq_sum n (fun _ => True), filter_true,
    ArithmeticFunction.sigma_one_apply]

/-- **The divisor-sum recurrence for partitions into distinct parts** (DLMF 26.10.6):
`n Q(n) = ∑_{k=1}^{n} σ_odd(k) Q(n - k)`, where `σ_odd(k)` is the sum of the odd divisors of
`k`. -/
theorem mul_card_distincts_eq_sum (n : ℕ) :
    n * #(distincts n) =
      ∑ k ∈ Icc 1 n, (∑ d ∈ k.divisors with Odd d, d) * #(distincts (n - k)) := by
  simp_rw [← card_odds_eq_card_distincts, odds, Nat.not_even_iff_odd]
  exact mul_card_restricted_eq_sum n Odd

/-- **The formal divisor-sum recurrence.** Over every commutative semiring, the generating
function `Π_S = ∑ p_S(n) Xⁿ` of the partitions with parts in `S` satisfies
`X Π_S' = Π_S · ∑ σ_S(k) Xᵏ`, where `σ_S(k)` is the sum of the divisors of `k` satisfying `S`. -/
theorem X_mul_derivative_powerSeriesMk_card_restricted (R : Type*) [CommSemiring R]
    (p : ℕ → Prop) [DecidablePred p] :
    X * d⁄dX (PowerSeries.mk fun n => (#(restricted n p) : R)) =
      PowerSeries.mk (fun n => (#(restricted n p) : R)) *
        PowerSeries.mk fun k => ((∑ d ∈ k.divisors with p d, d : ℕ) : R) := by
  ext n
  rcases n with _ | n
  · simp [coeff_mul]
  rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, coeff_mul, ← Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, coeff_mk]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ fun k i =>
      (#(restricted i p) : R) * ((∑ d ∈ k.divisors with p d, d : ℕ) : R), sum_range_succ']
  have := congrArg (Nat.cast : ℕ → R) (mul_card_restricted_eq_sum (n + 1) p)
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range] at this
  push_cast at this
  simp only [Nat.divisors_zero, filter_empty, sum_empty, Nat.cast_zero, mul_zero, add_zero]
  rw [mul_comm, this]
  refine sum_congr (by simp) fun k _ => ?_
  push_cast
  rw [mul_comm, add_comm 1 k]

end Nat.Partition
