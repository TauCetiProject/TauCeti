/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.NatSub
import TauCeti.Data.Multiset.Count.Factorial

/-!
# Waring coefficients of partitions

For a partition `μ` of `k` with `ℓ` parts, `mᵢ` of them equal to `i`, the **Waring coefficient** is
the natural number `k (ℓ - 1)! / ∏ᵢ mᵢ!`, the product over the distinct parts of `μ`. The division
is exact. These are the coefficients of Waring's formula, which expresses the power sums through
the elementary or the complete homogeneous symmetric polynomials.

The formula is a statement about sequences: if `Q₁, Q₂, …` satisfy the recursion
`Qₙ = n aₙ + ∑_{1 ≤ i < n} aᵢ Q_{n - i}`, then `Qₖ = ∑_μ waringCoeff μ · a_μ`, the sum over the
partitions `μ` of `k`, with `a_μ` the product of the `aᵢ` over the parts of `μ`. Equivalently, if
`n bₙ = ∑_{0 ≤ i < n} bᵢ P_{n - i}` with `b₀ = 1`, which says that `P(t) = ∑_{n ≥ 1} Pₙ tⁿ` is
`t B′(t)/B(t)` for `B(t) = ∑ₙ bₙ tⁿ`, then `Pₖ = ∑_μ (-1)^(ℓ(μ) + 1) waringCoeff μ · b_μ`.
Macdonald's generating series of the power sums is `P_M(t) = ∑_{n ≥ 1} pₙ tⁿ⁻¹`, so that the
series `P(t)` here is `t P_M(t)` and its equation reads `P_M(t) = B′(t)/B(t)`.

## Main definitions

* `Nat.Partition.waringCoeff`: the Waring coefficient `k (ℓ - 1)! / ∏ᵢ mᵢ!` of a partition of `k`.

## Main results

* `Nat.Partition.prod_factorial_count_dvd`: `∏ᵢ mᵢ!` divides `k (ℓ - 1)!`.
* `Nat.Partition.waringCoeff_mul_prod_factorial_count`: `waringCoeff μ * ∏ᵢ mᵢ! = k (ℓ - 1)!`.
* `Nat.Partition.waringCoeff_zero`, `Nat.Partition.waringCoeff_one`: every partition of `0` has
  coefficient `0`, and every partition of `1` has coefficient `1`.
* `TauCeti.Nat.Partition.waringCoeff_indiscrete`: the partition with one part `k` has
  coefficient `k`.
* `TauCeti.eq_sum_waringCoeff_smul_prod_map`: the solution of the recursion
  `Qₙ = n aₙ + ∑_{1 ≤ i < n} aᵢ Q_{n - i}` in a commutative semiring.
* `TauCeti.eq_sum_neg_one_pow_mul_waringCoeff_smul_prod_map`: the solution of
  `n bₙ = ∑_{0 ≤ i < n} bᵢ P_{n - i}` with `b₀ = 1` in a commutative ring.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, (2.10) and (2.10′), p. 23: `P_M(t) = H′(t)/H(t)` and `P_M(-t) = E′(t)/E(t)` for
  Macdonald's `P_M(t) = ∑_{n ≥ 1} pₙ tⁿ⁻¹`, from which Waring's formula follows by expanding the
  logarithms.
* B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
  `POLY/Symmetric/PowerSum.lean`: the integrality and the recursion of the Waring coefficients,
  stated there for exponent vectors.
-/

public section

open Finset

namespace Nat.Partition

variable {k : ℕ}

/-- The **Waring coefficient** `k (ℓ - 1)! / ∏ᵢ mᵢ!` of a partition `μ` of `k` with `ℓ` parts, `mᵢ`
of them equal to `i`, the product over the distinct parts. It is a natural-number quotient, exact
by `Nat.Partition.prod_factorial_count_dvd`; the partition of `0` has coefficient `0`. -/
def waringCoeff (μ : k.Partition) : ℕ :=
  k * (μ.parts.card - 1)! / ∏ i ∈ μ.parts.toFinset, (μ.parts.count i)!

/-- The defining formula of `Nat.Partition.waringCoeff`. -/
theorem waringCoeff_def (μ : k.Partition) :
    waringCoeff μ = k * (μ.parts.card - 1)! / ∏ i ∈ μ.parts.toFinset, (μ.parts.count i)! :=
  (rfl)

/-- **Integrality of the Waring coefficients**: for a partition of `k` with `ℓ` parts, `mᵢ` of them
equal to `i`, the product `∏ᵢ mᵢ!` over the distinct parts divides `k (ℓ - 1)!`. -/
theorem prod_factorial_count_dvd (μ : k.Partition) :
    ∏ i ∈ μ.parts.toFinset, (μ.parts.count i)! ∣ k * (μ.parts.card - 1)! := by
  simpa only [μ.parts_sum] using μ.parts.prod_factorial_count_dvd_sum_mul_factorial

/-- The Waring coefficient times `∏ᵢ mᵢ!` is `k (ℓ - 1)!`. -/
theorem waringCoeff_mul_prod_factorial_count (μ : k.Partition) :
    waringCoeff μ * ∏ i ∈ μ.parts.toFinset, (μ.parts.count i)! = k * (μ.parts.card - 1)! :=
  Nat.div_mul_cancel μ.prod_factorial_count_dvd

/-- Every partition of `0` has Waring coefficient `0`. -/
@[simp]
theorem waringCoeff_zero (μ : Nat.Partition 0) : μ.waringCoeff = 0 := by
  simp [waringCoeff_def]

/-- Every partition of `1` has Waring coefficient `1`. -/
@[simp]
theorem waringCoeff_one (μ : Nat.Partition 1) : μ.waringCoeff = 1 := by
  simp [waringCoeff_def]

/-- The recursion of the Waring coefficients: removing one part `i` from `μ`,
`waringCoeff μ = ∑ᵢ waringCoeff (μ - i)`, the sum over the distinct parts, except that the
partition with the single part `k` has coefficient `k`. -/
private theorem waringCoeff_eq_sum_erase (μ : k.Partition) :
    waringCoeff μ = ∑ i ∈ μ.parts.toFinset, if i = k then k else
      (k - i) * ((μ.parts.erase i).card - 1)! /
        ∏ j ∈ (μ.parts.erase i).toFinset, ((μ.parts.erase i).count j)! := by
  rcases le_or_gt μ.parts.card 1 with h1 | h1
  · -- At most one part: `μ` is the partition with the single part `k`.
    obtain rfl := (card_parts_le_one_iff μ).1 h1
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [waringCoeff_def, indiscrete_parts hk]
  -- At least two parts. Removing a part `i` gives the partition
  -- `partitionWithPartEquiv … ⟨μ, hi⟩` of `k - i` with parts `μ.parts.erase i`, `ℓ - 1` of them,
  -- so `i < k`.
  have hcard (i : ℕ) (hi : i ∈ μ.parts) : (μ.parts.erase i).card - 1 = μ.parts.card - 2 := by
    rw [Multiset.card_erase_of_mem hi, Nat.pred_eq_sub_one]
    omega
  have hne (i : ℕ) (hi : i ∈ μ.parts) : i ≠ k := by
    have h := (partitionWithPartEquiv (μ.parts_pos hi) (μ.le_of_mem_parts hi) ⟨μ, hi⟩).card_parts_le
    rw [partitionWithPartEquiv_apply_parts, Multiset.card_erase_of_mem hi,
      Nat.pred_eq_sub_one] at h
    omega
  have hterm (i : ℕ) (hi : i ∈ μ.parts) :
      ((k - i) * ((μ.parts.erase i).card - 1)! /
          ∏ j ∈ (μ.parts.erase i).toFinset, ((μ.parts.erase i).count j)!) *
        ∏ j ∈ μ.parts.toFinset, (μ.parts.count j)! =
          μ.parts.count i * ((k - i) * (μ.parts.card - 2)!) := by
    have h := (partitionWithPartEquiv (μ.parts_pos hi) (μ.le_of_mem_parts hi)
      ⟨μ, hi⟩).waringCoeff_mul_prod_factorial_count
    rw [waringCoeff_def, partitionWithPartEquiv_apply_parts] at h
    rw [μ.parts.prod_factorial_count_eq_count_mul_erase hi, mul_left_comm, h, hcard i hi]
  refine Nat.eq_of_mul_eq_mul_right (prod_factorial_pos μ.parts.toFinset μ.parts.count) ?_
  rw [waringCoeff_mul_prod_factorial_count, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i hi ↦ by
    rw [ite_eq_right (hne i (Multiset.mem_toFinset.1 hi)), hterm i (Multiset.mem_toFinset.1 hi)]]
  have hfac : (μ.parts.card - 1)! = (μ.parts.card - 1) * (μ.parts.card - 2)! := by
    rw [← Nat.mul_factorial_pred (by omega : μ.parts.card - 1 ≠ 0), Nat.sub_sub]
  symm
  calc ∑ i ∈ μ.parts.toFinset, μ.parts.count i * ((k - i) * (μ.parts.card - 2)!)
      = (μ.parts.map (μ.parts.sum - ·)).sum * (μ.parts.card - 2)! := by
        rw [Finset.sum_multiset_map_count, Finset.sum_mul, μ.parts_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_assoc]
    _ = k * (μ.parts.card - 1)! := by rw [Multiset.sum_map_sum_sub, μ.parts_sum, hfac]; ring

end Nat.Partition

namespace TauCeti

namespace Nat.Partition

/-- The partition of `k` with the single part `k` has Waring coefficient `k`; for `k = 0` it is the
empty partition, with coefficient `0`. -/
@[simp]
theorem waringCoeff_indiscrete (k : ℕ) : (_root_.Nat.Partition.indiscrete k).waringCoeff = k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [_root_.Nat.Partition.waringCoeff_def, _root_.Nat.Partition.indiscrete_parts hk]

end Nat.Partition

open _root_.Nat.Partition
open scoped _root_.Nat

variable {k : ℕ}

/-- **The solution of Waring's recursion**: in a commutative semiring, if
`Qₙ = n aₙ + ∑_{1 ≤ i < n} aᵢ Q_{n - i}` for every `n ≥ 1`, then for `k ≥ 1`,
`Qₖ = ∑_μ waringCoeff μ · a_μ`, the sum over the partitions `μ` of `k`, with `a_μ` the product of
the `aᵢ` over the parts of `μ`, with multiplicity. The value `Q₀` does not enter. -/
theorem eq_sum_waringCoeff_smul_prod_map {A : Type*} [CommSemiring A] (a Q : ℕ → A)
    (hQ : ∀ n, 0 < n → Q n = n • a n + ∑ i ∈ Ico 1 n, a i * Q (n - i)) (hk : 0 < k) :
    Q k = ∑ μ : k.Partition, waringCoeff μ • (μ.parts.map a).prod := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  -- The coefficient that a first part `i` and the multiset `s` of the other parts contribute.
  let T (i : ℕ) (s : Multiset ℕ) : ℕ :=
    if i = k then k else (k - i) * (s.card - 1)! / ∏ j ∈ s.toFinset, (s.count j)!
  -- Expand `Q k` as a sum over a part `i` and a partition `ν` of `k - i`.
  have h1 : Q k = ∑ i ∈ Icc 1 k, ∑ ν : (k - i).Partition,
      T i ν.parts • (a i * (ν.parts.map a).prod) := by
    have hkk (m : ℕ) (hm : m = 0) :
        ∑ ν : m.Partition, T k ν.parts • (a k * (ν.parts.map a).prod) = k • a k := by
      subst hm
      simp [T]
    rw [hQ k hk, ← insert_right_Ico hk, sum_insert right_notMem_Ico, hkk _ (Nat.sub_self k)]
    refine congrArg _ (sum_congr rfl fun i hi ↦ ?_)
    have hi' := mem_Ico.1 hi
    rw [ih (k - i) (by omega) (by omega), mul_sum]
    refine sum_congr rfl fun ν _ ↦ ?_
    have hik : i ≠ k := by omega
    rw [nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]
    simp only [T, hik, ↓reduceIte, waringCoeff_def]
  -- Reindex by `μ = ν + {i}`, a partition of `k` with a part `i`.
  have h2 (i : ℕ) (hi : i ∈ Icc 1 k) :
      ∑ ν : (k - i).Partition, T i ν.parts • (a i * (ν.parts.map a).prod) =
        ∑ μ ∈ univ.filter (fun μ : k.Partition ↦ i ∈ μ.parts),
          T i (μ.parts.erase i) • (μ.parts.map a).prod := by
    have hi' := mem_Icc.1 hi
    rw [sum_subtype (univ.filter fun μ : k.Partition ↦ i ∈ μ.parts) (p := fun μ ↦ i ∈ μ.parts)
      fun μ ↦ by rw [mem_filter, and_iff_right (mem_univ μ)]]
    refine (Fintype.sum_equiv (partitionWithPartEquiv hi'.1 hi'.2)
      (fun μ ↦ T i (μ.val.parts.erase i) • (μ.val.parts.map a).prod)
      (fun ν ↦ T i ν.parts • (a i * (ν.parts.map a).prod)) fun μ ↦ ?_).symm
    rw [partitionWithPartEquiv_apply_parts, Multiset.prod_map_erase μ.property]
  rw [h1, sum_congr rfl h2, sum_comm' (t' := univ) (s' := fun μ ↦ μ.parts.toFinset) fun i μ ↦ ?_]
  · refine sum_congr rfl fun μ _ ↦ ?_
    rw [← sum_smul, waringCoeff_eq_sum_erase]
  · simp only [mem_Icc, mem_filter, mem_univ, true_and, and_true, Multiset.mem_toFinset]
    exact ⟨And.right, fun h ↦ ⟨⟨μ.parts_pos h, μ.le_of_mem_parts h⟩, h⟩⟩

/-- **Waring's formula for a logarithmic derivative**: in a commutative ring, if `b₀ = 1` and
`n bₙ = ∑_{0 ≤ i < n} bᵢ P_{n - i}` for every `n`, that is `t B′(t) = B(t) P(t)` for
`B(t) = ∑ₙ bₙ tⁿ` and `P(t) = ∑_{n ≥ 1} Pₙ tⁿ`, then for `k ≥ 1`,
`Pₖ = ∑_μ (-1)^(ℓ(μ) + 1) waringCoeff μ · b_μ`, the sum over the partitions `μ` of `k` with `ℓ(μ)`
parts, with `b_μ` the product of the `bᵢ` over the parts of `μ`. The value `P₀` does not enter. -/
theorem eq_sum_neg_one_pow_mul_waringCoeff_smul_prod_map {A : Type*} [CommRing A] (b P : ℕ → A)
    (hb : b 0 = 1) (hP : ∀ n, n • b n = ∑ x ∈ antidiagonal n with x.1 < n, b x.1 * P x.2)
    (hk : 0 < k) :
    P k = ∑ μ : k.Partition,
      ((-1) ^ (μ.parts.card + 1) * (waringCoeff μ : ℤ)) • (μ.parts.map b).prod := by
  -- `-P` solves Waring's recursion for `-b`.
  have h := eq_sum_waringCoeff_smul_prod_map (fun i ↦ -b i) (fun n ↦ -P n) (fun n hn ↦ ?_) hk
  · rw [← neg_neg (P k), h, ← sum_neg_distrib]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [← Function.comp_def Neg.neg b, ← Multiset.map_map, Multiset.prod_map_neg,
      Multiset.card_map]
    simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    ring
  -- The recursion for `b` and `P` as a sum over `range n`, with the constant term split off.
  have hPn : n • b n = ∑ i ∈ range n, b i * P (n - i) := by
    rw [hP n, sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ if i < n then b i * P j else 0), sum_range_succ, ite_eq_right (lt_irrefl n),
      add_zero]
    exact sum_congr rfl fun i hi ↦ ite_eq_left (mem_range.1 hi)
  rw [sum_range_eq_add_Ico _ hn] at hPn
  simp only [hb, one_mul, Nat.sub_zero] at hPn
  simp only [neg_mul_neg, smul_neg]
  linear_combination hPn

end TauCeti
