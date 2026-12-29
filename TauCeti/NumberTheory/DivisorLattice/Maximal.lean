/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Antichain
public import TauCeti.NumberTheory.DivisorLattice.Rank

import TauCeti.Order.SymmetricChainDecomposition.Divisors

/-!
# Maximal divisors below a bound

For a natural number `n` and a real number `x`, a *maximal divisor* of `n` below `x` is a divisor
`d ≤ x` of `n` that divides no other divisor `e ≤ x` of `n`. Maximality refers to divisibility, not
to size: the maximal divisors of `12` below `6` are `4` and `6`.

Every divisor of `n` that is at most `x` divides a maximal one, so a property inherited by divisors
can be checked on the maximal divisors, whose number therefore enters union bounds over the elements
of small order in a cyclic group of order `n`. The maximal divisors form an antichain for
divisibility, which bounds their number by the middle rank number of the lattice of divisors. If the
ranks of the maximal divisors are known to avoid the middle, a smaller rank number is a bound.

## Main definitions

* `Nat.maximalDivisors n x`: the maximal divisors of `n` below `x`.

## Main results

* `Nat.exists_dvd_mem_maximalDivisors`: every divisor below `x` divides a maximal one.
* `Nat.isAntichain_maximalDivisors`: maximal divisors form an antichain.
* `Nat.card_maximalDivisors_le_divisorRank_of_mem_Icc`: if the numbers of prime factors of the
  maximal divisors lie in `[r, s]`, the most central rank number with index in `[r, s]` is a bound.
* `Nat.card_maximalDivisors_le_divisorRank_half`: there are at most as many maximal divisors as
  divisors with `Ω n / 2` prime factors.
* `Nat.card_maximalDivisors_mul_two_pow_le`: the resulting bound by the number of divisors of `n`
  times `(Ω n).choose (Ω n / 2) / 2 ^ Ω n`.

## References

* J. Eddy, E. Fuchs, M. Litman, D. Martin, N. Tripeny, *Connectivity of Markoff mod-p graphs and
  maximal divisors*, author revision of 29 July 2024, Definition 3.1 and Theorem 3.21.
-/

public section

open Finset
open scoped ArithmeticFunction.Omega

namespace Nat

open scoped Classical in
/-- The *maximal divisors* of `n` below the real number `x`: the divisors `d ≤ x` of `n` that divide
no other divisor of `n` that is at most `x`. -/
noncomputable def maximalDivisors (n : ℕ) (x : ℝ) : Finset ℕ :=
  {d ∈ n.divisors | (d : ℝ) ≤ x ∧ ∀ e ∈ n.divisors, d ∣ e → (e : ℝ) ≤ x → e = d}

open scoped Classical in
/-- The maximal divisors of `n` below `x` as a filter of the set of divisors of `n`. -/
theorem maximalDivisors_def (n : ℕ) (x : ℝ) :
    n.maximalDivisors x =
      ({d ∈ n.divisors | (d : ℝ) ≤ x ∧ ∀ e ∈ n.divisors, d ∣ e → (e : ℝ) ≤ x → e = d} : Finset ℕ) :=
  (rfl)

variable {n d e : ℕ} {x : ℝ}

/-- Membership in the set of maximal divisors. -/
@[simp, grind =]
theorem mem_maximalDivisors :
    d ∈ n.maximalDivisors x ↔
      d ∈ n.divisors ∧ (d : ℝ) ≤ x ∧ ∀ e ∈ n.divisors, d ∣ e → (e : ℝ) ≤ x → e = d := by
  rw [maximalDivisors_def, mem_filter]

/-- Maximal divisors are divisors. -/
theorem maximalDivisors_subset_divisors (n : ℕ) (x : ℝ) : n.maximalDivisors x ⊆ n.divisors :=
  fun _ hd ↦ (mem_maximalDivisors.1 hd).1

/-- Maximal divisors below `x` are at most `x`. -/
theorem le_of_mem_maximalDivisors (hd : d ∈ n.maximalDivisors x) : (d : ℝ) ≤ x :=
  (mem_maximalDivisors.1 hd).2.1

/-- Distinct maximal divisors do not divide each other. -/
theorem isAntichain_maximalDivisors (n : ℕ) (x : ℝ) :
    IsAntichain (· ∣ ·) (n.maximalDivisors x : Set ℕ) := by
  intro d hd e he hne hde
  rw [mem_coe, mem_maximalDivisors] at hd he
  exact hne (hd.2.2 e he.1 hde he.2.1).symm

/-- Every divisor of `n` that is at most `x` divides a maximal one. -/
theorem exists_dvd_mem_maximalDivisors (hd : d ∈ n.divisors) (hdx : (d : ℝ) ≤ x) :
    ∃ e ∈ n.maximalDivisors x, d ∣ e := by
  classical
  -- The numerically largest multiple of `d` among the divisors that are at most `x` is maximal.
  obtain ⟨e, he⟩ := exists_maximal (s := {e ∈ n.divisors | d ∣ e ∧ (e : ℝ) ≤ x})
    ⟨d, mem_filter.2 ⟨hd, dvd_rfl, hdx⟩⟩
  obtain ⟨hen, hde, hex⟩ := mem_filter.1 he.prop
  refine ⟨e, mem_maximalDivisors.2 ⟨hen, hex, fun f hf hef hfx ↦ ?_⟩, hde⟩
  exact (he.eq_of_le (mem_filter.2 ⟨hf, hde.trans hef, hfx⟩)
    (le_of_dvd (pos_of_mem_divisors hf) hef)).symm

/-- There are maximal divisors of `n ≠ 0` below `x` exactly when `1 ≤ x`. -/
@[simp]
theorem maximalDivisors_nonempty_iff :
    (n.maximalDivisors x).Nonempty ↔ n ≠ 0 ∧ 1 ≤ x := by
  constructor
  · rintro ⟨d, hd⟩
    have hdn := maximalDivisors_subset_divisors n x hd
    refine ⟨ne_zero_of_mem_divisors hdn, le_trans ?_ (le_of_mem_maximalDivisors hd)⟩
    exact_mod_cast pos_of_mem_divisors hdn
  · rintro ⟨hn, hx⟩
    obtain ⟨e, he, -⟩ := exists_dvd_mem_maximalDivisors (one_mem_divisors.2 hn) (by simpa using hx)
    exact ⟨e, he⟩

/-- There are no maximal divisors of `n` below `x` exactly when `n = 0` or `x < 1`. -/
@[simp]
theorem maximalDivisors_eq_empty_iff : n.maximalDivisors x = ∅ ↔ n = 0 ∨ x < 1 := by
  rw [← not_nonempty_iff_eq_empty, maximalDivisors_nonempty_iff, not_and_or, not_not, not_le]

@[simp]
theorem maximalDivisors_zero_left (x : ℝ) : maximalDivisors 0 x = ∅ :=
  maximalDivisors_eq_empty_iff.2 (.inl rfl)

/-- There are no maximal divisors below a number less than `1`. -/
theorem maximalDivisors_of_lt_one (n : ℕ) (hx : x < 1) : n.maximalDivisors x = ∅ :=
  maximalDivisors_eq_empty_iff.2 (.inr hx)

/-- If `n ≤ x`, then `n` is its only maximal divisor below `x`. -/
theorem maximalDivisors_of_le (hn : n ≠ 0) (hx : (n : ℝ) ≤ x) : n.maximalDivisors x = {n} := by
  have hmem : n ∈ n.maximalDivisors x := mem_maximalDivisors.2
    ⟨mem_divisors_self n hn, hx, fun _ he hne _ ↦ (dvd_of_mem_divisors he).antisymm hne⟩
  refine eq_singleton_iff_unique_mem.2 ⟨hmem, fun d hd ↦ ?_⟩
  obtain ⟨hdn, -, hmax⟩ := mem_maximalDivisors.1 hd
  exact (hmax n (mem_divisors_self n hn) (dvd_of_mem_divisors hdn) hx).symm

/-- **The interval-rank bound for maximal divisors.** Suppose that the number of prime factors of
every maximal divisor of `n` below `x` lies in `[r, s]`, and that `k` is at least as close to
`Ω n / 2` as every index in `[r, s]`, for instance the closest one in `[r, s]`. Then `n` has at most
`n.divisorRank k` maximal divisors below `x`. -/
theorem card_maximalDivisors_le_divisorRank_of_mem_Icc {r s k : ℕ}
    (hrs : ∀ d ∈ n.maximalDivisors x, Ω d ∈ Set.Icc r s)
    (hk : ∀ j ∈ Set.Icc r s, |(2 * k - Ω n : ℤ)| ≤ |(2 * j - Ω n : ℤ)|) :
    #(n.maximalDivisors x) ≤ n.divisorRank k := by
  rw [divisorRank_def]
  refine (isAntichain_maximalDivisors n x).card_le_of_forall_mem_uIcc_divisors
    (maximalDivisors_subset_divisors n x) fun d hd ↦ ?_
  have h := hk _ (hrs d hd)
  rw [mem_uIcc]
  rcases abs_cases (2 * k - Ω n : ℤ) with h₁ | h₁ <;>
    rcases abs_cases (2 * Ω d - Ω n : ℤ) with h₂ | h₂ <;> omega

/-- **The middle-rank bound for maximal divisors.** For every real `x`, the number `n` has at most
as many maximal divisors below `x` as divisors with `Ω n / 2` prime factors. -/
theorem card_maximalDivisors_le_divisorRank_half (n : ℕ) (x : ℝ) :
    #(n.maximalDivisors x) ≤ n.divisorRank (Ω n / 2) := by
  rw [divisorRank_def]
  exact (isAntichain_maximalDivisors n x).sperner_divisors (maximalDivisors_subset_divisors n x)

/-- For every real `x`, the proportion of maximal divisors below `x` among all divisors of `n` is at
most `(Ω n).choose (Ω n / 2) / 2 ^ Ω n`; the statement is free of denominators. -/
theorem card_maximalDivisors_mul_two_pow_le (n : ℕ) (x : ℝ) :
    #(n.maximalDivisors x) * 2 ^ Ω n ≤ #n.divisors * (Ω n).choose (Ω n / 2) :=
  (Nat.mul_le_mul_right _ (card_maximalDivisors_le_divisorRank_half n x)).trans
    (divisorRank_half_mul_two_pow_le n)

end Nat
