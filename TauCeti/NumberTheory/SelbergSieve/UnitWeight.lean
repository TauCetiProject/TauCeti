/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.SelbergSieve

/-!
# Unit-weight sieves with the reciprocal density

Many sieve problems count the members of a finite set `A` of natural numbers that are coprime to
a squarefree product `P` of primes, with every member of weight `1`, an approximate mass `X`, and
the local density `1 / d` at the index `d`: the model in which a proportion `1 / d` of `A` is
divisible by `d`. This file packages that data as a `BoundingSieve`, with its divisor sums,
remainders and sifted sum written as cardinalities, and proves the comparison of the number of
primes in `A` with the sifted sum that every application to counting primes uses.

## Main definitions

* `BoundingSieve.reciprocalNu`: the density `d ↦ 1 / d`, as an arithmetic function.
* `BoundingSieve.unitWeight A P hP X`: the sieve with support `A`, sieving product `P`, unit
  weights, mass `X` and density `reciprocalNu`.

## Main results

* `BoundingSieve.multSum_unitWeight`, `BoundingSieve.rem_unitWeight`: the divisor sum at `d` is
  the number of multiples of `d` in `A`, and the remainder is that number minus `X / d`.
* `BoundingSieve.siftedSum_unitWeight`: the sifted sum is the number of members of `A` coprime to
  `P`.
* `BoundingSieve.card_filter_prime_le_siftedSum_unitWeight_add`: if every prime factor of `P` is
  at most `N`, the number of primes in `A` is at most the sifted sum plus `π(N)`.
* `Finset.sum_filter_prime_le_sum_filter_coprime_add`: the same comparison for a weight
  `0 ≤ f ≤ M` on `A`, with `π(N)` replaced by `M π(N)`.

## References

* The construction (unit weights with the density `(ζ).pdiv .id`) and the comparison of primes
  with the sifted sum are adapted from
  [Arend Mellendijk, PNT+, BrunTitchmarsh.lean]
  (https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/7c7892801a0937aa6925e531a5e2c105bd20690b/PrimeNumberTheoremAnd/BrunTitchmarsh.lean),
  where they are stated for the sieve of an interval.
-/

public noncomputable section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace BoundingSieve

/-- The reciprocal density `d ↦ 1 / d`, with value `0` at `0`. -/
def reciprocalNu : ArithmeticFunction ℝ :=
  (ζ : ArithmeticFunction ℝ).pdiv .id

/-- The reciprocal density at `d` is `d⁻¹`, including at `d = 0`. -/
@[simp]
theorem reciprocalNu_apply (d : ℕ) : reciprocalNu d = (d : ℝ)⁻¹ := by
  by_cases hd : d = 0 <;> simp [reciprocalNu, hd]

/-- The reciprocal density is multiplicative. -/
theorem isMultiplicative_reciprocalNu : reciprocalNu.IsMultiplicative := by
  rw [reciprocalNu]
  arith_mult

/-- The reciprocal density is positive exactly at the nonzero arguments. -/
theorem reciprocalNu_pos_iff {d : ℕ} : 0 < reciprocalNu d ↔ d ≠ 0 := by
  rw [reciprocalNu_apply, inv_pos, Nat.cast_pos, Nat.pos_iff_ne_zero]

/-- The reciprocal density is less than `1` at every argument except `1`; at `0` its value is
`0`. -/
theorem reciprocalNu_lt_one_iff {d : ℕ} : reciprocalNu d < 1 ↔ d ≠ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [reciprocalNu_apply, inv_lt_one₀ (Nat.cast_pos.2 hd), Nat.one_lt_cast]
    omega

/-- The unit-weight sieve with support `A`, squarefree sieving product `P`, approximate mass `X`
and local density `1 / d` at the index `d`. -/
def unitWeight (A : Finset ℕ) (P : ℕ) (hP : Squarefree P) (X : ℝ) : BoundingSieve where
  support := A
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := X
  nu := reciprocalNu
  nu_mult := isMultiplicative_reciprocalNu
  nu_pos_of_prime := fun _ hp _ ↦ reciprocalNu_pos_iff.2 hp.ne_zero
  nu_lt_one_of_prime := fun _ hp _ ↦ reciprocalNu_lt_one_iff.2 hp.ne_one

variable (A : Finset ℕ) (P : ℕ) (hP : Squarefree P) (X : ℝ)

/-- The support of a unit-weight sieve. -/
@[simp]
theorem unitWeight_support : (unitWeight A P hP X).support = A :=
  (rfl)

/-- The sieving product of a unit-weight sieve. -/
@[simp]
theorem unitWeight_prodPrimes : (unitWeight A P hP X).prodPrimes = P :=
  (rfl)

/-- Every member of a unit-weight sieve has weight `1`. -/
@[simp]
theorem unitWeight_weights : (unitWeight A P hP X).weights = fun _ ↦ 1 :=
  (rfl)

/-- The mass of a unit-weight sieve. -/
@[simp]
theorem unitWeight_totalMass : (unitWeight A P hP X).totalMass = X :=
  (rfl)

/-- The density of a unit-weight sieve is the reciprocal density. -/
@[simp]
theorem unitWeight_nu : (unitWeight A P hP X).nu = reciprocalNu :=
  (rfl)

/-- The divisor sum of a unit-weight sieve at `d` is the number of multiples of `d` in its
support. -/
theorem multSum_unitWeight (d : ℕ) :
    (unitWeight A P hP X).multSum d = (#(A.filter (d ∣ ·)) : ℝ) := by
  simp only [multSum, unitWeight_support, unitWeight_weights, sum_boole]

/-- The remainder of a unit-weight sieve at `d` is the number of multiples of `d` in its support,
minus `X / d`. -/
theorem rem_unitWeight (d : ℕ) :
    (unitWeight A P hP X).rem d = (#(A.filter (d ∣ ·)) : ℝ) - X / d := by
  rw [rem, multSum_unitWeight, unitWeight_nu, reciprocalNu_apply, unitWeight_totalMass,
    inv_mul_eq_div]

/-- The sifted sum of a unit-weight sieve is the number of members of its support coprime to the
sieving product. -/
theorem siftedSum_unitWeight :
    (unitWeight A P hP X).siftedSum = (#(A.filter (Nat.Coprime P)) : ℝ) := by
  simp only [siftedSum, unitWeight_support, unitWeight_prodPrimes, unitWeight_weights]
  exact (natCast_card_filter _ _).symm

variable {P} in
/-- If every prime factor of `P` is at most `N`, a prime of `A` is coprime to `P` or at most
`N`. -/
theorem _root_.Finset.filter_prime_subset_filter_coprime_union {N : ℕ}
    (hN : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ N) :
    A.filter Nat.Prime ⊆ A.filter (Nat.Coprime P) ∪ Nat.primesLE N := by
  intro p hp
  obtain ⟨hpA, hp⟩ := mem_filter.1 hp
  by_cases hpP : p ∣ P
  · exact mem_union_right _ (Nat.mem_primesLE.2 ⟨hN p hp hpP, hp⟩)
  · exact mem_union_left _ (mem_filter.2 ⟨hpA, (hp.coprime_iff_not_dvd.2 hpP).symm⟩)

variable {P} in
/-- **The weighted comparison of primes with survivors.** If every prime factor of `P` is at
most `N` and `0 ≤ f ≤ M` on `A`, the sum of `f` over the primes of `A` is at most its sum over
the members of `A` coprime to `P` plus `M π(N)`. -/
theorem _root_.Finset.sum_filter_prime_le_sum_filter_coprime_add {N : ℕ} {f : ℕ → ℝ} {M : ℝ}
    (hN : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ N) (hf0 : ∀ n ∈ A, 0 ≤ f n) (hfM : ∀ n ∈ A, f n ≤ M)
    (hM : 0 ≤ M) :
    ∑ p ∈ A with p.Prime, f p ≤ ∑ n ∈ A with P.Coprime n, f n + M * Nat.primeCounting N := by
  have hsub : A.filter Nat.Prime \ A.filter P.Coprime ⊆ Nat.primesLE N :=
    sdiff_le_iff.2 (filter_prime_subset_filter_coprime_union A hN)
  rw [← sum_inter_add_sum_sdiff (A.filter Nat.Prime) (A.filter P.Coprime)]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right fun n hn _ ↦
    hf0 n (mem_filter.1 hn).1) ?_
  calc ∑ p ∈ A.filter Nat.Prime \ A.filter P.Coprime, f p
      ≤ #(A.filter Nat.Prime \ A.filter P.Coprime) • M :=
        sum_le_card_nsmul _ _ _ fun p hp ↦ hfM p (mem_filter.1 (mem_sdiff.1 hp).1).1
    _ ≤ M * Nat.primeCounting N := by
      rw [nsmul_eq_mul, mul_comm, ← Nat.primesLE_card_eq_primeCounting]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) hM

variable {P} in
/-- **Primes survive a unit-weight sieve, except for the small ones.** If every prime factor of
the sieving product `P` is at most `N`, the number of primes in the support is at most the sifted
sum plus `π(N)`. -/
theorem card_filter_prime_le_siftedSum_unitWeight_add {N : ℕ}
    (hN : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ N) :
    (#(A.filter Nat.Prime) : ℝ) ≤ (unitWeight A P hP X).siftedSum + Nat.primeCounting N := by
  rw [siftedSum_unitWeight, ← Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast (card_le_card (filter_prime_subset_filter_coprime_union A hN)).trans
    (card_union_le _ _)

/-- A unit-weight sieve of the numbers `1, …, 10` by the primes `2` and `3`: the survivors are
`1, 5, 7`, and the numbers `1, …, 10` contain `4` primes, at most `3 + π(3)`. -/
example (h6 : Squarefree 6) : (unitWeight (Icc 1 10) 6 h6 10).siftedSum = 3 := by
  rw [siftedSum_unitWeight]
  have h : #((Icc 1 10).filter (Nat.Coprime 6)) = 3 := by decide
  rw [h]
  norm_num

end BoundingSieve
