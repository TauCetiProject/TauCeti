/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import TauCeti.AlgebraicTopology.Spectra.QuotientExponent

/-!
# High-powered integers

A positive integer `m` is *high-powered* when its exponent at every prime `p` dividing it
satisfies the E₁ quotient exponent condition `TauCeti.E1QuotientExponent p`: at `p = 2` the
exponent is even and at least four, and at an odd prime it is at least two. The integers
`1, 9, 16, 64` are high-powered, while `0, 3, 8, 12, 32` are not.

They index the compatible tower of E₁ Moore spectra `S/m` that Meyer and Wagner use to compute
finite-coefficient `TC⁻` relative to `ku` and `KU`: at an odd prime `p` the quotients `S/p^α` in
their tower are E₁ for `α ≥ 2`, and at `p = 2` the quotients `S/4^β` are E₁ for `β ≥ 2`. This
file records only the arithmetic; it attaches no spectrum to `m`.

## Main definitions and results

* `Nat.HighPowered m`: `m` is positive and every prime exponent of `m` satisfies
  `E1QuotientExponent`.
* `Nat.highPowered_iff`: the same condition spelled out on `Nat.factorization`.
* `Nat.Prime.highPowered_pow_iff` and `Nat.Coprime.highPowered_mul_iff`: the condition is checked
  one prime power at a time.
* `Nat.HighPowered.mul` and `Nat.HighPowered.pow`: high-powered integers are closed under products
  and powers.
* `Even.highPowered_pow`: `d ^ k` is high-powered for every positive `d` as soon as `k` is even and
  at least four.
* `Nat.exists_dvd_highPowered`: every positive integer divides a high-powered one (namely its
  fourth power), so the high-powered integers are cofinal under divisibility.

## References

* Samuel Meyer and Ferdinand Wagner, *q-Hodge complexes and refined TC⁻*, arXiv:2410.23115v4,
  §3.1, paragraph 3.3, p. 30.
-/

open TauCeti

namespace Nat

/-- A natural number `m` is *high-powered* when it is positive and, at every prime `p` dividing
it, the exponent `m.factorization p` satisfies `TauCeti.E1QuotientExponent p`: it is even and at
least four at `p = 2`, and at least two at an odd prime. -/
public def HighPowered (m : ℕ) : Prop :=
  0 < m ∧ ∀ p ∈ m.primeFactors, E1QuotientExponent p (m.factorization p)

/-- Unfold `Nat.HighPowered`: positivity together with `E1QuotientExponent` at every prime
factor. -/
public theorem highPowered_def {m : ℕ} :
    m.HighPowered ↔ 0 < m ∧ ∀ p ∈ m.primeFactors, E1QuotientExponent p (m.factorization p) :=
  Iff.rfl

/-- `m` is high-powered exactly when it is positive and its exponent at every prime `p` dividing
it satisfies `E1QuotientExponent p`. -/
public theorem highPowered_iff_forall_prime {m : ℕ} :
    m.HighPowered ↔
      0 < m ∧ ∀ p, p.Prime → p ∣ m → E1QuotientExponent p (m.factorization p) := by
  rw [highPowered_def]
  refine and_congr_right fun hm ↦ ?_
  simp only [mem_primeFactors, hm.ne', ne_eq, not_false_eq_true, and_true, and_imp]

namespace HighPowered

variable {m : ℕ}

/-- A high-powered integer is positive. -/
public theorem pos (h : m.HighPowered) : 0 < m :=
  h.1

/-- A high-powered integer is nonzero. -/
public theorem ne_zero (h : m.HighPowered) : m ≠ 0 :=
  h.pos.ne'

/-- At every prime factor of a high-powered integer the exponent satisfies
`E1QuotientExponent`. -/
public theorem e1QuotientExponent (h : m.HighPowered) {p : ℕ} (hp : p ∈ m.primeFactors) :
    E1QuotientExponent p (m.factorization p) :=
  h.2 p hp

/-- Every exponent `m.factorization p` of a high-powered integer `m` is either zero or satisfies
`E1QuotientExponent p`. -/
public theorem factorization_eq_zero_or (h : m.HighPowered) (p : ℕ) :
    m.factorization p = 0 ∨ E1QuotientExponent p (m.factorization p) := by
  by_cases hp : p ∈ m.primeFactors
  · exact Or.inr (h.e1QuotientExponent hp)
  · exact Or.inl (Finsupp.notMem_support_iff.mp (by rwa [support_factorization]))

/-- The `2`-adic exponent of a high-powered integer is zero, or even and at least four. -/
public theorem factorization_two_eq_zero_or (h : m.HighPowered) :
    m.factorization 2 = 0 ∨ Even (m.factorization 2) ∧ 4 ≤ m.factorization 2 := by
  simpa using h.factorization_eq_zero_or 2

/-- Every prime exponent of a high-powered integer is zero or at least two. At odd primes this is
the full condition; at `2` the exponent is moreover even and at least four. -/
public theorem factorization_eq_zero_or_two_le (h : m.HighPowered) (p : ℕ) :
    m.factorization p = 0 ∨ 2 ≤ m.factorization p := by
  rcases h.factorization_eq_zero_or p with hp | hp
  · exact Or.inl hp
  · exact Or.inr ((e1QuotientExponent_iff p _).mp hp).1

end HighPowered

/-- A positive integer is high-powered exactly when its prime exponents satisfy
`E1QuotientExponent` wherever they are nonzero; positivity has to be imposed separately, since
`Nat.factorization 0 = 0`. -/
public theorem highPowered_iff_factorization_eq_zero_or {m : ℕ} :
    m.HighPowered ↔
      0 < m ∧ ∀ p, m.factorization p = 0 ∨ E1QuotientExponent p (m.factorization p) := by
  refine ⟨fun h ↦ ⟨h.pos, h.factorization_eq_zero_or⟩, fun ⟨hm, h⟩ ↦ ⟨hm, fun p hp ↦ ?_⟩⟩
  rw [← support_factorization, Finsupp.mem_support_iff] at hp
  exact (h p).resolve_left hp

/-- **High-powered integers on `Nat.factorization`.** `m` is high-powered exactly when it is
positive, its `2`-adic exponent is zero or even and at least four, and its exponent at every odd
prime is zero or at least two. -/
public theorem highPowered_iff {m : ℕ} :
    m.HighPowered ↔ 0 < m ∧
      (m.factorization 2 = 0 ∨ Even (m.factorization 2) ∧ 4 ≤ m.factorization 2) ∧
      ∀ p, p.Prime → p ≠ 2 → m.factorization p = 0 ∨ 2 ≤ m.factorization p := by
  refine ⟨fun h ↦ ⟨h.pos, h.factorization_two_eq_zero_or,
      fun p _ _ ↦ h.factorization_eq_zero_or_two_le p⟩,
    fun ⟨hm, h2, hodd⟩ ↦ highPowered_iff_factorization_eq_zero_or.mpr ⟨hm, fun p ↦ ?_⟩⟩
  by_cases hp2 : p = 2
  · subst hp2
    simpa using h2
  by_cases hp : p.Prime
  · simpa [hp2] using hodd p hp hp2
  · exact Or.inl (factorization_eq_zero_of_not_prime m hp)

/-- `0` is not high-powered. -/
@[simp]
public theorem not_highPowered_zero : ¬ (0 : ℕ).HighPowered :=
  fun h ↦ h.ne_zero rfl

/-- `1` is high-powered: it has no prime factors. -/
@[simp]
public theorem highPowered_one : (1 : ℕ).HighPowered :=
  ⟨Nat.one_pos, by simp⟩

/-- A positive power `p ^ k` of a prime is high-powered exactly when `k` satisfies
`E1QuotientExponent p`. -/
public theorem Prime.highPowered_pow_iff {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).HighPowered ↔ E1QuotientExponent p k := by
  simp [highPowered_def, primeFactors_prime_pow hk hp, hp.factorization_self, Nat.pow_pos hp.pos]

/-- A prime is never high-powered: its exponent at itself is one. -/
public theorem Prime.not_highPowered {p : ℕ} (hp : p.Prime) : ¬ p.HighPowered := fun h ↦ by
  have := (hp.highPowered_pow_iff one_ne_zero).mp (by rwa [pow_one])
  simp [e1QuotientExponent_iff] at this

/-- The product of two high-powered integers is high-powered: the exponents add, and the
conditions on them are closed under addition. -/
public theorem HighPowered.mul {m n : ℕ} (hm : m.HighPowered) (hn : n.HighPowered) :
    (m * n).HighPowered := by
  refine highPowered_iff_factorization_eq_zero_or.mpr ⟨Nat.mul_pos hm.pos hn.pos, fun p ↦ ?_⟩
  have hmp := hm.factorization_eq_zero_or p
  have hnp := hn.factorization_eq_zero_or p
  rw [factorization_mul hm.ne_zero hn.ne_zero, add_apply]
  simp only [e1QuotientExponent_iff] at hmp hnp ⊢
  grind

/-- Every power of a high-powered integer is high-powered. -/
public theorem HighPowered.pow {m : ℕ} (h : m.HighPowered) (k : ℕ) : (m ^ k).HighPowered := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [pow_succ] using ih.mul h

/-- The product of two coprime integers is high-powered exactly when both factors are.
Coprimality is only needed to pass from the product to the factors; see `Nat.HighPowered.mul`. -/
public theorem Coprime.highPowered_mul_iff {m n : ℕ} (hmn : m.Coprime n) :
    (m * n).HighPowered ↔ m.HighPowered ∧ n.HighPowered := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.1.mul h.2⟩
  simp only [highPowered_def, hmn.primeFactors_mul, Finset.forall_mem_union,
    CanonicallyOrderedAdd.mul_pos] at h
  obtain ⟨⟨hm0, hn0⟩, hpm, hpn⟩ := h
  refine ⟨⟨hm0, fun p hp ↦ ?_⟩, ⟨hn0, fun p hp ↦ ?_⟩⟩
  · rw [← factorization_eq_of_coprime_left hmn (mem_primeFactors_iff_mem_primeFactorsList.mp hp)]
    exact hpm p hp
  · rw [← factorization_eq_of_coprime_right hmn (mem_primeFactors_iff_mem_primeFactorsList.mp hp)]
    exact hpn p hp

/-- For every positive `d`, the power `d ^ k` is high-powered when `k` is even and at least four:
every nonzero prime exponent of `d ^ k` is a positive multiple of `k`. -/
public theorem _root_.Even.highPowered_pow {d k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (hd : 0 < d) :
    (d ^ k).HighPowered := by
  have hk0 : k ≠ 0 := by omega
  refine ⟨Nat.pow_pos hd, fun p hp ↦ ?_⟩
  rw [primeFactors_pow d hk0, ← support_factorization, Finsupp.mem_support_iff] at hp
  have hv : 0 < d.factorization p := Nat.pos_of_ne_zero hp
  have hkv : k ≤ k * d.factorization p := Nat.le_mul_of_pos_right k hv
  rw [factorization_pow, smul_apply, smul_eq_mul, e1QuotientExponent_iff]
  exact ⟨by omega, fun _ ↦ ⟨hk.mul_right _, by omega⟩⟩

/-- Every positive integer `d` divides a high-powered integer, namely `d ^ 4`. Hence the
high-powered integers are cofinal in the positive integers ordered by divisibility. -/
public theorem exists_dvd_highPowered {d : ℕ} (hd : 0 < d) : ∃ m, d ∣ m ∧ m.HighPowered :=
  ⟨d ^ 4, dvd_pow_self d four_ne_zero, Even.highPowered_pow (by decide) le_rfl hd⟩

end Nat
