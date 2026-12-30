/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Computational.AKS.Identities
public import TauCeti.NumberTheory.Computational.AKS.Parameter
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic

/-!
# The AKS arithmetic predicate

Shoup's presentation of the AKS primality test accepts `n` when `n > 1`, `n` is not a perfect
power `a ^ b` with `a, b > 1`, and, writing `r` for the least AKS-admissible modulus
`TauCeti.Computational.aksParameter n`, either `r = n`, or `r` is coprime to `n` and the AKS
polynomial congruences `(X + j) ^ n ≡ X ^ n + j` modulo `(n, X ^ r - 1)` hold for
`1 ≤ j ≤ 2 * len(n) * ⌊√r⌋ + 1`. This file states that acceptance condition as an arithmetic
predicate, with no reference to how it is evaluated, and proves that it holds at every prime.
The converse, that only primes are accepted, is the substance of the correctness theorem of the
test, proved in `TauCeti.NumberTheory.Computational.AKS.Correctness`.

## Main definitions

* `TauCeti.Computational.AKSAccepts n`: the conjunction above.

## Main results

* `TauCeti.Computational.aksAccepts_iff`: the predicate unfolded.
* `TauCeti.Computational.AKSAccepts.one_lt`: an accepted integer is greater than one.
* `TauCeti.Computational.not_aksAccepts_pow`: a perfect power `a ^ b` with `a, b > 1` is
  rejected.
* `TauCeti.Computational.aksAccepts_of_prime`: every prime is accepted.

The file ends with computed checks: `2` is accepted through the alternative `aksParameter 2 = 2`;
`9 = 3 ^ 2` is rejected as a perfect power, independently of its polynomial congruences; and `1`
is rejected.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., §21.2,
  Figure 21.1, p. 550.
-/

public section

noncomputable section

namespace TauCeti.Computational

/-- *Shoup's AKS test*, as an arithmetic predicate: `n > 1`, `n` is not a perfect power `a ^ b`
with `a, b > 1`, and for `r = aksParameter n` either `r = n`, or `r` is coprime to `n` and the
AKS polynomial congruences modulo `(n, X ^ r - 1)` hold for `1 ≤ j ≤ 2 * aksLen n * ⌊√r⌋ + 1`. -/
def AKSAccepts (n : ℕ) : Prop :=
  1 < n ∧ (¬ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n) ∧
    (aksParameter n = n ∨ (Nat.Coprime n (aksParameter n) ∧
      AKSIdentities n (aksParameter n) (2 * aksLen n * Nat.sqrt (aksParameter n) + 1)))

/-- `AKSAccepts n` unfolded. -/
theorem aksAccepts_iff {n : ℕ} :
    AKSAccepts n ↔ 1 < n ∧ (¬ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n) ∧
      (aksParameter n = n ∨ (Nat.Coprime n (aksParameter n) ∧
        AKSIdentities n (aksParameter n) (2 * aksLen n * Nat.sqrt (aksParameter n) + 1))) :=
  Iff.rfl

/-- An integer accepted by the AKS test is greater than one. -/
theorem AKSAccepts.one_lt {n : ℕ} (h : AKSAccepts n) : 1 < n := h.1

/-- A perfect power `a ^ b` with `a, b > 1` is rejected by the AKS test. -/
theorem not_aksAccepts_pow {a b : ℕ} (ha : 1 < a) (hb : 1 < b) : ¬ AKSAccepts (a ^ b) :=
  fun h ↦ h.2.1 ⟨a, b, ha, hb, rfl⟩

/-- Every prime is accepted by the AKS test. -/
theorem aksAccepts_of_prime {n : ℕ} (hn : n.Prime) : AKSAccepts n := by
  refine ⟨hn.one_lt, fun ⟨a, b, _, hb, hab⟩ ↦ hb.ne' (hn.pow_eq_iff.1 hab).2, ?_⟩
  rcases (aksParameter_le_self n).lt_or_eq with hlt | heq
  · exact Or.inr ⟨Nat.coprime_of_lt_prime (by have := two_le_aksParameter hn.one_lt; omega) hlt hn,
      aksIdentities_of_prime hn _ _⟩
  · exact Or.inl heq

example : AKSAccepts 2 :=
  ⟨one_lt_two, (aksAccepts_of_prime Nat.prime_two).2.1,
    Or.inl (le_antisymm (aksParameter_le_self 2) (two_le_aksParameter one_lt_two))⟩

example : ¬ AKSAccepts 9 := not_aksAccepts_pow (a := 3) (b := 2) (by norm_num) (by norm_num)

example : ¬ AKSAccepts 1 := fun h ↦ h.one_lt.false

end TauCeti.Computational

end
