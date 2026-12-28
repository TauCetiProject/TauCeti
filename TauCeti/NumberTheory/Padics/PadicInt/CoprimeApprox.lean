/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Approximating pairs of `p`-adic integers by coprime natural numbers

A pair `(a, b)` of `p`-adic integers is a `p`-adic limit of pairs of coprime natural numbers exactly
when `p` does not divide both `a` and `b`: the condition is necessary because coprime numbers are
not both divisible by `p`, and the set of pairs not both divisible by `p` is closed. This file
proves sufficiency, with an explicit approximation modulo every power of `p`.

The construction uses only the Chinese remainder theorem. Approximate `b` by a positive natural
number `B`, then choose `A` congruent to an approximation of `a` modulo a power of `p` and
congruent to `1` modulo the part of `B` prime to `p`. Such approximations are used to show that
families of integral objects cut out by coprimality conditions have large `p`-adic closures, as
for the coefficient pairs of minimal short Weierstrass equations.

## Main results

* `PadicInt.exists_coprime_dvd_sub`: if `p ∤ a` or `p ∤ b`, then for every `k` there are coprime
  natural numbers `A`, `B` with `A ≡ a` and `B ≡ b` modulo `p ^ k`.
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- **Coprime natural numbers are `p`-adically dense where `p` does not divide both
coordinates.** If `(a, b) ∈ ℤ_p²` has `p ∤ a` or `p ∤ b`, then for every `k` there are coprime
natural numbers `A`, `B` with `A ≡ a` and `B ≡ b` modulo `p ^ k`. -/
theorem exists_coprime_dvd_sub {a b : ℤ_[p]} (h : ¬ ((p : ℤ_[p]) ∣ a ∧ (p : ℤ_[p]) ∣ b))
    (k : ℕ) : ∃ A B : ℕ, A.Coprime B ∧
      (p : ℤ_[p]) ^ k ∣ (A : ℤ_[p]) - a ∧ (p : ℤ_[p]) ^ k ∣ (B : ℤ_[p]) - b := by
  have hp : p.Prime := Fact.out
  -- `B` is a positive approximation of `b` modulo `p ^ (k + 1)`, and `A` approximates `a` and
  -- is `≡ 1` modulo the part of `B` prime to `p`. The extra precision makes `p ∣ A` and `p ∣ B`
  -- force `p ∣ a` and `p ∣ b`.
  have happr (x : ℤ_[p]) : (p : ℤ_[p]) ^ (k + 1) ∣ ((x.appr (k + 1) : ℕ) : ℤ_[p]) - x :=
    dvd_sub_comm.1 (dvd_sub_appr x (k + 1))
  set B := b.appr (k + 1) + p ^ (k + 1) with hB
  have hB0 : B ≠ 0 := (Nat.add_pos_right _ (pow_pos hp.pos _)).ne'
  obtain ⟨A, hAa, hA1⟩ :=
    Nat.chineseRemainder ((Nat.coprime_ordCompl hp hB0).pow_left (k + 1)) (a.appr (k + 1)) 1
  have hcop : A.Coprime (ordCompl[p] B) := by
    rw [Nat.Coprime, hA1.gcd_eq, Nat.gcd_one_left]
  have hdA : (p : ℤ_[p]) ^ (k + 1) ∣ (A : ℤ_[p]) - a := by
    have h₁ : (p : ℤ_[p]) ^ (k + 1) ∣ (A : ℤ_[p]) - (a.appr (k + 1) : ℕ) := by
      simpa using map_dvd (Int.castRingHom ℤ_[p]) (Nat.modEq_iff_dvd.1 hAa.symm)
    simpa using dvd_add h₁ (happr a)
  have hdB : (p : ℤ_[p]) ^ (k + 1) ∣ (B : ℤ_[p]) - b := by
    have : (B : ℤ_[p]) - b = ((b.appr (k + 1) : ℕ) - b) + (p : ℤ_[p]) ^ (k + 1) := by
      simp only [hB]
      push_cast
      ring
    rw [this]
    exact dvd_add (happr b) dvd_rfl
  refine ⟨A, B, Nat.coprime_of_dvd fun ℓ hℓ hℓA hℓB ↦ ?_,
    (pow_dvd_pow _ k.le_succ).trans hdA, (pow_dvd_pow _ k.le_succ).trans hdB⟩
  by_cases hℓp : ℓ = p
  · subst hℓp
    have hdvd {N : ℕ} {x : ℤ_[ℓ]} (hN : ℓ ∣ N)
        (hx : (ℓ : ℤ_[ℓ]) ^ (k + 1) ∣ (N : ℤ_[ℓ]) - x) : (ℓ : ℤ_[ℓ]) ∣ x := by
      have h₂ := (dvd_pow_self (ℓ : ℤ_[ℓ]) k.succ_ne_zero).trans hx
      simpa using dvd_sub (Nat.cast_dvd_cast hN) h₂
    exact h ⟨hdvd hℓA hdA, hdvd hℓB hdB⟩
  · -- A prime `ℓ ≠ p` dividing `B` divides its `p`-free part, which is coprime to `A`.
    have hℓm : ℓ ∣ ordCompl[p] B :=
      Nat.dvd_ordCompl_of_dvd_not_dvd hℓB fun hpℓ ↦
        hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).1 hpℓ).symm
    exact hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hℓA hℓm)

end PadicInt
