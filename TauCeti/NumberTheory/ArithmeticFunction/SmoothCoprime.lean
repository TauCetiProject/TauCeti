/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.SmoothNumbers

/-!
# Smooth and coprime factors of Dirichlet convolutions

Fix `Q : ℕ`. Call `m` `Q`-smooth when `m ∈ Nat.factoredNumbers Q.primeFactors`, that is, when
`m ≠ 0` and every prime factor of `m` is a prime factor of `Q`. For `Q ≠ 0` these are the positive
integers all of whose prime factors divide `Q`, and every positive integer factors uniquely as
`m r` with `m` `Q`-smooth and `r` coprime to `Q`. (For `Q = 0` the only `Q`-smooth number and the
only number coprime to `Q` are both `1`.) Consequently, if `γ` is an arithmetic function supported
on the `Q`-smooth numbers and `b` one supported on the numbers coprime to `Q`, the Dirichlet
convolution `γ * b` takes the value `γ(m) b(r)` at `m r`: its values record both factors
separately. When `b(1) = 1` and `γ ≠ 0`, the product `γ * b` therefore determines `b`.

Over a semiring without zero divisors, arithmetic functions have no zero divisors either: if `m`
and `n` are the least indices at which `f` and `g` do not vanish, then `(f * g)(m n) = f(m) g(n)`.

## Main results

* `ArithmeticFunction.instNoZeroDivisors`: arithmetic functions over a semiring without zero
  divisors have no zero divisors.
* `ArithmeticFunction.mul_apply_mul_of_coprime`: `(γ * b)(m r) = γ(m) b(r)` for `γ` supported on
  the `Q`-smooth numbers, `b` on the numbers coprime to `Q`, `m` smooth and `r` coprime to `Q`.
* `ArithmeticFunction.eq_of_mul_eq_mul_of_coprime`: in that situation, if `b₁ 1 = b₂ 1 = 1` and
  `γ₁ ≠ 0`, then `γ₁ * b₁ = γ₂ * b₂` forces `b₁ = b₂`.

## References

* T. M. Apostol, *Introduction to analytic number theory*, Chapter 2, for the
  ring of arithmetic functions.
-/

public section

open Finset

namespace ArithmeticFunction

variable {R : Type*}

/-- **Arithmetic functions over a semiring without zero divisors have no zero divisors.** If `f`
and `g` are nonzero and `m`, `n` are the least indices with `f m ≠ 0` and `g n ≠ 0`, then
`(f * g)(m n) = f(m) g(n) ≠ 0`, since every other factorization `m n = a b` has `a < m` or
`b < n`. -/
instance instNoZeroDivisors [Semiring R] [NoZeroDivisors R] :
    NoZeroDivisors (ArithmeticFunction R) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} h := by
    classical
    by_contra! H
    have hf : ∃ m, f m ≠ 0 := by
      by_contra! hf
      exact H.1 (ext hf)
    have hg : ∃ n, g n ≠ 0 := by
      by_contra! hg
      exact H.2 (ext hg)
    have hm := Nat.find_spec hf
    have hn := Nat.find_spec hg
    have hm0 : Nat.find hf ≠ 0 := fun h0 ↦ hm (by simp [h0])
    have hn0 : Nat.find hg ≠ 0 := fun h0 ↦ hn (by simp [h0])
    have H₀ := congr($h (Nat.find hf * Nat.find hg))
    rw [ArithmeticFunction.mul_apply, zero_apply, sum_eq_single (Nat.find hf, Nat.find hg)] at H₀
    · exact mul_ne_zero hm hn H₀
    · rintro ⟨a, b⟩ hab hne
      rw [Nat.mem_divisorsAntidiagonal] at hab
      dsimp only at hab
      rcases lt_or_ge a (Nat.find hf) with ha | ha
      · rw [not_not.mp (Nat.find_min hf ha), zero_mul]
      rcases lt_or_ge b (Nat.find hg) with hb | hb
      · rw [not_not.mp (Nat.find_min hg hb), mul_zero]
      -- otherwise `a b = m n` with `a ≥ m` and `b ≥ n` forces `a = m` and `b = n`
      refine absurd ?_ hne
      have ha' : a = Nat.find hf := le_antisymm (by nlinarith [Nat.pos_of_ne_zero hn0]) ha
      subst ha'
      rw [Nat.mul_left_cancel (Nat.pos_of_ne_zero hm0) hab.1]
    · exact fun h ↦ absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero hm0 hn0⟩) h

/-- A `Q`-smooth number is coprime to every positive integer coprime to `Q`. -/
private theorem coprime_of_mem_factoredNumbers {Q m r : ℕ}
    (hm : m ∈ Nat.factoredNumbers Q.primeFactors) (hr : r.Coprime Q) (hr0 : r ≠ 0) :
    m.Coprime r := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset] at hm
  exact (Nat.disjoint_primeFactors hm.1 hr0).mp (hr.disjoint_primeFactors.mono_right hm.2).symm

/-- **A convolution of a smooth and a coprime function.** Let `γ` be supported on the `Q`-smooth
numbers and `b` on the numbers coprime to `Q`. For `m` smooth and `r` coprime to `Q`,
`(γ * b)(m r) = γ(m) b(r)`: the only factorization `m r = d e` with `d` smooth and `e` coprime to
`Q` is `d = m`, `e = r`. -/
theorem mul_apply_mul_of_coprime [Semiring R] {Q : ℕ} {γ b : ArithmeticFunction R}
    (hγ : Function.support γ ⊆ Nat.factoredNumbers Q.primeFactors)
    (hb : ∀ n, b n ≠ 0 → n.Coprime Q) {m r : ℕ} (hm : m ∈ Nat.factoredNumbers Q.primeFactors)
    (hr : r.Coprime Q) :
    (γ * b) (m * r) = γ m * b r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hm0 := Nat.ne_zero_of_mem_factoredNumbers hm
  rw [ArithmeticFunction.mul_apply, sum_eq_single (m, r)]
  · rintro ⟨d, e⟩ hde hne
    rw [Nat.mem_divisorsAntidiagonal] at hde
    by_contra H
    have hd : d ∈ Nat.factoredNumbers Q.primeFactors := hγ (left_ne_zero_of_mul H)
    have he := hb e (right_ne_zero_of_mul H)
    have he0 : e ≠ 0 := right_ne_zero_of_mul (hde.1 ▸ hde.2)
    -- `d ∣ m` because `d` is coprime to `r`, and `e ∣ r` because `e` is coprime to `m`
    obtain ⟨u, hu⟩ := (coprime_of_mem_factoredNumbers hd hr hr0).dvd_of_dvd_mul_right
      (hde.1 ▸ dvd_mul_right d e)
    obtain ⟨v, hv⟩ := (coprime_of_mem_factoredNumbers hm he he0).symm.dvd_of_dvd_mul_left
      (hde.1 ▸ dvd_mul_left e d)
    have huv : u * v = 1 := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero
        (left_ne_zero_of_mul (hde.1 ▸ hde.2)) he0)) ?_
      calc d * e * (u * v) = d * u * (e * v) := by ring
        _ = d * e * 1 := by rw [← hu, ← hv, mul_one, ← hde.1]
    obtain ⟨rfl, rfl⟩ := mul_eq_one.mp huv
    exact hne (by rw [hu, hv, mul_one, mul_one])
  · exact fun h ↦ absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero hm0 hr0⟩) h

/-- **The coprime factor of a convolution is determined by the product.** Let `γ₁`, `γ₂` be
supported on the `Q`-smooth numbers and `b₁`, `b₂` on the numbers coprime to `Q`, with
`b₁ 1 = b₂ 1 = 1`. If `γ₁ * b₁ = γ₂ * b₂` and `γ₁ ≠ 0`, then `b₁ = b₂`. Evaluating at `m` smooth
gives `γ₁(m) = γ₂(m)`, and then at `m r`, for an `m` with `γ₁(m) ≠ 0`, gives `b₁(r) = b₂(r)`. -/
theorem eq_of_mul_eq_mul_of_coprime [Semiring R] [IsLeftCancelMulZero R] {Q : ℕ}
    {γ₁ γ₂ b₁ b₂ : ArithmeticFunction R}
    (hγ₁ : Function.support γ₁ ⊆ Nat.factoredNumbers Q.primeFactors)
    (hγ₂ : Function.support γ₂ ⊆ Nat.factoredNumbers Q.primeFactors)
    (hb₁ : ∀ n, b₁ n ≠ 0 → n.Coprime Q) (hb₂ : ∀ n, b₂ n ≠ 0 → n.Coprime Q)
    (h₁ : b₁ 1 = 1) (h₂ : b₂ 1 = 1) (hγ : γ₁ ≠ 0) (h : γ₁ * b₁ = γ₂ * b₂) :
    b₁ = b₂ := by
  have key {m r : ℕ} (hm : m ∈ Nat.factoredNumbers Q.primeFactors) (hr : r.Coprime Q) :
      γ₁ m * b₁ r = γ₂ m * b₂ r := by
    rw [← mul_apply_mul_of_coprime hγ₁ hb₁ hm hr, h, mul_apply_mul_of_coprime hγ₂ hb₂ hm hr]
  obtain ⟨m, hm⟩ : ∃ m, γ₁ m ≠ 0 := by
    by_contra! H
    exact hγ (ext H)
  have hmQ : m ∈ Nat.factoredNumbers Q.primeFactors := hγ₁ hm
  have hγm : γ₁ m = γ₂ m := by
    simpa only [h₁, h₂, mul_one] using key hmQ (Nat.coprime_one_left Q)
  ext r
  by_cases hr : r.Coprime Q
  · exact mul_left_cancel₀ hm (by rw [key hmQ hr, hγm])
  · rw [not_ne_iff.mp (mt (hb₁ r) hr), not_ne_iff.mp (mt (hb₂ r) hr)]

end ArithmeticFunction
