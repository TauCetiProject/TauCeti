/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Data.Nat.Factorization.Basic

/-!
# Casts, zero divisors and supports of arithmetic functions

Mathlib's `ArithmeticFunction.natCoe_one` and `ArithmeticFunction.natCoe_mul` say that the cast
`ArithmeticFunction ℕ → ArithmeticFunction R` into a semiring preserves the Dirichlet unit and
Dirichlet convolution. This file adds the consequence for convolution powers. It also shows that
over a semiring without zero divisors, arithmetic functions have no zero divisors either: if `m`
and `n` are the least indices at which `f` and `g` do not vanish, then `(f * g)(m n) = f(m) g(n)`.
Finally, Dirichlet convolution keeps the support in a set of indices closed under multiplication,
such as the numbers coprime to a given one; in particular, if `f` vanishes below `M` and `g`
vanishes below `N`, then `f * g` vanishes below `M * N`, and `g ^ K` vanishes below `N ^ K`.

## Main results

* `ArithmeticFunction.natCoe_pow`: the cast `ArithmeticFunction ℕ → ArithmeticFunction R`
  commutes with convolution powers.
* `ArithmeticFunction.instNoZeroDivisors`: arithmetic functions over a semiring without zero
  divisors have no zero divisors.
* `ArithmeticFunction.support_mul_subset`: if `F` and `G` are supported on a set of indices closed
  under multiplication, so is `F * G`.
* `ArithmeticFunction.mul_apply_eq_zero_of_lt_mul`: if `f` vanishes below `M` and `g` vanishes
  below `N`, then `f * g` vanishes below `M * N`.
* `ArithmeticFunction.pow_apply_eq_zero_of_lt_pow`: if `g` vanishes below `N`, then its `K`-th
  convolution power `g ^ K` vanishes below `N ^ K`.
* `ArithmeticFunction.IsMultiplicative.of_factorization_prod`: an arithmetic function that is a
  product of local factors over the factorization of each `n ≠ 0` is multiplicative.
* `ArithmeticFunction.IsMultiplicative.abs_apply_le_of_prime_pow`: a bound
  `|f(p ^ k)| ≤ g(p ^ k)` at the prime powers between multiplicative functions holds at every `n`.

## References

* T. M. Apostol, *Introduction to analytic number theory*, Chapter 2, for the
  ring of arithmetic functions.
-/

public section

open Finset

namespace ArithmeticFunction

/-- The cast of an `ℕ`-valued arithmetic function commutes with Dirichlet-convolution powers. -/
@[simp, norm_cast]
theorem natCoe_pow {R : Type*} [Semiring R] (f : ArithmeticFunction ℕ) (k : ℕ) :
    (↑(f ^ k) : ArithmeticFunction R) = (f : ArithmeticFunction R) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, natCoe_one]
  | succ k ih => rw [pow_succ, pow_succ, natCoe_mul, ih]

/-- **Arithmetic functions over a semiring without zero divisors have no zero divisors.** If `f`
and `g` are nonzero and `m`, `n` are the least indices with `f m ≠ 0` and `g n ≠ 0`, then
`(f * g)(m n) = f(m) g(n) ≠ 0`, since every other factorization `m n = a b` has `a < m` or
`b < n`. -/
instance instNoZeroDivisors {R : Type*} [Semiring R] [NoZeroDivisors R] :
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

/-- **Dirichlet convolution keeps supports closed under multiplication.** If `F` and `G` are
supported on a set `T` of indices closed under multiplication, so is `F * G`: a nonzero value
`(F * G)(n)` has a nonzero summand `F(d) G(e)` with `d e = n`. -/
theorem support_mul_subset {R : Type*} [Semiring R] {T : Set ℕ}
    (hT : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) {F G : ArithmeticFunction R}
    (hF : Function.support F ⊆ T) (hG : Function.support G ⊆ T) :
    Function.support (F * G) ⊆ T := fun n hn ↦ by
  rw [Function.mem_support, ArithmeticFunction.mul_apply] at hn
  obtain ⟨⟨d, e⟩, hde, hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [← (Nat.mem_divisorsAntidiagonal.mp hde).1]
  exact hT d (hF (left_ne_zero_of_mul hne)) e (hG (right_ne_zero_of_mul hne))

/-- If `f` vanishes below `M` and `g` vanishes below `N`, then `f * g` vanishes below `M * N`. -/
theorem mul_apply_eq_zero_of_lt_mul {R : Type*} [Semiring R] {f g : ArithmeticFunction R}
    {M N n : ℕ} (hf : ∀ m < M, f m = 0) (hg : ∀ m < N, g m = 0) (hn : n < M * N) :
    (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
  rcases lt_or_ge a M with ha | ha
  · rw [hf a ha, zero_mul]
  · rcases lt_or_ge b N with hb | hb
    · rw [hg b hb, mul_zero]
    · exact absurd ((Nat.mul_le_mul ha hb).trans_eq (Nat.mem_divisorsAntidiagonal.mp hab).1)
        hn.not_ge

/-- If `g` vanishes below `N`, then its `K`-th Dirichlet convolution power vanishes below
`N ^ K`. -/
theorem pow_apply_eq_zero_of_lt_pow {R : Type*} [Semiring R] {g : ArithmeticFunction R}
    {N K n : ℕ} (hg : ∀ m < N, g m = 0) (hn : n < N ^ K) :
    (g ^ K) n = 0 := by
  induction K generalizing n with
  | zero =>
    rw [pow_zero] at hn
    simp [Nat.lt_one_iff.mp hn]
  | succ K ih =>
    rw [pow_succ'] at hn ⊢
    exact mul_apply_eq_zero_of_lt_mul hg (fun _ hm ↦ ih hm) hn

/-- **A product of local factors over the factorization is multiplicative**: if
`f n = ∏ p ∈ n.primeFactors, g p (v_p(n))` for each `n ≠ 0`, then `f` is multiplicative. -/
theorem IsMultiplicative.of_factorization_prod {R : Type*} [CommMonoidWithZero R]
    {f : ArithmeticFunction R} (g : ℕ → ℕ → R)
    (hf : ∀ n, n ≠ 0 → f n = n.factorization.prod g) : f.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_, fun {m n} hm hn hmn ↦ ?_⟩
  · rw [hf 1 one_ne_zero, Nat.factorization_one, Finsupp.prod_zero_index]
  · rw [hf _ (mul_ne_zero hm hn), hf m hm, hf n hn,
      TauCeti.Nat.factorization_prod_mul_of_coprime g hmn]

/-- **Comparison of multiplicative functions at the prime powers.** If `|f(p ^ k)| ≤ g(p ^ k)` for
every prime power `p ^ k` with `k ≠ 0`, then `|f(n)| ≤ g(n)` for every `n`: both sides are
products over the factorization of `n`. -/
theorem IsMultiplicative.abs_apply_le_of_prime_pow {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {f g : ArithmeticFunction R} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (h : ∀ p k : ℕ, p.Prime → k ≠ 0 → |f (p ^ k)| ≤ g (p ^ k))
    (n : ℕ) : |f n| ≤ g n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [hf.multiplicative_factorization f hn, hg.multiplicative_factorization g hn, Finsupp.prod,
    Finsupp.prod, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun p hp ↦
    h p _ (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))
      (Finsupp.mem_support_iff.1 hp)

end ArithmeticFunction
