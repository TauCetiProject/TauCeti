/-
Copyright (c) 2023 Arend Mellendijk and 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Arend Mellendijk, OpenAI Codex
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.PNat.Defs
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Data.Nat.GCD

/-!
# Divisor equivalences, factor pairs, and shifted-index sums

For `N ≠ 0`, the divisors `d` of `N` with `a = N + d` (respectively `a = N - d`) are at most one,
and such a divisor exists exactly when `N < a` and `a - N ∣ N` (respectively `a < N` and
`N - a ∣ a`).
These lemmas evaluate the corresponding indicator products (and sums) over `N.divisors`.

The products over divisors in this file are stated for commutative monoids (commutative groups
for quotients), and each lemma `Nat.prod_…` or `TauCeti.prod_…` has an additive form `Nat.sum_…`
or `TauCeti.sum_…`.

`Nat.prod_divisors_filter_dvd` reindexes divisors divisible by a fixed `m ∣ n` as `m` times
the divisors of `n / m`, and `Nat.divisors_two_mul_filter_odd` identifies the odd divisors of
`2 m` with those of `m`. For a prime `q ∤ m`, `Nat.prod_divisors_prime_mul` pairs each divisor
`d` of `m` with the divisor `q * d` of `q * m`, and `Nat.prod_divisors_prime_pow_mul` indexes the
divisors of `q ^ k * m` by the `q ^ i * d` with `i ≤ k`.

`Nat.prod_divisors_apply_div_left` exchanges the two factors of `n = (n / d) * d` in a product of
`f (n / d) d` over the divisors `d` of `n`.

For `n ≠ 0`, `Nat.prod_divisorsAntidiagonal_ite_dvd` regroups a product over the factor pairs
`(a, b)` of `n`, restricted to `a ∣ m`, as a product over the divisors of `gcd(m, n)`.

`Int.mem_divisorsAntidiagonal_toNat` and `Int.prodMk_toNat_mem_divisorsAntidiagonal_toNat`
identify the pairs of `n.toNat.divisorsAntidiagonal`, for an integer `n`, with the factorisations
of `n` into two positive integers.

`Nat.prod_divisorsAntidiagonal_filter_div` evaluates quotients over the factor pairs with
strictly increasing factors. `Nat.injOn_add_divisorsAntidiagonal_filter_lt` and
`Int.isSquare_sq_sub_four_mul_iff_exists_mem_divisorsAntidiagonal` identify those factor pairs
by their sum and by a positive square discriminant.

`Int.card_divisors` counts the integer divisors of `z` as twice the natural divisors of `|z|`.

`Nat.card_divisors_le_two_mul_sqrt` bounds the number of divisors of `n` by `2 * Nat.sqrt n`,
pairing each divisor `d > √n` with `n / d`.

`Nat.card_divisors_mul_le` is the submultiplicativity `τ(a b) ≤ τ(a) τ(b)` of the number of
divisors, for all `a` and `b`.

`Nat.coe_divisors_subset_setOf_pos` states that the divisors of `n` are positive, as an inclusion
of sets.

`Nat.mul_add_one_eq_iff` solves `m (k + 1) = N` for `N ≠ 0`: `m` divides `N` and `k = N / m - 1`.

`Nat.le_div_two_of_mem_properDivisors` bounds a proper divisor of `n` by `n / 2`. Hence
`Nat.pow_sub_two_mul_pow_div_two_le_of_le_sum_divisors`: if `q ^ n ≤ 1 + ∑_{d ∣ n} f d` and
`f d ≤ q ^ d` for the proper divisors `d`, then `q ^ n - 2 q ^ (n / 2) ≤ f n` with the subtraction
in `ℤ` and `n / 2` the natural-number quotient. Applied with
`f d = d · N_q(d)`, where `N_q(d)` is the number of monic irreducible polynomials of degree `d`
over `𝔽_q`, it bounds the degree-weighted count `n · N_q(n)` from below.

`Nat.prod_Ioc_prod_divisors` (and its additive form `Nat.sum_Ioc_sum_divisors`) regroups a
product over the divisors of `1, …, N` by divisor: `d` occurs `N / d` times.

For radical `P`, `Nat.pairwiseDisjoint_divisors_pow_filter_dvd` states that the families of
divisors of `d ^ M` divisible by `d` are pairwise disjoint as `d` ranges over the divisors of `P`.

`Nat.divisorsAntidiagonal_prime_pow` identifies the factor pairs of a prime power `p ^ k` with the
image of `Finset.antidiagonal k` under `(i, j) ↦ (p ^ i, p ^ j)`.

For coprime `m` and `n`, `Nat.Coprime.divisors_filter_pow_dvd_mul` splits the divisors `d` of
`m * n` with `d ^ k ∣ m * n` as products of the corresponding divisors of `m` and of `n`.
`Nat.Coprime.prod_divisors_mul_eq_prod_prod` writes a product over the divisors of `m * n` as a
double product over the divisors of `m` and of `n`. Accordingly,
`Nat.Coprime.sum_divisors_mul_eq_mul` splits a sum over the divisors of `m * n` into the product of
a sum over the divisors of `m` and one over the divisors of `n`, when each summand `f (d * e)`
factors as `g d * h e`.

For `N ≠ 0`, `TauCeti.nontrivialDivisorEquiv` identifies divisors greater than one with the
subtype of `N.divisors` omitting the unit divisor. `TauCeti.pnatDvdEquivDivisors`,
`TauCeti.pnatMulDvdEquivSigma`, and `TauCeti.pnatMulDvdAndEquivSigma` identify positive divisors
`{M : ℕ+ // (M : ℕ) ∣ N}` with `N.divisors` and positive divisor pairs
`{p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N}` (and its filtered subtypes) with sigma types over
`(N / M).divisors`, providing `Fintype` instances on these subtypes and collapsing sums that
depend only on `M` to `#(N / M).divisors`-weighted divisor sums
(`TauCeti.sum_pnatMulDvd_eq_sum_card_divisors_smul`,
`TauCeti.sum_pnatMulDvdAnd_eq_sum_dite_card_divisors_smul`, and the product forms
`TauCeti.prod_pnatMulDvd_eq_prod_pow_card_divisors`,
`TauCeti.prod_pnatMulDvdAnd_eq_prod_dite_pow_card_divisors`).
-/

public section

namespace Nat

variable {M : Type*} [CommMonoid M]

/-- The divisors of `n` divisible by `m ∣ n` are `m` times the divisors of `n / m`,
so a product over those divisors can be reindexed by division by `m`. -/
@[to_additive /-- The divisors of `n` divisible by `m ∣ n` are `m` times the divisors of
`n / m`, so a sum over those divisors can be reindexed by division by `m`. -/]
theorem prod_divisors_filter_dvd {m n : ℕ} (h : m ∣ n) (f : ℕ → M) :
    (∏ d ∈ n.divisors with m ∣ d, f d) = ∏ d ∈ (n / m).divisors, f (m * d) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨k, rfl⟩ := h
  have hm : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn)
  rw [Nat.mul_div_cancel_left k hm]
  -- Multiplication and division by `m` are inverse bijections between the two index sets.
  refine (Finset.prod_nbij' (m * ·) (· / m) (fun d hd ↦ ?_) (fun d hd ↦ ?_) (fun d _ ↦ ?_)
    (fun d hd ↦ ?_) fun _ _ ↦ rfl).symm
  · simp only [Finset.mem_filter, mem_divisors] at hd ⊢
    exact ⟨⟨Nat.mul_dvd_mul_left m hd.1, hn⟩, dvd_mul_right m d⟩
  · simp only [Finset.mem_filter, mem_divisors] at hd ⊢
    obtain ⟨⟨hdk, -⟩, e, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left e hm]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hm hdk, right_ne_zero_of_mul hn⟩
  · exact Nat.mul_div_cancel_left d hm
  · exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2

/-- In a product over the divisors `d` of `n`, the complementary divisors `n / d` and `d` can be
exchanged. -/
@[to_additive sum_divisors_apply_div_left /-- In a sum over the divisors `d` of `n`, the
complementary divisors `n / d` and `d` can be exchanged. For example, the two forms
`∑ μ (n / d) * f d` and `∑ μ d * f (n / d)` of a Möbius sum are equal. -/]
theorem prod_divisors_apply_div_left (n : ℕ) (f : ℕ → ℕ → M) :
    ∏ d ∈ n.divisors, f (n / d) d = ∏ d ∈ n.divisors, f d (n / d) := by
  rw [← prod_divisorsAntidiagonal' f, prod_divisorsAntidiagonal f]

open Finset in
/-- Remove prescribed factors from both coordinates of a factor pair in a product. -/
@[to_additive /-- Remove prescribed factors from both coordinates of a factor pair in a sum. -/]
theorem prod_divisorsAntidiagonal_filter_dvd {d e n : ℕ} (h : d * e ∣ n) (f : ℕ → ℕ → M) :
    (∏ p ∈ n.divisorsAntidiagonal with d ∣ p.1 ∧ e ∣ p.2, f p.1 p.2) =
      ∏ p ∈ (n / (d * e)).divisorsAntidiagonal, f (d * p.1) (e * p.2) := by
  have hd := dvd_of_mul_right_dvd h
  have he := (Nat.dvd_div_iff_mul_dvd hd).mpr h
  rw [prod_filter, prod_divisorsAntidiagonal
    (fun a b ↦ if d ∣ a ∧ e ∣ b then f a b else 1)]
  simp_rw [ite_and]
  rw [← prod_filter, prod_divisors_filter_dvd hd]
  simp_rw [← Nat.div_div_eq_div_mul]
  rw [← prod_divisors_apply_div_left _ (fun a b ↦ if e ∣ b then f (d * a) b else 1),
    ← prod_filter, prod_divisors_filter_dvd he,
    prod_divisorsAntidiagonal' (fun a b ↦ f (d * a) (e * b))]
  simp only [Nat.div_div_eq_div_mul, mul_assoc]

open Finset in
/-- Group the factor pairs of N n by the gcd of the first factor with N. -/
@[to_additive sum_divisorsAntidiagonal_mul_eq_sum_divisors
  /-- Group the factor pairs of N n by the gcd of the first factor with N. -/]
theorem prod_divisorsAntidiagonal_mul_eq_prod_divisors (N n : ℕ) (f : ℕ → ℕ → M) :
    ∏ p ∈ (N * n).divisorsAntidiagonal, f p.1 p.2 =
      ∏ g ∈ N.divisors, ∏ p ∈ n.divisorsAntidiagonal with p.1.Coprime (N / g),
        f (g * p.1) (N / g * p.2) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  rw [← prod_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ N.gcd p.1)
    (t := N.divisors) (fun p _ ↦ mem_divisors.mpr ⟨gcd_dvd_left _ _, hN⟩)]
  refine prod_congr rfl fun g hg ↦ ?_
  have hgN := dvd_of_mem_divisors hg
  have hg0 := pos_of_mem_divisors hg
  have hmul := Nat.mul_div_cancel' hgN
  have hs : {p ∈ (N * n).divisorsAntidiagonal | N.gcd p.1 = g} =
      {p ∈ (N * n).divisorsAntidiagonal | g ∣ p.1 ∧ N / g ∣ p.2}.filter
        (fun p ↦ N.gcd p.1 = g) := by
    ext p
    simp only [mem_filter]
    refine ⟨fun ⟨hp, he⟩ ↦ ⟨⟨hp, ?_⟩, he⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [← he, ← dvd_mul_left_iff_div_gcd_dvd hN, (mem_divisorsAntidiagonal.mp hp).1]
    exact ⟨gcd_dvd_right .., dvd_mul_right ..⟩
  have hdiv : g * (N / g) ∣ N * n := hmul.dvd.trans (dvd_mul_right ..)
  rw [hs, prod_filter, prod_divisorsAntidiagonal_filter_dvd hdiv
    (fun x y ↦ if N.gcd x = g then f x y else 1), hmul, Nat.mul_div_cancel_left _ (by omega),
    prod_filter]
  refine prod_congr rfl fun p _ ↦ ?_
  have he : N.gcd (g * p.1) = g ↔ p.1.Coprime (N / g) := by
    conv_lhs => lhs; lhs; rw [← hmul]
    rw [Nat.gcd_mul_left, Nat.mul_eq_left hg0.ne', Nat.gcd_comm, Nat.Coprime]
  simp only [he]

/-- The odd divisors of `2 m` are the odd divisors of `m`. -/
theorem divisors_two_mul_filter_odd (m : ℕ) :
    {d ∈ (2 * m).divisors | Odd d} = {d ∈ m.divisors | Odd d} := by
  ext d
  simp only [Finset.mem_filter, mem_divisors, mul_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, true_and, and_congr_left_iff]
  intro hd _
  exact ⟨(coprime_two_right.mpr hd).dvd_of_dvd_mul_left, (·.mul_left 2)⟩

/-- For coprime `m` and `n`, the divisors of `m * n` are the products `d * e` for `d ∣ m` and
`e ∣ n`, each obtained once, so a product over them is a double product. -/
@[to_additive Coprime.sum_divisors_mul_eq_sum_sum /-- For coprime `m` and `n`, the divisors of
`m * n` are the products `d * e` for `d ∣ m` and `e ∣ n`, each obtained once, so a sum over them is
a double sum. -/]
theorem Coprime.prod_divisors_mul_eq_prod_prod {m n : ℕ} (hmn : m.Coprime n) (f : ℕ → M) :
    ∏ d ∈ (m * n).divisors, f d = ∏ d ∈ m.divisors, ∏ e ∈ n.divisors, f (d * e) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.prod_image hmn.mul_injOn_divisors,
    Finset.prod_product]

/-- For a prime `q` not dividing `m`, the divisors of `q ^ k * m` are the `q ^ i * d` for `i ≤ k`
and `d ∣ m`, so a product over them is a double product. -/
@[to_additive sum_divisors_prime_pow_mul /-- For a prime `q` not dividing `m`, the divisors of
`q ^ k * m` are the `q ^ i * d` for `i ≤ k` and `d ∣ m`, so a sum over them is a double sum. -/]
theorem prod_divisors_prime_pow_mul {q m : ℕ} (hq : q.Prime) (hqm : ¬q ∣ m) (k : ℕ) (f : ℕ → M) :
    ∏ d ∈ (q ^ k * m).divisors, f d =
      ∏ d ∈ m.divisors, ∏ i ∈ Finset.range (k + 1), f (q ^ i * d) := by
  rw [((hq.coprime_iff_not_dvd.2 hqm).pow_left k).prod_divisors_mul_eq_prod_prod, Finset.prod_comm]
  simp [divisors_prime_pow hq]

/-- For a prime `q` not dividing `m`, the divisors of `q * m` are the divisors `d` of `m`
together with the `q * d`, so a product over them pairs `f d` with `f (q * d)`. -/
@[to_additive sum_divisors_prime_mul /-- For a prime `q` not dividing `m`, the divisors of
`q * m` are the divisors `d` of `m` together with the `q * d`, so a sum over them pairs `f d`
with `f (q * d)`. -/]
theorem prod_divisors_prime_mul {q m : ℕ} (hq : q.Prime) (hqm : ¬q ∣ m) (f : ℕ → M) :
    ∏ d ∈ (q * m).divisors, f d = ∏ d ∈ m.divisors, (f d * f (q * d)) := by
  simpa [Finset.prod_range_succ] using prod_divisors_prime_pow_mul hq hqm 1 f

/-- The product over the divisors `d` of `N` of `f d` restricted to `a = N + d`. -/
@[to_additive /-- The sum over the divisors `d` of `N` of `f d` restricted to `a = N + d`. -/]
theorem prod_divisors_ite_eq_add {N : ℕ} (hN : N ≠ 0) (a : ℕ) (f : ℕ → M) :
    ∏ d ∈ N.divisors, (if a = N + d then f d else 1) =
      if N < a ∧ a - N ∣ N then f (a - N) else 1 := by
  -- On positive `d`, the guard `a = N + d` says `d = a - N`.
  rw [Finset.prod_congr rfl fun d hd ↦ if_congr (Q := a - N = d)
    (by have := Nat.pos_of_mem_divisors hd; omega) rfl rfl, Finset.prod_ite_eq]
  refine if_congr ⟨fun h ↦ ⟨?_, Nat.dvd_of_mem_divisors h⟩,
    fun h ↦ Nat.mem_divisors.mpr ⟨h.2, hN⟩⟩ rfl rfl
  have := Nat.pos_of_mem_divisors h
  omega

/-- The product over the divisors `d` of `N` of `f d` restricted to `a = N - d`. -/
@[to_additive /-- The sum over the divisors `d` of `N` of `f d` restricted to `a = N - d`. -/]
theorem prod_divisors_ite_eq_sub {N : ℕ} (a : ℕ) (f : ℕ → M) :
    ∏ d ∈ N.divisors, (if a = N - d then f d else 1) =
      if a < N ∧ N - a ∣ a then f (N - a) else 1 := by
  -- On divisors `0 < d ≤ N`, the guard `a = N - d` says `d = N - a`.
  rw [Finset.prod_congr rfl fun d hd ↦ if_congr (Q := N - a = d)
    (by have := Nat.pos_of_mem_divisors hd; have := Nat.divisor_le hd; omega) rfl rfl,
    Finset.prod_ite_eq]
  refine if_congr ?_ rfl rfl
  rw [Nat.mem_divisors]
  -- `N = a + (N - a)` once `a < N`, so `N - a ∣ N` exactly when `N - a ∣ a`.
  by_cases ha : a < N
  · rw [← Nat.dvd_add_self_right (n := a), Nat.add_sub_cancel' ha.le]
    simp [ha, (Nat.zero_lt_of_lt ha).ne']
  · simp [ha, Nat.sub_eq_zero_of_le (not_lt.mp ha)]

/-- Regrouping a product over the factor pairs `(a, b)` of `n ≠ 0`, restricted to `a ∣ m`, by
the divisors `d` of `gcd(m, n)`: the pair `(d, n / d)` contributes `f d (m * n / d ^ 2)`, since
`(n / d) * (m / d) = m * n / d ^ 2`. -/
@[to_additive /-- Regrouping a sum over the factor pairs `(a, b)` of `n ≠ 0`, restricted to
`a ∣ m`, by the divisors `d` of `gcd(m, n)`: the pair `(d, n / d)` contributes
`f d (m * n / d ^ 2)`, since `(n / d) * (m / d) = m * n / d ^ 2`. -/]
theorem prod_divisorsAntidiagonal_ite_dvd {n : ℕ} (hn : n ≠ 0) (m : ℕ) (f : ℕ → ℕ → M) :
    ∏ p ∈ n.divisorsAntidiagonal, (if p.1 ∣ m then f p.1 (p.2 * (m / p.1)) else 1) =
      ∏ d ∈ (m.gcd n).divisors, f d (m * n / d ^ 2) := by
  rw [Nat.prod_divisorsAntidiagonal fun a b ↦ if a ∣ m then f a (b * (m / a)) else 1,
    ← Finset.prod_filter]
  have hs : {a ∈ n.divisors | a ∣ m} = (m.gcd n).divisors := by
    rw [← Nat.divisors_filter_dvd_of_dvd hn (Nat.gcd_dvd_right m n)]
    exact Finset.filter_congr fun a ha ↦ by simp [Nat.dvd_gcd_iff, Nat.dvd_of_mem_divisors ha]
  rw [hs]
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  have ha' := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors ha)
  rw [Nat.div_mul_div_comm ha'.2 ha'.1, ← sq, mul_comm n m]

/-- In a sum over common divisors of `m` and a prime `p`, the index `m * p / d ^ 2`
is `m * p` for `d = 1` and `m / p` for the additional term when `p ∣ m`. -/
theorem Prime.sum_divisors_gcd {A : Type*} [AddCommMonoid A] {p : ℕ} (hp : p.Prime)
    (m : ℕ) (f : ℕ → ℕ → A) :
    ∑ d ∈ (m.gcd p).divisors, f d (m * p / d ^ 2) =
      f 1 (m * p) + if p ∣ m then f p (m / p) else 0 := by
  rw [← Nat.divisors_filter_dvd_of_dvd hp.ne_zero (Nat.gcd_dvd_right m p),
    Finset.sum_filter, hp.sum_divisors, add_comm]
  simp [Nat.dvd_gcd_iff, sq, Nat.mul_div_mul_right _ _ hp.pos]

/-- On the factor pairs with increasing factors, dividing the value at the larger factor by that
at the smaller factor gives the full divisor product divided by the product at the minimum
factor. -/
@[to_additive /-- On the factor pairs with increasing factors, subtracting the value at the
smaller factor from that at the larger factor is the full divisor sum minus the sum at the
minimum factor. -/]
theorem prod_divisorsAntidiagonal_filter_div {G : Type*} [CommGroup G] (n : ℕ) (f : ℕ → G) :
    (∏ p ∈ n.divisorsAntidiagonal with p.1 < p.2, (f p.2 / f p.1)) =
      (∏ d ∈ n.divisors, f d) / ∏ p ∈ n.divisorsAntidiagonal, f (min p.1 p.2) := by
  rw [← prod_divisorsAntidiagonal' (fun _ d ↦ f d), ← Finset.prod_div_distrib,
    Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  by_cases h : p.1 < p.2
  · simp [h, min_eq_left h.le]
  · simp [h, min_eq_right (by omega : p.2 ≤ p.1)]

/-- A factor pair with strictly increasing factors is determined by its sum. -/
theorem injOn_add_divisorsAntidiagonal_filter_lt (n : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + p.2)
      ↑(n.divisorsAntidiagonal.filter (fun p ↦ p.1 < p.2)) := by
  intro p hp q hq hsum
  obtain ⟨hp, hplt⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hqlt⟩ := Finset.mem_filter.mp hq
  dsimp only at hsum
  have hmul : (p.1 : ℤ) * p.2 = (q.1 : ℤ) * q.2 := by
    exact_mod_cast (mem_divisorsAntidiagonal.mp hp).1.trans
      (mem_divisorsAntidiagonal.mp hq).1.symm
  have hprod : ((p.1 : ℤ) - q.1) * ((p.1 : ℤ) - q.2) = 0 := by nlinarith
  rcases _root_.mul_eq_zero.mp hprod with h | h
  · exact Prod.ext (by omega) (by omega)
  · omega

/-- The factor pairs of a prime power `p ^ k` are the pairs `(p ^ i, p ^ j)` with `i + j = k`. -/
theorem divisorsAntidiagonal_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    letI ι : ℕ ↪ ℕ := ⟨(p ^ ·), Nat.pow_right_injective hp.one_lt⟩
    (p ^ k).divisorsAntidiagonal = (Finset.antidiagonal k).map (.prodMap ι ι) := by
  refine Finset.Subset.antisymm (fun ⟨a, b⟩ hab ↦ ?_)
    (Nat.antidiagonal_map_subset_divisorsAntidiagonal_pow hp.one_lt k)
  obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro b hmul)
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left (p ^ i) hmul)
  rw [← pow_add] at hmul
  exact Finset.mem_map.mpr ⟨(i, j),
    Finset.mem_antidiagonal.mpr (Nat.pow_right_injective hp.one_lt hmul), rfl⟩

/-- The divisors of `n` are positive. -/
theorem coe_divisors_subset_setOf_pos (n : ℕ) : (n.divisors : Set ℕ) ⊆ {d | 0 < d} :=
  fun _ hd ↦ pos_of_mem_divisors hd

/-- For `N ≠ 0`, `m (k + 1) = N` exactly when `m` divides `N` and `k = N / m - 1`. -/
theorem mul_add_one_eq_iff {m k N : ℕ} (hN : N ≠ 0) :
    m * (k + 1) = N ↔ m ∣ N ∧ k = N / m - 1 := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul hN)), Nat.add_sub_cancel]
    exact ⟨dvd_mul_right _ _, rfl⟩
  · rintro ⟨⟨c, rfl⟩, rfl⟩
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul hN)),
      Nat.sub_add_cancel (Nat.pos_of_ne_zero (right_ne_zero_of_mul hN))]

/-- A proper divisor of `n` is at most `n / 2`. -/
theorem le_div_two_of_mem_properDivisors {n d : ℕ} (hd : d ∈ n.properDivisors) :
    d ≤ n / 2 := by
  obtain ⟨k, hk, rfl⟩ :=
    (mem_properDivisors_iff_exists (Nat.ne_zero_of_lt (one_lt_of_mem_properDivisors hd))).mp hd
  exact (Nat.le_div_iff_mul_le two_pos).mpr (Nat.mul_le_mul_left d hk)

open Finset in
/-- The number of divisors is submultiplicative: `τ(a b) ≤ τ(a) τ(b)` for all `a` and `b`, coprime
or not. For coprime arguments this is Mathlib's equality `Nat.Coprime.card_divisors_mul`. -/
theorem card_divisors_mul_le (a b : ℕ) : #(a * b).divisors ≤ #a.divisors * #b.divisors := by
  -- Every divisor of `a b` is a product of a divisor of `a` and a divisor of `b`.
  rw [Nat.divisors_mul]
  exact card_mul_le

open Finset in
/-- A natural number `n` has at most `2 * Nat.sqrt n` divisors: every divisor `d` of `n` with
`d > √n` is `n / e` for the divisor `e = n / d ≤ √n`. -/
theorem card_divisors_le_two_mul_sqrt (n : ℕ) : #n.divisors ≤ 2 * n.sqrt := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  set A := {d ∈ n.divisors | d ≤ n.sqrt}
  have hA : #A ≤ n.sqrt := by
    refine (card_le_card fun d hd ↦ ?_).trans (card_Icc 1 n.sqrt).le
    obtain ⟨hd, hle⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨pos_of_mem_divisors hd, hle⟩
  have hsub : n.divisors ⊆ A ∪ A.image (n / ·) := by
    intro d hd
    by_cases hle : d ≤ n.sqrt
    · exact mem_union_left _ (mem_filter.mpr ⟨hd, hle⟩)
    have hdvd := dvd_of_mem_divisors hd
    refine mem_union_right _ (mem_image.mpr ⟨n / d, mem_filter.mpr
      ⟨mem_divisors.mpr ⟨div_dvd_of_dvd hdvd, hn⟩, ?_⟩, Nat.div_div_self hdvd hn⟩)
    rw [Nat.le_sqrt] at hle ⊢
    have hmul : n / d * d = n := Nat.div_mul_cancel hdvd
    nlinarith
  calc #n.divisors ≤ #A + #(A.image (n / ·)) := (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ 2 * n.sqrt := by linarith [card_image_le (s := A) (f := (n / ·))]

/-- If `f d ≤ q ^ d` for every proper divisor `d` of `n` and `q ^ n ≤ ∑_{d ∣ n} f d + 1`, then
`q ^ n - 2 q ^ (n / 2) ≤ f n` in `ℤ` (integer subtraction), with `n / 2` the natural-number
quotient: the proper divisors are
at most `n / 2`, and `1 + ∑_{d < n / 2} q ^ d + q ^ (n / 2) ≤ 2 q ^ (n / 2)` for `q ≥ 2`. -/
theorem pow_sub_two_mul_pow_div_two_le_of_le_sum_divisors {f : ℕ → ℕ} {q n : ℕ}
    (hle : ∀ d ∈ n.properDivisors, f d ≤ q ^ d) (hge : q ^ n ≤ ∑ d ∈ n.divisors, f d + 1) :
    (q ^ n - 2 * q ^ (n / 2) : ℤ) ≤ f n := by
  suffices q ^ n < f n + 2 * q ^ (n / 2) + 1 by
    zify at this
    linarith
  rcases Nat.lt_or_ge q 2 with hq | hq
  · have := pow_le_pow_of_le_one (Nat.zero_le q) (by omega) (Nat.div_le_self n 2)
    omega
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- `0` and the proper divisors lie in `range (n / 2 + 1)`.
  have hsub : insert 0 n.properDivisors ⊆ Finset.range (n / 2 + 1) := Finset.insert_subset
    (Finset.mem_range.mpr (Nat.succ_pos _))
    fun d hd ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (le_div_two_of_mem_properDivisors hd))
  have hprop : 1 + ∑ d ∈ n.properDivisors, f d ≤ ∑ d ∈ Finset.range (n / 2 + 1), q ^ d := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_insert fun h0 ↦ (Nat.pos_of_mem_properDivisors h0).ne' rfl, pow_zero]
    exact Nat.add_le_add_left (Finset.sum_le_sum hle) 1
  have hgeom := Nat.geomSum_lt hq (s := Finset.range (n / 2)) fun k hk ↦ Finset.mem_range.mp hk
  rw [Finset.sum_range_succ] at hprop
  rw [← cons_self_properDivisors hn, Finset.sum_cons] at hge
  omega

end Nat

namespace Int

variable {n : ℤ}

/-- The pairs of `n.toNat.divisorsAntidiagonal` are exactly the pairs of positive integers with
product `n`. -/
@[simp high]
theorem mem_divisorsAntidiagonal_toNat {p : ℕ × ℕ} :
    p ∈ n.toNat.divisorsAntidiagonal ↔ 0 < (p.1 : ℤ) ∧ 0 < (p.2 : ℤ) ∧ (p.1 : ℤ) * p.2 = n := by
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
    obtain ⟨h, h0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    refine ⟨by omega, by omega, ?_⟩
    rw [← Nat.cast_mul, h]
    omega
  · rintro ⟨h1, h2, h⟩
    have hn : 0 < n := h ▸ mul_pos h1 h2
    refine Nat.mem_divisorsAntidiagonal.mpr ⟨?_, by omega⟩
    exact_mod_cast h.trans (Int.toNat_of_nonneg hn.le).symm

/-- A factorisation `n = u v` into positive integers is the pair `(u.toNat, v.toNat)` of
`n.toNat.divisorsAntidiagonal`. -/
theorem prodMk_toNat_mem_divisorsAntidiagonal_toNat {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (h : u * v = n) : (u.toNat, v.toNat) ∈ n.toNat.divisorsAntidiagonal := by
  rw [mem_divisorsAntidiagonal_toNat, Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg hv.le]
  exact ⟨hu, hv, h⟩

/-- At positive discriminant and determinant, a square discriminant is equivalent to a
positive factorisation with increasing factors and sum equal to the absolute trace. -/
theorem isSquare_sq_sub_four_mul_iff_exists_mem_divisorsAntidiagonal
    (n : ℕ) (hn : 0 < n) (t : ℤ) (hD : 4 * (n : ℤ) < t ^ 2) :
    IsSquare (t ^ 2 - 4 * (n : ℤ)) ↔
      ∃ p ∈ n.divisorsAntidiagonal, p.1 < p.2 ∧ |t| = (p.1 : ℤ) + p.2 := by
  constructor
  · rintro ⟨u, hu⟩
    have hu' : t ^ 2 - 4 * (n : ℤ) = |u| ^ 2 := by nlinarith [sq_abs u]
    -- The trace and the square root have the same parity, so both roots are integral.
    have hpar : (|t| - |u|) % 2 = 0 := by
      have he : Even (|t| ^ 2 - |u| ^ 2) := ⟨2 * n, by nlinarith [sq_abs t]⟩
      have heq : Even |t| ↔ Even |u| := by
        simpa only [Int.even_pow' (by decide : (2 : ℕ) ≠ 0)] using Int.even_sub.mp he
      exact Int.even_iff.mp (Int.even_sub.mpr heq)
    let a := (|t| - |u|) / 2
    let d := (|t| + |u|) / 2
    have hprod : (|t| - |u|) * (|t| + |u|) = 4 * n := by nlinarith [sq_abs t]
    have htu : |u| < |t| := by nlinarith [abs_nonneg t, abs_nonneg u, sq_abs t]
    have hu0 : 0 < |u| := by nlinarith [abs_nonneg u]
    have ha : 0 < a := by dsimp [a]; omega
    have had : a < d := by dsimp [a, d]; omega
    have hadd : a + d = |t| := by dsimp [a, d]; omega
    have hmul : a * d = n := by
      have ha2 : 2 * a = |t| - |u| := by dsimp [a]; omega
      have hd2 : 2 * d = |t| + |u| := by dsimp [d]; omega
      nlinarith [hd2]
    refine ⟨(a.toNat, d.toNat), ?_, by omega, by omega⟩
    simpa only [Int.toNat_natCast] using
      prodMk_toNat_mem_divisorsAntidiagonal_toNat ha (by omega) hmul
  · rintro ⟨p, hp, _, ht⟩
    have hm : (p.1 : ℤ) * p.2 = n := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
    refine ⟨(p.2 : ℤ) - p.1, ?_⟩
    nlinarith [sq_abs t]

open Finset in
/-- An integer has twice as many integer divisors as its absolute value has natural divisors,
one of each sign. -/
theorem card_divisors (z : ℤ) : #z.divisors = 2 * #z.natAbs.divisors := by
  rw [Int.divisors, card_disjUnion, card_map, card_map, two_mul]

end Int

namespace TauCeti

open Finset

variable {N : ℕ} [NeZero N]

/-- Divisors greater than one correspond to positive divisors other than the unit divisor. -/
def nontrivialDivisorEquiv :
    {d : ℕ // 1 < d ∧ d ∣ N} ≃
      {d : N.divisors // d ≠ ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne N)⟩} where
  toFun d := ⟨⟨d.val, Nat.mem_divisors.mpr ⟨d.property.2, NeZero.ne N⟩⟩,
    fun h ↦ by have := congrArg Subtype.val h; simp at this; omega⟩
  invFun d := ⟨d.val.val, by
    have hdpos := Nat.pos_of_mem_divisors d.val.property
    have hdne : d.val.val ≠ 1 := fun h ↦ d.property (Subtype.ext h)
    exact ⟨by omega, Nat.dvd_of_mem_divisors d.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The divisor equivalence preserves the underlying natural number. -/
@[simp]
theorem nontrivialDivisorEquiv_apply_val (d : {d : ℕ // 1 < d ∧ d ∣ N}) :
    (nontrivialDivisorEquiv d).val.val = d.val := by rfl

/-- The inverse divisor equivalence preserves the underlying natural number. -/
@[simp]
theorem nontrivialDivisorEquiv_symm_apply_val
    (d : {d : N.divisors // d ≠ ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne N)⟩}) :
    (nontrivialDivisorEquiv.symm d).val = d.val.val := by rfl

/-- For `N ≠ 0`, positive integers dividing `N` correspond to `N.divisors`. -/
def pnatDvdEquivDivisors (N : ℕ) [NeZero N] : {M : ℕ+ // (M : ℕ) ∣ N} ≃ N.divisors where
  toFun M := ⟨M.val, Nat.mem_divisors.mpr ⟨M.property, NeZero.ne N⟩⟩
  invFun M := ⟨⟨M.val, Nat.pos_of_mem_divisors M.property⟩, Nat.dvd_of_mem_divisors M.property⟩
  left_inv _ := Subtype.ext (PNat.eq rfl)
  right_inv _ := Subtype.ext rfl

/-- `pnatDvdEquivDivisors` preserves the underlying natural number. -/
@[simp]
theorem coe_pnatDvdEquivDivisors_apply (M : {M : ℕ+ // (M : ℕ) ∣ N}) :
    ((pnatDvdEquivDivisors N M : N.divisors) : ℕ) = M.val :=
  (rfl)

/-- `(pnatDvdEquivDivisors N).symm` preserves the underlying natural number. -/
@[simp]
theorem coe_pnatDvdEquivDivisors_symm_apply (M : N.divisors) :
    (((pnatDvdEquivDivisors N).symm M).val : ℕ) = M :=
  (rfl)

/-- For `N ≠ 0`, the subtype of positive divisors of `N` is finite. -/
instance instFintypePNatDvd (N : ℕ) [NeZero N] : Fintype {M : ℕ+ // (M : ℕ) ∣ N} :=
  Fintype.ofEquiv N.divisors (pnatDvdEquivDivisors N).symm

/-- For `N ≠ 0`, pairs `(M, d)` of positive integers with `d * M ∣ N` correspond to a positive
divisor `M` of `N` together with a divisor `d` of `N / M`. -/
def pnatMulDvdEquivSigma (N : ℕ) [NeZero N] :
    {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N} ≃
      Σ M : {M : ℕ+ // (M : ℕ) ∣ N}, (N / M.val).divisors where
  toFun p :=
    have hMN : (p.val.1 : ℕ) ∣ N := dvd_of_mul_left_dvd p.property
    ⟨⟨p.val.1, hMN⟩, ⟨p.val.2, Nat.mem_divisors.mpr
      ⟨(Nat.dvd_div_iff_mul_dvd hMN).mpr (mul_comm (p.val.2 : ℕ) p.val.1 ▸ p.property),
        Nat.div_ne_zero_iff.mpr ⟨p.val.1.ne_zero, Nat.le_of_dvd (NeZero.pos N) hMN⟩⟩⟩⟩
  invFun x := ⟨(x.1.val, ⟨x.2.val, Nat.pos_of_mem_divisors x.2.property⟩),
    mul_comm (x.1.val : ℕ) x.2.val ▸
      (Nat.dvd_div_iff_mul_dvd x.1.property).mp (Nat.dvd_of_mem_divisors x.2.property)⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (PNat.eq rfl))
  right_inv x := by obtain ⟨_, ⟨_, _⟩⟩ := x; rfl

/-- The first component of `pnatMulDvdEquivSigma` preserves the positive divisor `M`. -/
@[simp]
theorem fst_val_pnatMulDvdEquivSigma_apply (p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N}) :
    (pnatMulDvdEquivSigma N p).1.val = p.val.1 :=
  (rfl)

/-- The second component of `pnatMulDvdEquivSigma` preserves the underlying natural number `d`. -/
@[simp]
theorem coe_snd_pnatMulDvdEquivSigma_apply (p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N}) :
    ((pnatMulDvdEquivSigma N p).2 : ℕ) = p.val.2 :=
  (rfl)

/-- The first factor of `(pnatMulDvdEquivSigma N).symm` is `x.1.1`. -/
@[simp]
theorem fst_val_pnatMulDvdEquivSigma_symm_apply
    (x : Σ M : {M : ℕ+ // (M : ℕ) ∣ N}, (N / M.val).divisors) :
    ((pnatMulDvdEquivSigma N).symm x).val.1 = x.1.val :=
  (rfl)

/-- The second factor of `(pnatMulDvdEquivSigma N).symm` has underlying natural number `x.2`. -/
@[simp]
theorem coe_snd_val_pnatMulDvdEquivSigma_symm_apply
    (x : Σ M : {M : ℕ+ // (M : ℕ) ∣ N}, (N / M.val).divisors) :
    (((pnatMulDvdEquivSigma N).symm x).val.2 : ℕ) = x.2 :=
  (rfl)

/-- For `N ≠ 0`, the subtype of positive divisor pairs `(M, d)` with `d * M ∣ N` is finite. -/
instance instFintypePNatMulDvd (N : ℕ) [NeZero N] :
    Fintype {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N} :=
  Fintype.ofEquiv _ (pnatMulDvdEquivSigma N).symm

/-- Multiplying a function of `M` over positive integer pairs `(M, d)` with `d * M ∣ N` raises
the factor at each positive divisor `M ∣ N` to the power `#(N / M).divisors`. -/
@[to_additive sum_pnatMulDvd_eq_sum_card_divisors_smul /-- Summing a function of `M` over
positive integer pairs `(M, d)` with `d * M ∣ N` weights each positive divisor `M ∣ N` by
`#(N / M).divisors`. -/]
theorem prod_pnatMulDvd_eq_prod_pow_card_divisors {A : Type*} [CommMonoid A] (F : ℕ+ → A) :
    (∏ p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N}, F p.val.1) =
      ∏ M : {M : ℕ+ // (M : ℕ) ∣ N}, F M.val ^ #(N / M.val).divisors := by
  rw [← (pnatMulDvdEquivSigma N).symm.prod_comp, Fintype.prod_sigma]
  simp

/-- For `N ≠ 0` and a decidable predicate `P`, the subtype of positive divisor pairs `(M, d)` with
`d * M ∣ N` and `P (M, d)` is finite. -/
instance instFintypePNatMulDvdAnd (N : ℕ) [NeZero N] (P : ℕ+ × ℕ+ → Prop) [DecidablePred P] :
    Fintype {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N ∧ P p} :=
  Fintype.ofEquiv {p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N} // P p.val}
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : ℕ+ × ℕ+ ↦ (p.2 : ℕ) * p.1 ∣ N) P)

/-- For `N ≠ 0` and `P : ℕ+ → Prop`, pairs `(M, d)` of positive integers with `d * M ∣ N` and
`P M` correspond to a positive divisor `M` of `N` satisfying `P M` together with a divisor `d` of
`N / M`. -/
def pnatMulDvdAndEquivSigma (N : ℕ) [NeZero N] (P : ℕ+ → Prop) :
    {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N ∧ P p.1} ≃
      Σ M : {M : {M : ℕ+ // (M : ℕ) ∣ N} // P M.val}, (N / M.val.val).divisors :=
  (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : ℕ+ × ℕ+ ↦ (p.2 : ℕ) * p.1 ∣ N) (fun p ↦ P p.1)).symm.trans <|
    ((pnatMulDvdEquivSigma N).subtypeEquiv (q := fun x ↦ P x.1.val) fun _ ↦ by simp).trans <|
      Equiv.subtypeSigmaEquiv (fun M : {M : ℕ+ // (M : ℕ) ∣ N} ↦ ↥(N / M.val).divisors)
        (fun M ↦ P M.val)

/-- `pnatMulDvdAndEquivSigma` preserves the positive divisor `M`. -/
@[simp]
theorem fst_val_pnatMulDvdAndEquivSigma_apply {P : ℕ+ → Prop}
    (p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N ∧ P p.1}) :
    (pnatMulDvdAndEquivSigma N P p).1.val.val = p.val.1 :=
  (rfl)

/-- The second component of `pnatMulDvdAndEquivSigma` preserves the underlying natural number
`d`. -/
@[simp]
theorem coe_snd_pnatMulDvdAndEquivSigma_apply {P : ℕ+ → Prop}
    (p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N ∧ P p.1}) :
    ((pnatMulDvdAndEquivSigma N P p).2 : ℕ) = p.val.2 :=
  (rfl)

/-- The first factor of `(pnatMulDvdAndEquivSigma N P).symm` is `x.1.1.1`. -/
@[simp]
theorem fst_val_pnatMulDvdAndEquivSigma_symm_apply {P : ℕ+ → Prop}
    (x : Σ M : {M : {M : ℕ+ // (M : ℕ) ∣ N} // P M.val}, (N / M.val.val).divisors) :
    ((pnatMulDvdAndEquivSigma N P).symm x).val.1 = x.1.val.val :=
  (rfl)

/-- The second factor of `(pnatMulDvdAndEquivSigma N P).symm` has underlying natural number
`x.2`. -/
@[simp]
theorem coe_snd_val_pnatMulDvdAndEquivSigma_symm_apply {P : ℕ+ → Prop}
    (x : Σ M : {M : {M : ℕ+ // (M : ℕ) ∣ N} // P M.val}, (N / M.val.val).divisors) :
    (((pnatMulDvdAndEquivSigma N P).symm x).val.2 : ℕ) = x.2 :=
  (rfl)

/-- Multiplying a function of `(M, hM)` over positive integer pairs `(M, d)` with `d * M ∣ N` and
`P M` gives the `dite` product over positive divisors `M ∣ N` of the factors raised to the power
`#(N / M).divisors`. -/
@[to_additive sum_pnatMulDvdAnd_eq_sum_dite_card_divisors_smul /-- Summing a function of
`(M, hM)` over positive integer pairs `(M, d)` with `d * M ∣ N` and `P M` gives the `dite` sum over
positive divisors `M ∣ N` weighted by `#(N / M).divisors`. -/]
theorem prod_pnatMulDvdAnd_eq_prod_dite_pow_card_divisors {A : Type*} [CommMonoid A]
    (P : ℕ+ → Prop) [DecidablePred P] (F : ∀ M : ℕ+, P M → A) :
    (∏ p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N ∧ P p.1}, F p.val.1 p.property.2) =
      ∏ M : {M : ℕ+ // (M : ℕ) ∣ N},
        if h : P M.val then F M.val h ^ #(N / M.val).divisors else 1 := by
  -- Extend `F` by `1` off `P`, so that the unrestricted product formula applies.
  have hG := prod_pnatMulDvd_eq_prod_pow_card_divisors (N := N)
    fun M ↦ if h : P M then F M h else 1
  rw [Finset.prod_dite, Finset.prod_const_one, mul_one] at hG
  refine Eq.trans ?_ (hG.trans (Finset.prod_congr rfl fun M _ ↦ ?_))
  · -- Reindex the conjunction subtype as the subtype of the filtered universe; these
    -- equivalences keep the underlying pair, so corresponding factors agree by `rfl`.
    exact Fintype.prod_equiv ((Equiv.subtypeSubtypeEquivSubtypeInter _
      fun p : ℕ+ × ℕ+ ↦ P p.1).symm.trans (Equiv.subtypeEquivRight fun _ ↦ by simp)) _ _
        fun _ ↦ rfl
  · simp only [dite_pow, one_pow]

end TauCeti

namespace Nat

open Finset

/-- For radical `P`, the divisors of `d ^ M` divisible by `d` are disjoint as `d` ranges
through the divisors of `P`. This is the prime-support partition used by the Selberg sieve. -/
theorem pairwiseDisjoint_divisors_pow_filter_dvd {P : ℕ} (hP : IsRadical P) (M : ℕ) :
    (P.divisors : Set ℕ).PairwiseDisjoint
      (fun d ↦ (d ^ M).divisors.filter (d ∣ ·)) := by
  intro i hi j hj hij
  have hPsq := IsRadical.squarefree (Nat.ne_zero_of_mem_divisors hi) hP
  apply Finset.disjoint_left.mpr
  intro m hmi hmj
  obtain ⟨hmi, him⟩ := mem_filter.mp hmi
  obtain ⟨hmj, hjm⟩ := mem_filter.mp hmj
  have hij' : i ∣ j := (hPsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hi)).isRadical
    M j (him.trans (Nat.dvd_of_mem_divisors hmj))
  have hji' : j ∣ i := (hPsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hj)).isRadical
    M i (hjm.trans (Nat.dvd_of_mem_divisors hmi))
  exact hij (Nat.dvd_antisymm hij' hji')

/-- Regrouping a product over the divisors of `1, …, N` by divisor: each `d ≤ N` divides exactly
`N / d` of the integers `1, …, N`, so it contributes `f d ^ (N / d)`. -/
@[to_additive /-- Regrouping a sum over the divisors of `1, …, N` by divisor: each `d ≤ N`
divides exactly `N / d` of the integers `1, …, N`, so it contributes `(N / d) • f d`. -/]
theorem prod_Ioc_prod_divisors {M : Type*} [CommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∏ i ∈ Ioc 0 N, ∏ d ∈ i.divisors, f d = ∏ d ∈ Ioc 0 N, f d ^ (N / d) := by
  rw [prod_comm' (t' := Ioc 0 N) (s' := fun d ↦ {i ∈ Ioc 0 N | d ∣ i})]
  · simp [Nat.Ioc_filter_dvd_card_eq_div]
  · intro i d
    simp only [mem_Ioc, mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨hi, hiN⟩, hdi, -⟩
      exact ⟨⟨⟨hi, hiN⟩, hdi⟩, Nat.pos_of_dvd_of_pos hdi hi, (Nat.le_of_dvd hi hdi).trans hiN⟩
    · rintro ⟨⟨⟨hi, hiN⟩, hdi⟩, -⟩
      exact ⟨⟨hi, hiN⟩, hdi, hi.ne'⟩

/-- For coprime `m` and `n`, the divisors `d` of `m * n` with `d ^ k ∣ m * n` are the products
`a * b` of divisors `a` of `m` with `a ^ k ∣ m` and `b` of `n` with `b ^ k ∣ n`. -/
theorem Coprime.divisors_filter_pow_dvd_mul {m n : ℕ} (hmn : m.Coprime n) (k : ℕ) :
    {d ∈ (m * n).divisors | d ^ k ∣ m * n} =
      ({a ∈ m.divisors | a ^ k ∣ m} ×ˢ {b ∈ n.divisors | b ^ k ∣ n}).image
        fun p ↦ p.1 * p.2 := by
  ext d
  simp only [mem_filter, mem_image, mem_product, mem_divisors, Prod.exists]
  constructor
  · rintro ⟨⟨hd, hmn0⟩, hdk⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    rw [mul_pow] at hdk
    refine ⟨a, b, ⟨⟨⟨ha, left_ne_zero_of_mul hmn0⟩, ?_⟩, ⟨hb, right_ne_zero_of_mul hmn0⟩, ?_⟩, rfl⟩
    · exact ((hmn.coprime_dvd_left ha).pow_left k).dvd_of_dvd_mul_right (dvd_of_mul_right_dvd hdk)
    · exact ((hmn.symm.coprime_dvd_left hb).pow_left k).dvd_of_dvd_mul_left
        (dvd_of_mul_left_dvd hdk)
  · rintro ⟨a, b, ⟨⟨⟨ha, hm⟩, hak⟩, ⟨hb, hn⟩, hbk⟩, rfl⟩
    exact ⟨⟨mul_dvd_mul ha hb, mul_ne_zero hm hn⟩, mul_pow a b k ▸ mul_dvd_mul hak hbk⟩

/-- **A divisor sum splits along a coprime factorization.** For coprime `m` and `n`, if each
summand `f (d * e)`, for `d ∣ m` and `e ∣ n`, factors as `g d * h e`, then the sum of `f` over the
divisors of `m * n` is the product of the sums of `g` over the divisors of `m` and of `h` over the
divisors of `n`. -/
theorem Coprime.sum_divisors_mul_eq_mul {R : Type*} [NonUnitalNonAssocSemiring R] {m n : ℕ}
    (hmn : m.Coprime n) {f g h : ℕ → R}
    (hfgh : ∀ d ∈ m.divisors, ∀ e ∈ n.divisors, f (d * e) = g d * h e) :
    ∑ d ∈ (m * n).divisors, f d = (∑ d ∈ m.divisors, g d) * ∑ e ∈ n.divisors, h e := by
  rw [hmn.sum_divisors_mul_eq_sum_sum, sum_mul_sum]
  exact sum_congr rfl fun d hd ↦ sum_congr rfl fun e he ↦ hfgh d hd e he

end Nat
