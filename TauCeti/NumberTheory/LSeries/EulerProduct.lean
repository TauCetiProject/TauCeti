/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.Topology.Algebra.InfiniteSum.LinearRecurrence
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Prime.Int
import TauCeti.NumberTheory.LSeries.Term

/-!
# Euler products with quadratic local factors

Let `a : ℕ → ℂ` be multiplicative on coprime arguments with `a 1 = 1`, and suppose that along the
powers of every prime `p` its values obey the second-order recurrence

`a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c p * a (p ^ r)`.

Wherever the L-series of `a` converges absolutely, it is then the Euler product

`L(a, s) = ∏_p (1 - a p * p ^ (-s) + c p * p ^ (-2 s))⁻¹`.

At each prime, the quadratic factor times the sum of the prime-power terms is `1`. Thus each
factor is nonzero, and its inverse is the local contribution to the Euler product.

This is the shape of the L-function of a normalized Hecke eigenform, where `c p = χ(p) p^(k-1)`
(Diamond–Shurman, Theorem 5.9.2), and it covers the completely multiplicative case `c = 0`.

Where the L-series converges absolutely and no local factor vanishes, `L(a, s) ≠ 0`: the Euler
product is then an absolutely convergent product of nonzero factors. Under the recurrence the
local factors never vanish, so the L-series is nonzero throughout its region of absolute
convergence.

## Main results

* `TauCeti.LSeries.localFactor_mul_tsum_term_prime_pow_eq_one_of_recurrence`: the factor
  identity.
* `TauCeti.LSeries.tsum_term_prime_pow_eq_inv_of_recurrence`: the prime-power sum is the
  inverse factor.
* `TauCeti.LSeries.localFactor_ne_zero_of_recurrence`: each quadratic factor is nonzero.
* `TauCeti.LSeries.LSeries_eulerProduct_hasProd_of_recurrence`: the Euler product, as a
  `HasProd`.
* `TauCeti.LSeries.LSeries_eulerProduct_tprod_of_recurrence`: the same, as an equality with
  `∏'`.
* `TauCeti.LSeries.LSeries_eulerProduct_of_recurrence`: the same, as convergence of the finite
  partial products over `Nat.primesBelow n`.
* `TauCeti.LSeries.LSeries_ne_zero_of_tsum_term_prime_pow_ne_zero`: for a multiplicative `a` with
  absolutely convergent L-series, `L(a, s) ≠ 0` as soon as no local factor vanishes.
* `TauCeti.LSeries.LSeries_ne_zero_of_recurrence`: under the recurrence, `L(a, s) ≠ 0` wherever
  the L-series converges absolutely.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  §5.9.
-/

public section

open LSeries Nat Filter Topology

namespace TauCeti.LSeries

variable {a c : ℕ → ℂ} {s : ℂ}

/-- An L-series term at a power of a nonzero index, written as a coefficient times a power of
the index's Dirichlet weight. -/
theorem term_pow (p : ℕ) (hp : p ≠ 0) (e : ℕ) :
    term a s (p ^ e) = a (p ^ e) * ((p : ℂ) ^ (-s)) ^ e := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  · rw [term_apply_pow a s he p, term_of_ne_zero hp, Complex.cpow_nat_mul, Complex.cpow_neg,
      inv_pow, div_eq_mul_inv]

/-- The quadratic factor times the sum over powers of a prime is `1` whenever the
prime-power coefficients satisfy the second-order recurrence. -/
theorem localFactor_mul_tsum_term_prime_pow_eq_one_of_recurrence (h₁ : a 1 = 1) (p : Primes)
    (hrec : ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c p * a (p ^ r))
    (hs : Summable (fun e : ℕ ↦ term a s (p ^ e))) :
    (1 - a p * (p : ℂ) ^ (-s) + c p * (p : ℂ) ^ (-2 * s)) *
      (∑' e : ℕ, term a s (p ^ e)) = 1 := by
  have hterm (e : ℕ) := term_pow (a := a) (s := s) p p.prop.ne_zero e
  have key := hs.hasSum
    |>.one_sub_add_mul_eq_of_linearRec₂ (D := a p * (p : ℂ) ^ (-s))
      (S := c p * ((p : ℂ) ^ (-s)) ^ 2) fun r ↦ by
        simp only [hterm, hrec r]; ring
  rw [hterm 0, hterm 1] at key
  -- Convert the exponent to a natural multiple before applying `Complex.cpow_nat_mul`.
  have hexponent : -2 * s = (2 : ℕ) * -s := by push_cast; ring
  rw [hexponent, Complex.cpow_nat_mul]
  exact key.trans (by simp [h₁])

/-- The sum over powers of a prime is the inverse quadratic Euler factor. -/
theorem tsum_term_prime_pow_eq_inv_of_recurrence (h₁ : a 1 = 1) (p : Primes)
    (hrec : ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c p * a (p ^ r))
    (hs : Summable (fun e : ℕ ↦ term a s (p ^ e))) :
    ∑' e : ℕ, term a s (p ^ e) =
      (1 - a p * (p : ℂ) ^ (-s) + c p * (p : ℂ) ^ (-2 * s))⁻¹ :=
  eq_inv_of_mul_eq_one_right
    (localFactor_mul_tsum_term_prime_pow_eq_one_of_recurrence h₁ p hrec hs)

/-- Each quadratic Euler factor is nonzero when its prime-power series converges. -/
theorem localFactor_ne_zero_of_recurrence (h₁ : a 1 = 1) (p : Primes)
    (hrec : ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c p * a (p ^ r))
    (hs : Summable (fun e : ℕ ↦ term a s (p ^ e))) :
    1 - a p * (p : ℂ) ^ (-s) + c p * (p : ℂ) ^ (-2 * s) ≠ 0 :=
  left_ne_zero_of_mul_eq_one
    (localFactor_mul_tsum_term_prime_pow_eq_one_of_recurrence h₁ p hrec hs)

/-- The L-series terms of a coefficient sequence multiplicative on nonzero coprime arguments
are themselves multiplicative on coprime arguments. -/
theorem term_mul_of_coprime
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → a (m * n) = a m * a n)
    {m n : ℕ} (hmn : m.Coprime n) : term a s (m * n) = term a s m * term a s n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [term_of_ne_zero (mul_ne_zero hm hn), term_of_ne_zero hm, term_of_ne_zero hn,
    hmul hm hn hmn,
    cast_mul, Complex.natCast_mul_cpow, mul_div_mul_comm]

/-- **The Euler product with quadratic local factors.** Let `a : ℕ → ℂ` satisfy `a 1 = 1`, be
multiplicative on nonzero coprime arguments, and obey the recurrence
`a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c p * a (p ^ r)` along the powers of every prime `p`.
Where its L-series converges absolutely,

`∏_p (1 - a p * p ^ (-s) + c p * p ^ (-2 s))⁻¹ = L(a, s)`. -/
theorem LSeries_eulerProduct_hasProd_of_recurrence (h₁ : a 1 = 1)
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → a (m * n) = a m * a n)
    (hrec : ∀ p : ℕ, p.Prime → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c p * a (p ^ r))
    (hs : LSeriesSummable a s) :
    HasProd (fun p : Primes ↦ (1 - a p * (p : ℂ) ^ (-s) + c p * (p : ℂ) ^ (-2 * s))⁻¹)
      (LSeries a s) := by
  have hlocal (p : Primes) : ∑' e : ℕ, term a s (p ^ e) =
      (1 - a p * (p : ℂ) ^ (-s) + c p * (p : ℂ) ^ (-2 * s))⁻¹ := by
    exact tsum_term_prime_pow_eq_inv_of_recurrence h₁ p (hrec p p.prop)
      (hs.comp_injective (Nat.pow_right_injective p.prop.two_le))
  have H := EulerProduct.eulerProduct_hasProd (by simp [h₁])
    (term_mul_of_coprime hmul) hs.norm (term_zero a s)
  rwa [funext hlocal] at H

/-- **The Euler product with quadratic local factors**, as an equality with `∏'`: under the
hypotheses of `TauCeti.LSeries.LSeries_eulerProduct_hasProd_of_recurrence`,
`∏' p, (1 - a p * p ^ (-s) + c p * p ^ (-2 s))⁻¹ = L(a, s)`. -/
theorem LSeries_eulerProduct_tprod_of_recurrence (h₁ : a 1 = 1)
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → a (m * n) = a m * a n)
    (hrec : ∀ p : ℕ, p.Prime → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c p * a (p ^ r))
    (hs : LSeriesSummable a s) :
    ∏' p : Primes, (1 - a p * (p : ℂ) ^ (-s) + c p * (p : ℂ) ^ (-2 * s))⁻¹ = LSeries a s :=
  (LSeries_eulerProduct_hasProd_of_recurrence h₁ hmul hrec hs).tprod_eq

/-- **The Euler product with quadratic local factors**, as convergence of the finite partial
products: under the hypotheses of `TauCeti.LSeries.LSeries_eulerProduct_hasProd_of_recurrence`,
`∏_{p < n} (1 - a p * p ^ (-s) + c p * p ^ (-2 s))⁻¹ → L(a, s)` as `n → ∞`. -/
theorem LSeries_eulerProduct_of_recurrence (h₁ : a 1 = 1)
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → a (m * n) = a m * a n)
    (hrec : ∀ p : ℕ, p.Prime → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c p * a (p ^ r))
    (hs : LSeriesSummable a s) :
    Tendsto (fun n : ℕ ↦
        ∏ p ∈ primesBelow n, (1 - a p * (p : ℂ) ^ (-s) + c p * (p : ℂ) ^ (-2 * s))⁻¹)
      atTop (𝓝 (LSeries a s)) := by
  refine (EulerProduct.eulerProduct (by simp [h₁]) (term_mul_of_coprime hmul) hs.norm
    (term_zero a s)).congr fun n ↦ Finset.prod_congr rfl fun p hp ↦ ?_
  have hp := prime_of_mem_primesBelow hp
  exact tsum_term_prime_pow_eq_inv_of_recurrence (p := ⟨p, hp⟩) h₁ (hrec p hp)
    (hs.comp_injective (Nat.pow_right_injective hp.two_le))

/-! ### Nonvanishing -/

/-- **An absolutely convergent Euler product of nonzero local factors does not vanish.** Let
`a : ℕ → ℂ` satisfy `a 1 = 1`, be multiplicative on nonzero coprime arguments, and have an
absolutely convergent L-series at `s`. If no local factor `∑' e, a (p ^ e) p ^ (-e s)` vanishes,
then `L(a, s) ≠ 0`. -/
theorem LSeries_ne_zero_of_tsum_term_prime_pow_ne_zero (h₁ : a 1 = 1)
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → a (m * n) = a m * a n)
    (hs : LSeriesSummable a s) (hloc : ∀ p : Primes, ∑' e : ℕ, term a s (p ^ e) ≠ 0) :
    LSeries a s ≠ 0 := by
  -- A convergent product of nonzero factors may still be zero. Here the local factor at `p` is
  -- `1 + g p` with `∑_p ‖g p‖ ≤ ∑_{n ≥ 2} ‖a n n ^ (-s)‖` finite, which rules this out.
  -- The terms at the positive powers of the primes are summable, since `(p, e) ↦ p ^ (e + 1)` is
  -- injective.
  have hpow : Summable fun x : Primes × ℕ ↦ ‖term a s (x.1 ^ (x.2 + 1))‖ :=
    hs.norm.comp_injective fun x y h ↦ by
      obtain ⟨hp, he⟩ := Nat.Prime.pow_inj x.1.prop y.1.prop h
      exact Prod.ext (Subtype.ext hp) he
  -- so the local factor at `p` is `1 + g p` for a summable `g`.
  have hfactor (p : Primes) : ∑' e : ℕ, term a s (p ^ e) =
      1 + ∑' e : ℕ, term a s (p ^ (e + 1)) := by
    have hp : Summable fun e : ℕ ↦ term a s (p ^ e) :=
      hs.comp_injective (Nat.pow_right_injective p.prop.two_le)
    rw [hp.tsum_eq_zero_add]
    simp [h₁]
  have hg : Summable fun p : Primes ↦ ‖∑' e : ℕ, term a s (p ^ (e + 1))‖ :=
    hpow.prod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦
      norm_tsum_le_tsum_norm (hpow.prod_factor p)
  have H := EulerProduct.eulerProduct_hasProd (by simp [h₁]) (term_mul_of_coprime hmul) hs.norm
    (term_zero a s)
  rw [LSeries, ← H.tprod_eq, funext hfactor]
  exact tprod_one_add_ne_zero_of_summable (fun p ↦ hfactor p ▸ hloc p) hg

/-- **An Euler product with quadratic local factors does not vanish.** Under the hypotheses of
`TauCeti.LSeries.LSeries_eulerProduct_hasProd_of_recurrence`, `L(a, s) ≠ 0` wherever the L-series
of `a` converges absolutely. -/
theorem LSeries_ne_zero_of_recurrence (h₁ : a 1 = 1)
    (hmul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → a (m * n) = a m * a n)
    (hrec : ∀ p : ℕ, p.Prime → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c p * a (p ^ r))
    (hs : LSeriesSummable a s) :
    LSeries a s ≠ 0 :=
  LSeries_ne_zero_of_tsum_term_prime_pow_ne_zero h₁ hmul hs fun p ↦
    right_ne_zero_of_mul_eq_one (localFactor_mul_tsum_term_prime_pow_eq_one_of_recurrence h₁ p
      (hrec p p.prop) (hs.comp_injective (Nat.pow_right_injective p.prop.two_le)))

end TauCeti.LSeries
