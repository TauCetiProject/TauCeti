/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Data.Nat.Squarefree
import TauCeti.NumberTheory.ArithmeticFunction.MeanValue

/-!
# Greaves's lower bound for Selberg's density sum

Let `P` be a finite set of primes and `κ` a function with `0 ≤ κ(p) < p` for `p ∈ P`. Selberg's
sieve with sifting density `κ(p) / p` at the primes of `P` and level `y` has, as the denominator
of its main term, the density sum

`G(y) = ∑_{d ∣ ∏ P, d ≤ y} g(d)`, where `g(d) = ∏_{p ∣ d} κ(p) / (p - κ(p))`.

Without the truncation `d ≤ y` this sum is the Euler product
`G = ∏_{p ∈ P} (1 + g(p)) = ∏_{p ∈ P} (1 - κ(p) / p)⁻¹`. Greaves's bound says how much of `G` the
truncation keeps: if the primes of `P` are at most `z > 1`, `∑_{p ∈ P} κ(p) log p / p ≤ B log z`
and `s ≥ 2B`, then

`G(z ^ (s / 2)) ≥ (1 - exp (-((s / 2) log (s / (2B)) - s / 2 + B))) G`.

For instance, with `κ(p) = 1` at the primes below `z` the sum `G(y)` is Selberg's diagonal sum
`∑_{d ≤ y, d ∣ ∏_{p < z} p} μ(d)² / φ(d)`, and the bound compares it with `∏_{p < z} (1 - 1 / p)⁻¹`.

The proof is Rankin's method. The divisors `d > y` contribute at most
`y ^ (-σ) ∏_{p ∈ P} (1 + g(p) p ^ σ)` for every `σ ≥ 0`
(`TauCeti.sum_powerset_filter_lt_prod_le_exp_mul_prod`). Each factor is
`(1 - κ(p) / p)⁻¹ (1 + (κ(p) / p) (p ^ σ - 1))`, and since `(p ^ σ - 1) / log p` increases with
`p` (the chord bound `Real.exp_mul_le_add_mul`), the product of the second factors is at
most `exp (B (z ^ σ - 1))`. The choice `z ^ σ = s / (2B)` gives the bound.

## Main results

* `TauCeti.sum_divisors_prod_div_sub_eq_prod_inv`: the untruncated density sum is the Euler
  product.
* `TauCeti.one_sub_exp_mul_prod_inv_le_sum_divisors_prod`: Greaves's bound for a finite set of
  primes at most `z`.
* `TauCeti.one_sub_exp_mul_prod_primesBelow_inv_le_sum_divisors_prod`: the case of all the primes
  below `z`.

## References

* G. Greaves, *Sieves in Number Theory*, Springer, 2001, Theorem 1, p. 52.
* A. de Camargo, O. Ramaré, D. Benielli (eds.), *TME-EMT* (Explicit Multiplicative Estimates),
  wiki page on sieve bounds, which quotes Greaves's bound.
* R. A. Rankin, *The difference between consecutive prime numbers*, J. London Math. Soc. 13
  (1938), 242–247.
-/

public section

open Finset Real

namespace TauCeti

variable {P : Finset ℕ} {κ : ℕ → ℝ}

/-- The Euler factor `(1 - κ / p)⁻¹` is nonnegative for `κ ≤ p`. -/
private theorem inv_one_sub_div_nonneg {p κ : ℝ} (hκp : κ ≤ p) (hp : 0 < p) :
    0 ≤ (1 - κ / p)⁻¹ :=
  inv_nonneg.2 (sub_nonneg.2 ((div_le_one hp).2 hκp))

/-- The density `κ / (p - κ)` at a prime is nonnegative for `0 ≤ κ < p`. -/
private theorem div_sub_nonneg {p κ : ℝ} (hκ : 0 ≤ κ) (hκp : κ < p) : 0 ≤ κ / (p - κ) :=
  div_nonneg hκ (sub_pos.2 hκp).le

/-- A sum over the divisors `d` of `∏ P` of a term depending on `d` and its prime factors is the
sum over the subsets `T` of `P` of the same term at `∏ T` and `T`. -/
private theorem sum_divisors_prod_eq_sum_powerset_primeFactors {M : Type*} [AddCommMonoid M]
    (hP : ∀ p ∈ P, p.Prime) (g : ℕ → Finset ℕ → M) :
    ∑ d ∈ (∏ p ∈ P, p).divisors, g d d.primeFactors = ∑ T ∈ P.powerset, g (∏ p ∈ T, p) T := by
  rw [Nat.sum_divisors_prod_eq_sum_powerset hP]
  exact sum_congr rfl fun T hT ↦ by
    rw [Nat.primeFactors_prod fun p hp ↦ hP p (mem_powerset.1 hT hp)]

/-- The local factor of the density sum: `1 + κ / (p - κ) = (1 - κ / p)⁻¹` for `κ < p`. -/
private theorem one_add_div_sub_eq_inv_one_sub_div {p κ : ℝ} (hκp : κ < p) (hp : 0 < p) :
    1 + κ / (p - κ) = (1 - κ / p)⁻¹ := by
  have h : p - κ ≠ 0 := (sub_pos.2 hκp).ne'
  field_simp
  ring

/-- The local factor of the tilted product:
`1 + (κ / (p - κ)) X ≤ (1 - κ / p)⁻¹ exp ((κ / p) (X - 1))`. -/
private theorem one_add_div_sub_mul_le_inv_one_sub_div_mul_exp {p κ X : ℝ} (hκ : 0 ≤ κ)
    (hκp : κ < p) : 1 + κ / (p - κ) * X ≤ (1 - κ / p)⁻¹ * exp (κ / p * (X - 1)) := by
  have hp : 0 < p := hκ.trans_lt hκp
  have heq : 1 + κ / (p - κ) * X = (1 - κ / p)⁻¹ * (1 + κ / p * (X - 1)) := by
    field_simp
    ring
  rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ (inv_one_sub_div_nonneg hκp.le hp)
  linarith [add_one_le_exp (κ / p * (X - 1))]

/-- Without truncation, the density sum of a finite set `P` of primes is its Euler product:
`∑_{d ∣ ∏ P} ∏_{p ∣ d} κ(p) / (p - κ(p)) = ∏_{p ∈ P} (1 - κ(p) / p)⁻¹` when `κ(p) < p` on `P`. -/
theorem sum_divisors_prod_div_sub_eq_prod_inv (hP : ∀ p ∈ P, p.Prime)
    (hκp : ∀ p ∈ P, κ p < p) :
    ∑ d ∈ (∏ p ∈ P, p).divisors, ∏ p ∈ d.primeFactors, κ p / (p - κ p) =
      ∏ p ∈ P, (1 - κ p / p)⁻¹ := by
  rw [sum_divisors_prod_eq_sum_powerset_primeFactors hP fun _ T ↦ ∏ p ∈ T, κ p / (p - κ p),
    ← prod_one_add]
  exact prod_congr rfl fun p hp ↦ one_add_div_sub_eq_inv_one_sub_div (hκp p hp)
    (by exact_mod_cast (hP p hp).pos)

/-- The tilted Euler product of Rankin's method: for `σ ≥ 0`,
`∏_{p ∈ P} (1 + g(p) p ^ σ) ≤ exp (B (z ^ σ - 1)) ∏_{p ∈ P} (1 - κ(p) / p)⁻¹` when the primes of `P`
are at most `z` and `∑_{p ∈ P} κ(p) log p / p ≤ B log z`. -/
private theorem prod_one_add_div_sub_mul_exp_le (hP : ∀ p ∈ P, p.Prime) (hκ0 : ∀ p ∈ P, 0 ≤ κ p)
    (hκp : ∀ p ∈ P, κ p < p) {z B σ : ℝ} (hz : 1 < z) (hPz : ∀ p ∈ P, (p : ℝ) ≤ z)
    (hsum : ∑ p ∈ P, κ p * log p / p ≤ B * log z) (hσ : 0 ≤ σ) :
    ∏ p ∈ P, (1 + κ p / (p - κ p) * exp (σ * log p)) ≤
      exp (B * (exp (σ * log z) - 1)) * ∏ p ∈ P, (1 - κ p / p)⁻¹ := by
  have hlogz : 0 < log z := log_pos hz
  have hlogp : ∀ p ∈ P, 0 ≤ log (p : ℝ) := fun p hp ↦
    log_nonneg (by exact_mod_cast (hP p hp).one_le)
  -- Each factor is at most `(1 - κ(p) / p)⁻¹ exp ((κ(p) / p) (p ^ σ - 1))`.
  have hfactor : ∏ p ∈ P, (1 + κ p / (p - κ p) * exp (σ * log p)) ≤
      ∏ p ∈ P, ((1 - κ p / p)⁻¹ * exp (κ p / p * (exp (σ * log p) - 1))) := by
    refine prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦
      one_add_div_sub_mul_le_inv_one_sub_div_mul_exp (hκ0 p hp) (hκp p hp)
    have := div_sub_nonneg (hκ0 p hp) (hκp p hp)
    positivity
  -- The exponents sum to at most `B (z ^ σ - 1)`, by the chord bound for `exp`.
  have hexp : ∑ p ∈ P, κ p / p * (exp (σ * log p) - 1) ≤ B * (exp (σ * log z) - 1) := by
    have hc : 0 ≤ (exp (σ * log z) - 1) / log z :=
      div_nonneg (sub_nonneg.2 (one_le_exp (mul_nonneg hσ hlogz.le))) hlogz.le
    calc ∑ p ∈ P, κ p / p * (exp (σ * log p) - 1)
        ≤ ∑ p ∈ P, κ p * log p / p * ((exp (σ * log z) - 1) / log z) := by
          refine sum_le_sum fun p hp ↦ ?_
          have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
          have hchord := exp_mul_le_add_mul hlogz ⟨hlogp p hp, log_le_log hp0 (hPz p hp)⟩ σ
          simp only [mul_zero, exp_zero, mul_one, zero_mul, sub_zero,
            div_self hlogz.ne'] at hchord
          calc κ p / p * (exp (σ * log p) - 1)
              ≤ κ p / p * ((exp (σ * log z) - 1) / log z * log p) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hκ0 p hp) hp0.le)
            _ = κ p * log p / p * ((exp (σ * log z) - 1) / log z) := by ring
      _ = (∑ p ∈ P, κ p * log p / p) * ((exp (σ * log z) - 1) / log z) := by rw [sum_mul]
      _ ≤ B * log z * ((exp (σ * log z) - 1) / log z) := mul_le_mul_of_nonneg_right hsum hc
      _ = B * (exp (σ * log z) - 1) := by field_simp
  calc ∏ p ∈ P, (1 + κ p / (p - κ p) * exp (σ * log p))
      ≤ ∏ p ∈ P, ((1 - κ p / p)⁻¹ * exp (κ p / p * (exp (σ * log p) - 1))) := hfactor
    _ = exp (∑ p ∈ P, κ p / p * (exp (σ * log p) - 1)) * ∏ p ∈ P, (1 - κ p / p)⁻¹ := by
        rw [prod_mul_distrib, exp_sum, mul_comm]
    _ ≤ exp (B * (exp (σ * log z) - 1)) * ∏ p ∈ P, (1 - κ p / p)⁻¹ := by
        exact mul_le_mul_of_nonneg_right (exp_le_exp.2 hexp) (prod_nonneg fun p hp ↦
          inv_one_sub_div_nonneg (hκp p hp).le (by exact_mod_cast (hP p hp).pos))

/-- The upper tail of the density sum: the divisors `d > z ^ (s / 2)` of `∏ P` carry at most
`exp (-((s / 2) log (s / (2B)) - s / 2 + B))` times the full Euler product. -/
private theorem sum_divisors_filter_lt_prod_div_sub_le (hP : ∀ p ∈ P, p.Prime)
    (hκ0 : ∀ p ∈ P, 0 ≤ κ p) (hκp : ∀ p ∈ P, κ p < p) {z B s : ℝ} (hz : 1 < z)
    (hPz : ∀ p ∈ P, (p : ℝ) ≤ z) (hB : 0 < B) (hsum : ∑ p ∈ P, κ p * log p / p ≤ B * log z)
    (hs : 2 * B ≤ s) :
    ∑ d ∈ (∏ p ∈ P, p).divisors with z ^ (s / 2) < ((d : ℕ) : ℝ),
        ∏ p ∈ d.primeFactors, κ p / (p - κ p) ≤
      exp (-(s / 2 * log (s / (2 * B)) - s / 2 + B)) * ∏ p ∈ P, (1 - κ p / p)⁻¹ := by
  have hlogz : 0 < log z := log_pos hz
  have ht : 1 ≤ s / (2 * B) := (one_le_div (by positivity)).2 hs
  have ht0 : 0 < s / (2 * B) := one_pos.trans_le ht
  -- Rankin's exponent `σ = log (s / (2B)) / log z`, so that `z ^ σ = s / (2B)`.
  set σ := log (s / (2 * B)) / log z with hσdef
  have hσ : 0 ≤ σ := div_nonneg (log_nonneg ht) hlogz.le
  have hσz : exp (σ * log z) = s / (2 * B) := by
    rw [hσdef, div_mul_cancel₀ _ hlogz.ne', exp_log ht0]
  have hσy : σ * log (z ^ (s / 2)) = s / 2 * log (s / (2 * B)) := by
    rw [log_rpow (zero_lt_one.trans hz), hσdef]
    field_simp
  have hpowerset : ∑ d ∈ (∏ p ∈ P, p).divisors with z ^ (s / 2) < ((d : ℕ) : ℝ),
      ∏ p ∈ d.primeFactors, κ p / (p - κ p) =
        ∑ T ∈ P.powerset with z ^ (s / 2) < ((∏ p ∈ T, p : ℕ) : ℝ), ∏ p ∈ T, κ p / (p - κ p) := by
    rw [sum_filter, sum_filter]
    exact sum_divisors_prod_eq_sum_powerset_primeFactors hP fun d T ↦
      if z ^ (s / 2) < (d : ℝ) then ∏ p ∈ T, κ p / (p - κ p) else 0
  rw [hpowerset]
  calc ∑ T ∈ P.powerset with z ^ (s / 2) < ((∏ p ∈ T, p : ℕ) : ℝ), ∏ p ∈ T, κ p / (p - κ p)
      ≤ exp (-(σ * log (z ^ (s / 2)))) *
          ∏ p ∈ P, (1 + κ p / (p - κ p) * exp (σ * log p)) :=
        sum_powerset_filter_lt_prod_le_exp_mul_prod P
          (fun p hp ↦ div_sub_nonneg (hκ0 p hp) (hκp p hp))
          (rpow_nonneg (zero_lt_one.trans hz).le _) hσ
    _ ≤ exp (-(σ * log (z ^ (s / 2)))) *
          (exp (B * (exp (σ * log z) - 1)) * ∏ p ∈ P, (1 - κ p / p)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (prod_one_add_div_sub_mul_exp_le hP hκ0 hκp hz hPz hsum hσ) (exp_pos _).le
    _ = exp (-(s / 2 * log (s / (2 * B)) - s / 2 + B)) * ∏ p ∈ P, (1 - κ p / p)⁻¹ := by
        rw [← mul_assoc, ← exp_add, hσy, hσz]
        congr 2
        field_simp
        ring

/-- **Greaves's lower bound for Selberg's density sum.** Let `P` be a finite set of primes at
most `z > 1` and `κ` a function with `0 ≤ κ(p) < p` on `P`, and suppose that
`∑_{p ∈ P} κ(p) log p / p ≤ B log z` and `2B ≤ s`. Then the divisors `d ≤ z ^ (s / 2)` of
`∏_{p ∈ P} p` carry at least the proportion `1 - exp (-((s / 2) log (s / (2B)) - s / 2 + B))` of
the Euler product:
`(1 - exp (-((s / 2) log (s / (2B)) - s / 2 + B))) ∏_{p ∈ P} (1 - κ(p) / p)⁻¹ ≤`
`∑_{d ∣ ∏ P, d ≤ z ^ (s / 2)} ∏_{p ∣ d} κ(p) / (p - κ(p))`.

The constant `B` is necessarily nonnegative; for `B = 0` the left side is nonpositive. -/
theorem one_sub_exp_mul_prod_inv_le_sum_divisors_prod (hP : ∀ p ∈ P, p.Prime)
    (hκ0 : ∀ p ∈ P, 0 ≤ κ p) (hκp : ∀ p ∈ P, κ p < p) {z B s : ℝ} (hz : 1 < z)
    (hPz : ∀ p ∈ P, (p : ℝ) ≤ z) (hsum : ∑ p ∈ P, κ p * log p / p ≤ B * log z)
    (hs : 2 * B ≤ s) :
    (1 - exp (-(s / 2 * log (s / (2 * B)) - s / 2 + B))) * ∏ p ∈ P, (1 - κ p / p)⁻¹ ≤
      ∑ d ∈ (∏ p ∈ P, p).divisors with ((d : ℕ) : ℝ) ≤ z ^ (s / 2),
        ∏ p ∈ d.primeFactors, κ p / (p - κ p) := by
  have hlogz : 0 < log z := log_pos hz
  have hG : 0 ≤ ∏ p ∈ P, (1 - κ p / p)⁻¹ := prod_nonneg fun p hp ↦
    inv_one_sub_div_nonneg (hκp p hp).le (by exact_mod_cast (hP p hp).pos)
  have hterm : ∀ d ∈ (∏ p ∈ P, p).divisors, 0 ≤ ∏ p ∈ d.primeFactors, κ p / (p - κ p) :=
    fun d hd ↦ prod_nonneg fun p hpd ↦ by
      have hpP : p ∈ P := by
        rw [← Nat.primeFactors_prod hP]
        exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (Nat.mem_divisors.1 hd).2 hpd
      exact div_sub_nonneg (hκ0 p hpP) (hκp p hpP)
  have hRHS : 0 ≤ ∑ d ∈ (∏ p ∈ P, p).divisors with ((d : ℕ) : ℝ) ≤ z ^ (s / 2),
      ∏ p ∈ d.primeFactors, κ p / (p - κ p) :=
    sum_nonneg fun d hd ↦ hterm d (mem_filter.1 hd).1
  -- The hypothesis on `∑ κ(p) log p / p` forces `B ≥ 0`; for `B = 0` the bound is trivial.
  have hB : 0 ≤ B := by
    refine nonneg_of_mul_nonneg_left ((sum_nonneg fun p hp ↦ ?_).trans hsum) hlogz
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    exact div_nonneg (mul_nonneg (hκ0 p hp) (log_nonneg (by exact_mod_cast (hP p hp).one_le)))
      hp0.le
  rcases hB.eq_or_lt with rfl | hB
  · refine (mul_nonpos_of_nonpos_of_nonneg ?_ hG).trans hRHS
    rw [sub_nonpos, one_le_exp_iff]
    simp only [mul_zero, div_zero, log_zero]
    linarith
  -- Otherwise the truncated sum is the Euler product minus the upper tail.
  have hsplit := sum_filter_add_sum_filter_not (∏ p ∈ P, p).divisors
    (fun d : ℕ ↦ (d : ℝ) ≤ z ^ (s / 2)) fun d ↦ ∏ p ∈ d.primeFactors, κ p / (p - κ p)
  simp_rw [not_le] at hsplit
  rw [sum_divisors_prod_div_sub_eq_prod_inv hP hκp] at hsplit
  have htail := sum_divisors_filter_lt_prod_div_sub_le hP hκ0 hκp hz hPz hB hsum hs
  linarith

/-- **Greaves's lower bound for Selberg's density sum**, for the primes below `z`. Let `z > 1`,
let `κ` satisfy `0 ≤ κ(p) < p` at the primes `p < z`, and suppose that
`∑_{p < z} κ(p) log p / p ≤ B log z` and `2B ≤ s`. With `P(z) = ∏_{p < z} p`,
`(1 - exp (-((s / 2) log (s / (2B)) - s / 2 + B))) ∏_{p < z} (1 - κ(p) / p)⁻¹ ≤`
`∑_{d ∣ P(z), d ≤ z ^ (s / 2)} ∏_{p ∣ d} κ(p) / (p - κ(p))`. -/
theorem one_sub_exp_mul_prod_primesBelow_inv_le_sum_divisors_prod {z B s : ℝ} (hz : 1 < z)
    (hκ0 : ∀ p ∈ Nat.primesBelow ⌈z⌉₊, 0 ≤ κ p) (hκp : ∀ p ∈ Nat.primesBelow ⌈z⌉₊, κ p < p)
    (hsum : ∑ p ∈ Nat.primesBelow ⌈z⌉₊, κ p * log p / p ≤ B * log z) (hs : 2 * B ≤ s) :
    (1 - exp (-(s / 2 * log (s / (2 * B)) - s / 2 + B))) *
        ∏ p ∈ Nat.primesBelow ⌈z⌉₊, (1 - κ p / p)⁻¹ ≤
      ∑ d ∈ (∏ p ∈ Nat.primesBelow ⌈z⌉₊, p).divisors with ((d : ℕ) : ℝ) ≤ z ^ (s / 2),
        ∏ p ∈ d.primeFactors, κ p / (p - κ p) :=
  one_sub_exp_mul_prod_inv_le_sum_divisors_prod (fun _ hp ↦ Nat.prime_of_mem_primesBelow hp)
    hκ0 hκp hz (fun _ hp ↦ (Nat.lt_ceil.1 (Nat.lt_of_mem_primesBelow hp)).le) hsum hs

end TauCeti
