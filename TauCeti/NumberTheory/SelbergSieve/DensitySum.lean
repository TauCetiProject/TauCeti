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

The proof is Rankin's method for arbitrary nonnegative weights `w` on a finite set `P` of primes.
The divisors `d > y` contribute at most `y ^ (-σ) ∏_{p ∈ P} (1 + w(p) p ^ σ)` for every `σ ≥ 0`
(`TauCeti.sum_powerset_filter_lt_prod_le_exp_mul_prod`). By the convexity bound
`Real.one_add_mul_exp_mul_le`, the tilted product is at most
`(∏_{p ∈ P} (1 + w(p))) exp ((∑_{p ∈ P} w(p) log p / (1 + w(p))) / log z * (exp (σ log z) - 1))`.
Choosing `z ^ σ = t` for `1 ≤ t` gives the tail bound with
`exp (-(log y / log z) (log t - 1 + t⁻¹))`. Greaves's bound is the case
`w(p) = κ(p) / (p - κ(p))`, `y = z ^ (s / 2)` and `t = s / (2B)`.

## Main results

* `TauCeti.sum_divisors_prod_div_sub_eq_prod_inv`: the untruncated density sum is the Euler
  product.
* `TauCeti.sum_divisors_prod_filter_lt_prod_primeFactors_le_div_rpow`: Rankin's bound for
  nonnegative weights on a finite set of primes.
* `TauCeti.prod_one_add_mul_rpow_le`: the bound for the tilted Euler product of such weights.
* `TauCeti.sum_divisors_prod_filter_lt_prod_primeFactors_le_mul_exp`: the exponential tail bound
  for every admissible parameter `t ≥ 1`.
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

/-- The local factor of the density sum: `1 + κ / (p - κ) = (1 - κ / p)⁻¹` for `κ < p`. -/
private theorem one_add_div_sub_eq_inv_one_sub_div {p κ : ℝ} (hκp : κ < p) (hp : 0 < p) :
    1 + κ / (p - κ) = (1 - κ / p)⁻¹ := by
  have h : p - κ ≠ 0 := (sub_pos.2 hκp).ne'
  field_simp
  ring

/-- Without truncation, the density sum of a finite set `P` of primes is its Euler product:
`∑_{d ∣ ∏ P} ∏_{p ∣ d} κ(p) / (p - κ(p)) = ∏_{p ∈ P} (1 - κ(p) / p)⁻¹` when `κ(p) < p` on `P`. -/
theorem sum_divisors_prod_div_sub_eq_prod_inv (hP : ∀ p ∈ P, p.Prime)
    (hκp : ∀ p ∈ P, κ p < p) :
    ∑ d ∈ (∏ p ∈ P, p).divisors, ∏ p ∈ d.primeFactors, κ p / (p - κ p) =
      ∏ p ∈ P, (1 - κ p / p)⁻¹ := by
  rw [Nat.sum_divisors_prod_eq_sum_powerset_primeFactors hP fun _ T ↦ ∏ p ∈ T, κ p / (p - κ p),
    ← prod_one_add]
  exact prod_congr rfl fun p hp ↦ one_add_div_sub_eq_inv_one_sub_div (hκp p hp)
    (by exact_mod_cast (hP p hp).pos)

/-- **Rankin's trick** for nonnegative weights `w` on a finite set `P` of primes: for `a ≥ 0`
and `y > 0`, the divisors `n > y` of `∏_{p ∈ P} p` carry a total weight
`∑ ∏_{p ∣ n} w p` of at most `(∏_{p ∈ P} (1 + w p p^a)) / y^a`. -/
theorem sum_divisors_prod_filter_lt_prod_primeFactors_le_div_rpow {w : ℕ → ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hw : ∀ p ∈ P, 0 ≤ w p) {a y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) :
    ∑ n ∈ (∏ p ∈ P, p).divisors with y < ((n : ℕ) : ℝ), ∏ p ∈ n.primeFactors, w p ≤
      (∏ p ∈ P, (1 + w p * (p : ℝ) ^ a)) / y ^ a := by
  have hconv : ∑ n ∈ (∏ p ∈ P, p).divisors with y < ((n : ℕ) : ℝ),
      ∏ p ∈ n.primeFactors, w p =
        ∑ T ∈ P.powerset with y < ((∏ p ∈ T, p : ℕ) : ℝ), ∏ p ∈ T, w p := by
    rw [sum_filter, sum_filter]
    exact Nat.sum_divisors_prod_eq_sum_powerset_primeFactors hP fun d T ↦
      if y < (d : ℝ) then ∏ p ∈ T, w p else 0
  rw [hconv]
  refine (sum_powerset_filter_lt_prod_le_exp_mul_prod P hw hy.le ha).trans_eq ?_
  have hprod : ∏ p ∈ P, (1 + w p * exp (a * log p)) =
      ∏ p ∈ P, (1 + w p * (p : ℝ) ^ a) := by
    refine prod_congr rfl fun p hp ↦ ?_
    rw [rpow_def_of_pos (by exact_mod_cast (hP p hp).pos), mul_comm (log _) a]
  rw [hprod, exp_neg, rpow_def_of_pos hy, mul_comm (log y) a, div_eq_inv_mul]

/-- The tilted Euler product over a finite set `P` of natural numbers at most `z`:
for weights `w p ≥ 0`
and every real `a`,
`∏_{p ∈ P} (1 + w p p^a) ≤ (∏_{p ∈ P} (1 + w p))
exp ((S / log z) (exp (a log z) - 1))`,
where `S = ∑_{p ∈ P} w p log p / (1 + w p)`. -/
theorem prod_one_add_mul_rpow_le {w : ℕ → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) ≤ z) (a : ℝ) :
    ∏ p ∈ P, (1 + w p * (p : ℝ) ^ a) ≤
      (∏ p ∈ P, (1 + w p)) *
        exp ((∑ p ∈ P, w p * log p / (1 + w p)) / log z * (exp (a * log z) - 1)) := by
  have key : ∀ p ∈ P, 1 + w p * (p : ℝ) ^ a ≤ (1 + w p) *
      exp (w p / (1 + w p) * (log p / log z) * (exp (a * log z) - 1)) := by
    intro p hp
    by_cases hp1 : 2 ≤ p
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp1
      have hlp : 0 < log p := log_pos (by linarith)
      have hlz : log p ≤ log z := log_le_log (by linarith) (hPz p hp)
      have hL : 0 < log z := hlp.trans_le hlz
      have hrp : (p : ℝ) ^ a = exp (log p / log z * (a * log z)) := by
        rw [rpow_def_of_pos (by linarith)]
        congr 1
        field_simp
      rw [hrp]
      exact one_add_mul_exp_mul_le (hw p hp) (div_nonneg hlp.le hL.le)
        ((div_le_one hL).2 hlz) _
    · have hcases : p = 0 ∨ p = 1 := by omega
      rcases hcases with rfl | rfl
      · simp only [Nat.cast_zero, log_zero, zero_div, mul_zero, zero_mul, exp_zero, mul_one]
        have hpow : (0 : ℝ) ^ a ≤ 1 := by
          rcases eq_or_ne a 0 with rfl | ha
          · simp
          · simp [zero_rpow ha]
        nlinarith [mul_le_mul_of_nonneg_left hpow (hw 0 hp)]
      · simp
  have hsum : ∑ p ∈ P, w p / (1 + w p) * (log p / log z) * (exp (a * log z) - 1) =
      (∑ p ∈ P, w p * log p / (1 + w p)) / log z * (exp (a * log z) - 1) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact sum_congr rfl fun p _ ↦ by ring
  calc ∏ p ∈ P, (1 + w p * (p : ℝ) ^ a)
      ≤ ∏ p ∈ P, ((1 + w p) * exp (w p / (1 + w p) * (log p / log z) *
          (exp (a * log z) - 1))) := by
        gcongr with p hp
        · exact fun q hq ↦ add_nonneg zero_le_one
            (mul_nonneg (hw q hq) (rpow_nonneg (Nat.cast_nonneg q) a))
        · exact key p hp
    _ = _ := by rw [prod_mul_distrib, ← exp_sum, hsum]

/-- The upper tail of a weighted sum over the divisors of a product of primes. Let `P` be a finite
set of primes at most `z`, and let `w p ≥ 0` for `p ∈ P`. If `1 ≤ t`, `0 < y` and
`t ∑_{p ∈ P} w p log p / (1 + w p) ≤ log y`, then
`∑_{n ∣ ∏ P, n > y} ∏_{p ∣ n} w p ≤ (∏_{p ∈ P} (1 + w p)) exp (-(log y / log z) K t)`,
where `K t = log t - 1 + t⁻¹`. -/
theorem sum_divisors_prod_filter_lt_prod_primeFactors_le_mul_exp {w : ℕ → ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hw : ∀ p ∈ P, 0 ≤ w p) {z y t : ℝ}
    (hPz : ∀ p ∈ P, (p : ℝ) ≤ z) (ht : 1 ≤ t) (hy : 0 < y)
    (hty : t * ∑ p ∈ P, w p * log p / (1 + w p) ≤ log y) :
    ∑ n ∈ (∏ p ∈ P, p).divisors with y < ((n : ℕ) : ℝ), ∏ p ∈ n.primeFactors, w p ≤
      (∏ p ∈ P, (1 + w p)) * exp (-(log y / log z) * (log t - 1 + t⁻¹)) := by
  by_cases hz : 1 < z
  · have hL : 0 < log z := log_pos hz
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    set S := ∑ p ∈ P, w p * log p / (1 + w p)
    -- Rankin's exponent `a = log t / log z`, so that `z ^ a = t`.
    set a := log t / log z with hadef
    have ha : 0 ≤ a := div_nonneg (log_nonneg ht) hL.le
    have hea : exp (a * log z) = t := by
      rw [hadef, div_mul_cancel₀ _ hL.ne', exp_log ht0]
    have h1 := sum_divisors_prod_filter_lt_prod_primeFactors_le_div_rpow hP hw ha hy
    have h2 := prod_one_add_mul_rpow_le hw hPz a
    rw [hea] at h2
    have hcoef : 0 ≤ 1 - t⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ ht)
    have hSt : S * (t - 1) ≤ log y * (1 - t⁻¹) := by
      calc S * (t - 1) = (t * S) * (1 - t⁻¹) := by field_simp
        _ ≤ log y * (1 - t⁻¹) := mul_le_mul_of_nonneg_right hty hcoef
    have key : S / log z * (t - 1) - a * log y ≤
        -(log y / log z) * (log t - 1 + t⁻¹) := by
      have hdiv := div_le_div_of_nonneg_right hSt hL.le
      have e1 : S / log z * (t - 1) = S * (t - 1) / log z := by ring
      have e2 : log y * (1 - t⁻¹) / log z - a * log y =
          -(log y / log z) * (log t - 1 + t⁻¹) := by
        rw [hadef]
        ring
      rw [e1, ← e2]
      linarith
    calc _ ≤ _ := h1
      _ ≤ _ := div_le_div_of_nonneg_right h2 (rpow_nonneg hy.le _)
      _ = (∏ p ∈ P, (1 + w p)) * exp (S / log z * (t - 1) - a * log y) := by
        rw [rpow_def_of_pos hy, mul_div_assoc, ← exp_sub, mul_comm (log y) a]
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.2 key)
        (prod_nonneg fun p hp ↦ by linarith [hw p hp])
  · -- If `z ≤ 1`, then `P` is empty and `y ≥ 1`.
    have hempty : P = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      linarith [hPz p hp]
    subst hempty
    simp only [sum_empty, mul_zero] at hty
    have hy1 : 1 ≤ y := by
      by_contra h
      linarith [log_neg hy (not_le.1 h)]
    have htail : ∑ n ∈ (∏ p ∈ (∅ : Finset ℕ), p).divisors with y < ((n : ℕ) : ℝ),
        ∏ p ∈ n.primeFactors, w p = 0 := by
      refine sum_eq_zero fun n hn ↦ ?_
      simp only [prod_empty, Nat.divisors_one, mem_filter, mem_singleton] at hn
      obtain ⟨rfl, hn⟩ := hn
      simp only [Nat.cast_one] at hn
      linarith
    rw [htail, prod_empty, one_mul]
    exact (exp_pos _).le

/-- The upper tail of the density sum for `B > 0`, an instance of the weighted tail bound
at `t = s / (2B)`. -/
private theorem sum_divisors_filter_lt_prod_div_sub_le (hP : ∀ p ∈ P, p.Prime)
    (hκ0 : ∀ p ∈ P, 0 ≤ κ p) (hκp : ∀ p ∈ P, κ p < p) {z B s : ℝ} (hz : 1 < z)
    (hPz : ∀ p ∈ P, (p : ℝ) ≤ z) (hB : 0 < B) (hsum : ∑ p ∈ P, κ p * log p / p ≤ B * log z)
    (hs : 2 * B ≤ s) :
    ∑ d ∈ (∏ p ∈ P, p).divisors with z ^ (s / 2) < ((d : ℕ) : ℝ),
        ∏ p ∈ d.primeFactors, κ p / (p - κ p) ≤
      exp (-(s / 2 * log (s / (2 * B)) - s / 2 + B)) * ∏ p ∈ P, (1 - κ p / p)⁻¹ := by
  have hlogz : 0 < log z := log_pos hz
  have ht : 1 ≤ s / (2 * B) := (one_le_div (by positivity)).2 hs
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hweight : ∑ p ∈ P, κ p / (p - κ p) * log p / (1 + κ p / (p - κ p)) =
      ∑ p ∈ P, κ p * log p / p := by
    refine sum_congr rfl fun p hp ↦ ?_
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have hpk : (p : ℝ) - κ p ≠ 0 := sub_ne_zero.2 (hκp p hp).ne'
    have e : 1 + κ p / (p - κ p) = p / (p - κ p) := by
      field_simp
      ring
    rw [e]
    field_simp
  have hcond : s / (2 * B) *
      ∑ p ∈ P, κ p / (p - κ p) * log p / (1 + κ p / (p - κ p)) ≤
        log (z ^ (s / 2)) := by
    rw [hweight, log_rpow hz0]
    calc s / (2 * B) * ∑ p ∈ P, κ p * log p / p
        ≤ s / (2 * B) * (B * log z) :=
          mul_le_mul_of_nonneg_left hsum (zero_le_one.trans ht)
      _ = s / 2 * log z := by
        field_simp
  have htail := sum_divisors_prod_filter_lt_prod_primeFactors_le_mul_exp
    (w := fun p ↦ κ p / (p - κ p)) hP
    (fun p hp ↦ div_sub_nonneg (hκ0 p hp) (hκp p hp)) hPz ht
    (rpow_pos_of_pos hz0 _) hcond
  have hprod : ∏ p ∈ P, (1 + κ p / (p - κ p)) = ∏ p ∈ P, (1 - κ p / p)⁻¹ :=
    prod_congr rfl fun p hp ↦
      one_add_div_sub_eq_inv_one_sub_div (hκp p hp) (by exact_mod_cast (hP p hp).pos)
  have hexp : -(log (z ^ (s / 2)) / log z) *
      (log (s / (2 * B)) - 1 + (s / (2 * B))⁻¹) =
        -(s / 2 * log (s / (2 * B)) - s / 2 + B) := by
    rw [log_rpow hz0, mul_div_cancel_right₀ _ hlogz.ne', inv_div]
    have hs0 : 0 < s := by linarith
    have e : s / 2 * (2 * B / s) = B := by
      field_simp
    linear_combination -e
  rw [hprod, hexp, mul_comm] at htail
  exact htail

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
