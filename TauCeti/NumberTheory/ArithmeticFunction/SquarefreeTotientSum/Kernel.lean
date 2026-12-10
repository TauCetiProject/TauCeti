/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.SumPrimeReciprocals
import TauCeti.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.NumberTheory.EulerProduct.Squarefree

/-!
# The Möbius kernel of the squarefree reciprocal-totient sum

Write `S(u) = ∑_{1 ≤ q ≤ u} μ(q)² / φ(q)`. Since `μ(n)² / φ(n) = (1 / n) ∑_{d ∣ n} g(d)` for the
multiplicative function `g = (n ↦ n μ(n)² / φ(n)) * μ`, the sum `S(u)` is a weighted sum of
harmonic numbers, `S(u) = ∑_{d ≤ u} (g(d) / d) H(⌊u / d⌋)`. The weight `h(d) = g(d) / d` is the
multiplicative function `TauCeti.squarefreeTotientKernel` with
`h(p) = 1 / (p (p - 1))`, `h(p²) = -1 / (p (p - 1))` and `h(p ^ k) = 0` for `k ≥ 3`; it is
supported on the cubefree integers and its series converge absolutely.

Its Euler factors are `1 + h(p) + h(p²) = 1`, so `∑ h(d) = 1`, and differentiating the factors at
`p` gives `∑ h(d) log d = -∑_p log p / (p (p - 1))`. Writing `H(y) = log y + γ + (H(y) - log y - γ)`
therefore gives the exact form of Montgomery–Vaughan's diagonal sum
`S(u) = log u + γ + ∑_p log p / (p (p - 1)) + R₁(u) + R₂(u)`, where
`R₁(u) = ∑_{d > u} h(d) (log (d / u) - γ)` is the tail of the kernel series and
`R₂(u) = ∑_{d ≤ u} h(d) (H(⌊u / d⌋) - log (u / d) - γ)` collects the errors of the harmonic numbers.
Bounding `R₁` and `R₂` by `O(1 / √u)` gives Büthe's explicit asymptotic for `S(u)`, the lower bound
`S(u) ≥ log u + 1.07` behind Montgomery–Vaughan's Brun–Titchmarsh inequality.

## Main definitions

* `TauCeti.squarefreeTotientKernel`: the kernel `h(d) = g(d) / d`.

## Main results

* `TauCeti.sum_divisorsAntidiagonal_squarefreeTotientKernel_div`:
  `∑_{d m = n} h(d) / m = μ(n)² / φ(n)`, which characterizes `h`.
* `TauCeti.squarefreeTotientKernel_apply_prime`, `TauCeti.squarefreeTotientKernel_apply_prime_sq`,
  `TauCeti.squarefreeTotientKernel_apply_prime_pow_of_three_le`: the values at prime powers.
* `TauCeti.sum_Icc_moebius_sq_div_totient_eq_sum_mul_harmonic`:
  `∑_{q ≤ N} μ(q)² / φ(q) = ∑_{d ≤ N} h(d) H(N / d)`.
* `TauCeti.summable_abs_squarefreeTotientKernel_mul_rpow`: `∑ |h(d)| d ^ σ` converges for
  `σ < 1 / 2`.
* `TauCeti.tsum_squarefreeTotientKernel`: `∑ h(d) = 1`.
* `TauCeti.tsum_squarefreeTotientKernel_mul_log`: `∑ h(d) log d = -∑_p log p / (p (p - 1))`.
* `TauCeti.sum_Icc_moebius_sq_div_totient_eq`: the exact form of `S(u)` above, for `u > 0`.

## References

* J. Büthe, *A Brun–Titchmarsh inequality for weighted sums over prime numbers*, Acta Arith.
  166 (2014), Lemma 4.5 and its proof.
* H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), Lemma 7.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius Nat

namespace TauCeti

/-! ### The kernel and its values at prime powers -/

/-- The arithmetic function `n ↦ μ(n)² / φ(n)`. -/
private noncomputable def moebiusSqDivTotient : ArithmeticFunction ℝ :=
  ⟨fun n ↦ (μ n : ℝ) ^ 2 / φ n, by simp⟩

private theorem moebiusSqDivTotient_apply (n : ℕ) :
    moebiusSqDivTotient n = (μ n : ℝ) ^ 2 / φ n := (rfl)

private theorem isMultiplicative_moebiusSqDivTotient : moebiusSqDivTotient.IsMultiplicative :=
  ⟨by simp [moebiusSqDivTotient_apply], fun h ↦ by
    simpa only [moebiusSqDivTotient_apply] using h.moebius_sq_div_totient_mul⟩

/-- The arithmetic function `n ↦ μ(n) / n`, the Dirichlet inverse of `n ↦ 1 / n`. -/
private noncomputable def moebiusDivId : ArithmeticFunction ℝ :=
  ⟨fun n ↦ (μ n : ℝ) / n, by simp⟩

private theorem moebiusDivId_apply (n : ℕ) : moebiusDivId n = (μ n : ℝ) / n := (rfl)

private theorem isMultiplicative_moebiusDivId : moebiusDivId.IsMultiplicative :=
  ⟨by simp [moebiusDivId_apply], fun {m n} h ↦ by
    simp only [moebiusDivId_apply, isMultiplicative_moebius.map_mul_of_coprime h, Int.cast_mul,
      Nat.cast_mul, mul_div_mul_comm]⟩

/-- The arithmetic function `n ↦ 1 / n`. -/
private noncomputable def invId : ArithmeticFunction ℝ :=
  ⟨fun n ↦ (n : ℝ)⁻¹, by simp⟩

private theorem invId_apply (n : ℕ) : invId n = (n : ℝ)⁻¹ := (rfl)

/-- `n ↦ μ(n) / n` is the Dirichlet inverse of `n ↦ 1 / n`. -/
private theorem moebiusDivId_mul_invId : moebiusDivId * invId = 1 := by
  ext n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply]
  have hμ := congrArg (fun f : ArithmeticFunction ℤ ↦ (f n : ℝ)) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply, Int.cast_sum] at hμ
  calc ∑ x ∈ n.divisorsAntidiagonal, moebiusDivId x.1 * invId x.2
      = ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) / n := sum_congr rfl fun x hx ↦ by
        rw [moebiusDivId_apply, invId_apply, ← (Nat.mem_divisorsAntidiagonal.mp hx).1,
          Nat.cast_mul, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
    _ = (∑ d ∈ n.divisors, (μ d : ℝ)) / n := by
        rw [← sum_div, Nat.sum_divisorsAntidiagonal (fun a _ ↦ (μ a : ℝ))]
    _ = if n = 1 then 1 else 0 := by
        rw [hμ]
        split_ifs with h1
        · simp [h1]
        · simp

/-- The kernel `h(d) = g(d) / d` of the squarefree reciprocal-totient sum, where
`g = (n ↦ n μ(n)² / φ(n)) * μ`: the multiplicative function with
`∑_{d m = n} h(d) / m = μ(n)² / φ(n)`
(`TauCeti.sum_divisorsAntidiagonal_squarefreeTotientKernel_div`). Its values are
`h(p) = 1 / (p (p - 1))`, `h(p²) = -1 / (p (p - 1))` and `h(p ^ k) = 0` for `k ≥ 3`. -/
noncomputable def squarefreeTotientKernel : ArithmeticFunction ℝ :=
  moebiusSqDivTotient * moebiusDivId

/-- The defining convolution `h(n) = ∑_{a b = n} (μ(a)² / φ(a)) (μ(b) / b)`. -/
theorem squarefreeTotientKernel_apply (n : ℕ) :
    squarefreeTotientKernel n =
      ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) ^ 2 / φ x.1 * ((μ x.2 : ℝ) / x.2) := by
  simp only [squarefreeTotientKernel, ArithmeticFunction.mul_apply, moebiusSqDivTotient_apply,
    moebiusDivId_apply]

/-- The kernel is multiplicative, as the convolution of two multiplicative functions. -/
theorem isMultiplicative_squarefreeTotientKernel :
    squarefreeTotientKernel.IsMultiplicative :=
  isMultiplicative_moebiusSqDivTotient.mul isMultiplicative_moebiusDivId

/-- The kernel convolved with `n ↦ 1 / n` is `n ↦ μ(n)² / φ(n)`:
`∑_{d m = n} h(d) / m = μ(n)² / φ(n)`. -/
theorem sum_divisorsAntidiagonal_squarefreeTotientKernel_div (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, squarefreeTotientKernel x.1 / x.2 = (μ n : ℝ) ^ 2 / φ n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ ↦ f n)
    (show squarefreeTotientKernel * invId = moebiusSqDivTotient by
      rw [squarefreeTotientKernel, mul_assoc, moebiusDivId_mul_invId, mul_one])
  simpa only [ArithmeticFunction.mul_apply, invId_apply, ← div_eq_mul_inv,
    moebiusSqDivTotient_apply] using h

private theorem moebiusSqDivTotient_apply_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    moebiusSqDivTotient (p ^ i) =
      if i = 0 then 1 else if i = 1 then ((p : ℝ) - 1)⁻¹ else 0 := by
  rw [moebiusSqDivTotient_apply, moebius_sq_apply_prime_pow hp]
  rcases i with _ | _ | i
  · simp
  · simp [Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  · simp

private theorem moebiusDivId_apply_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    moebiusDivId (p ^ j) = if j = 0 then 1 else if j = 1 then -(p : ℝ)⁻¹ else 0 := by
  rw [moebiusDivId_apply]
  rcases j with _ | _ | j
  · simp
  · simp [moebius_apply_prime hp, neg_div]
  · simp [moebius_apply_prime_pow hp]

/-- The kernel at a prime power, as the convolution of its two factors along the exponents. -/
private theorem squarefreeTotientKernel_apply_prime_pow_eq_sum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    squarefreeTotientKernel (p ^ k) =
      ∑ i ∈ range (k + 1), moebiusSqDivTotient (p ^ i) * moebiusDivId (p ^ (k - i)) := by
  rw [squarefreeTotientKernel, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b ↦ moebiusSqDivTotient a * moebiusDivId b),
    Nat.sum_divisors_prime_pow hp]
  exact sum_congr rfl fun i hi ↦ by
    rw [Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hi)) hp.pos]

/-- `h(p) = 1 / (p (p - 1))`. -/
theorem squarefreeTotientKernel_apply_prime {p : ℕ} (hp : p.Prime) :
    squarefreeTotientKernel p = 1 / ((p : ℝ) * (p - 1)) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.one_lt.ne')
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h := squarefreeTotientKernel_apply_prime_pow_eq_sum hp 1
  rw [pow_one] at h
  rw [h]
  simp [sum_range_succ, moebiusSqDivTotient_apply_prime_pow hp, moebiusDivId_apply_prime_pow hp]
  field_simp
  ring

/-- `h(p²) = -1 / (p (p - 1))`. -/
theorem squarefreeTotientKernel_apply_prime_sq {p : ℕ} (hp : p.Prime) :
    squarefreeTotientKernel (p ^ 2) = -(1 / ((p : ℝ) * (p - 1))) := by
  rw [squarefreeTotientKernel_apply_prime_pow_eq_sum hp]
  simp [sum_range_succ, moebiusSqDivTotient_apply_prime_pow hp, moebiusDivId_apply_prime_pow hp,
    mul_comm]

/-- `h(p ^ k) = 0` for `k ≥ 3`: the kernel is supported on the cubefree integers. -/
theorem squarefreeTotientKernel_apply_prime_pow_of_three_le {p k : ℕ} (hp : p.Prime)
    (hk : 3 ≤ k) : squarefreeTotientKernel (p ^ k) = 0 := by
  rw [squarefreeTotientKernel_apply_prime_pow_eq_sum hp]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [moebiusSqDivTotient_apply_prime_pow hp, moebiusDivId_apply_prime_pow hp]
  have := mem_range.mp hi
  split_ifs <;> first | omega | simp

/-- The local factor `∑ₑ h(p ^ e) = 1 + h(p) + h(p²)` is `1`. -/
private theorem tsum_squarefreeTotientKernel_prime_pow {p : ℕ} (hp : p.Prime) :
    ∑' e, squarefreeTotientKernel (p ^ e) = 1 := by
  rw [tsum_eq_sum (s := range 3) fun e he ↦
    squarefreeTotientKernel_apply_prime_pow_of_three_le hp (by simp at he; omega)]
  simp [sum_range_succ, squarefreeTotientKernel_apply_prime hp,
    squarefreeTotientKernel_apply_prime_sq hp, isMultiplicative_squarefreeTotientKernel.map_one]

/-- The derivative of the local factor: `∑ₑ e h(p ^ e) log p = -log p / (p (p - 1))`. -/
private theorem hasSum_squarefreeTotientKernel_prime_pow_mul_log {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ ↦ squarefreeTotientKernel (p ^ e) * (e * Real.log p))
      (-(Real.log p / ((p : ℝ) * (p - 1)))) := by
  have h : HasSum (fun e : ℕ ↦ squarefreeTotientKernel (p ^ e) * (e * Real.log p))
      (∑ e ∈ range 3, squarefreeTotientKernel (p ^ e) * (e * Real.log p)) :=
    hasSum_sum_of_ne_finset_zero fun e he ↦ by
      rw [squarefreeTotientKernel_apply_prime_pow_of_three_le hp (by simp at he; omega), zero_mul]
  have hval : ∑ e ∈ range 3, squarefreeTotientKernel (p ^ e) * (e * Real.log p) =
      -(Real.log p / ((p : ℝ) * (p - 1))) := by
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one,
      squarefreeTotientKernel_apply_prime hp, squarefreeTotientKernel_apply_prime_sq hp]
    push_cast
    ring
  rwa [hval] at h

/-! ### The sum as a weighted sum of harmonic numbers -/

/-- `∑_{q ≤ N} μ(q)² / φ(q) = ∑_{d ≤ N} h(d) H(⌊N / d⌋)`, with `H` the harmonic numbers. -/
theorem sum_Icc_moebius_sq_div_totient_eq_sum_mul_harmonic (N : ℕ) :
    ∑ q ∈ Icc 1 N, (μ q : ℝ) ^ 2 / φ q =
      ∑ d ∈ Icc 1 N, squarefreeTotientKernel d * harmonic (N / d) := by
  have hIoc (M : ℕ) : Ioc 0 M = Icc 1 M := by ext; simp [Nat.lt_iff_add_one_le]
  have h := sum_Ioc_mul_eq_sum_sum squarefreeTotientKernel invId N
  simp only [ArithmeticFunction.mul_apply, invId_apply, ← div_eq_mul_inv,
    sum_divisorsAntidiagonal_squarefreeTotientKernel_div, hIoc] at h
  rw [h]
  simp [harmonic_eq_sum_Icc]

/-! ### Absolute convergence -/

/-- `∑ |h(d)| d ^ σ` converges for every `σ < 1 / 2`. The square-supported values
`|h(p²)| p ^ (2σ) = p ^ (2σ) / (p (p - 1))` limit the range to `σ < 1 / 2`. -/
theorem summable_abs_squarefreeTotientKernel_mul_rpow {σ : ℝ} (hσ : σ < 1 / 2) :
    Summable fun d : ℕ ↦ |squarefreeTotientKernel d| * (d : ℝ) ^ σ := by
  set h := squarefreeTotientKernel
  have hmult := isMultiplicative_squarefreeTotientKernel
  have hmul : ∀ {m n : ℕ}, m.Coprime n →
      |h (m * n)| * ((m * n : ℕ) : ℝ) ^ σ = |h m| * (m : ℝ) ^ σ * (|h n| * (n : ℝ) ^ σ) :=
    fun hmn ↦ by
      rw [hmult.map_mul_of_coprime hmn, abs_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
  have hvanish {p e : ℕ} (hp : p.Prime) (he : e ∉ range 3) :
      |h (p ^ e)| * ((p ^ e : ℕ) : ℝ) ^ σ = 0 := by
    rw [squarefreeTotientKernel_apply_prime_pow_of_three_le hp (by simp at he; omega), abs_zero,
      zero_mul]
  refine summable_of_summable_primes_tsum_pow_succ (fun n ↦ by positivity)
    (by simp [h, hmult.map_one]) hmul (fun hp ↦ summable_of_ne_finset_zero fun e he ↦
      hvanish hp he) ?_
  -- At a prime the local sum is `(p ^ σ + p ^ (2σ)) / (p (p - 1))`,
  -- at most `2 p ^ (σ - 2) + 2 p ^ (2σ - 2)`.
  have hmaj : Summable fun p : Nat.Primes ↦
      2 * ((p : ℕ) : ℝ) ^ (σ - 2) + 2 * ((p : ℕ) : ℝ) ^ (2 * σ - 2) :=
    ((Nat.Primes.summable_rpow.2 (by linarith)).mul_left 2).add
      ((Nat.Primes.summable_rpow.2 (by linarith)).mul_left 2)
  refine hmaj.of_nonneg_of_le (fun p ↦ tsum_nonneg fun e ↦ by positivity) fun p ↦ ?_
  have hp := p.prop
  have hq2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp.two_le
  set q : ℝ := ((p : ℕ) : ℝ)
  have hq0 : 0 < q := by linarith
  have hpos : 0 < 1 / (q * (q - 1)) := by
    have : 0 < q * (q - 1) := by nlinarith
    positivity
  rw [tsum_eq_sum (s := range 2) fun e he ↦ hvanish hp (by simp at he ⊢; omega)]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_one]
  rw [squarefreeTotientKernel_apply_prime hp, squarefreeTotientKernel_apply_prime_sq hp,
    abs_neg, abs_of_pos hpos, Nat.cast_pow, ← Real.rpow_natCast q 2,
    ← Real.rpow_mul hq0.le]
  have hinv : 1 / (q * (q - 1)) ≤ 2 * q ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hq0.le, Real.rpow_two, ← div_eq_mul_inv, div_le_div_iff₀ (by nlinarith)
      (by positivity)]
    nlinarith
  have hsub (t : ℝ) : q ^ (t - 2) = q ^ t * q ^ (-2 : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hq0]
  rw [hsub, hsub, (by norm_num : ((2 : ℕ) : ℝ) * σ = 2 * σ)]
  nlinarith [Real.rpow_pos_of_pos hq0 σ, Real.rpow_pos_of_pos hq0 (2 * σ),
    Real.rpow_pos_of_pos hq0 (-2)]

private theorem summable_norm_squarefreeTotientKernel :
    Summable fun d : ℕ ↦ ‖squarefreeTotientKernel d‖ :=
  (summable_abs_squarefreeTotientKernel_mul_rpow (σ := 0) (by norm_num)).congr fun d ↦ by
    rw [Real.rpow_zero, mul_one, Real.norm_eq_abs]

private theorem summable_norm_squarefreeTotientKernel_mul_log :
    Summable fun d : ℕ ↦ ‖squarefreeTotientKernel d * Real.log d‖ := by
  refine ((summable_abs_squarefreeTotientKernel_mul_rpow (σ := 1 / 4) (by norm_num)).mul_left 4
    ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun d ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg d)]
  have := Real.log_le_rpow_div (Nat.cast_nonneg d) (by norm_num : (0 : ℝ) < 1 / 4)
  nlinarith [abs_nonneg (squarefreeTotientKernel d)]

/-! ### The kernel series -/

/-- `∑ h(d) = 1`: every Euler factor `1 + h(p) + h(p²)` equals `1`. -/
theorem tsum_squarefreeTotientKernel : ∑' d, squarefreeTotientKernel d = 1 := by
  rw [← isMultiplicative_squarefreeTotientKernel.eulerProduct_tprod
    summable_norm_squarefreeTotientKernel]
  exact (tprod_congr fun p : Nat.Primes ↦ tsum_squarefreeTotientKernel_prime_pow p.prop).trans
    tprod_one

private theorem summable_norm_squarefreeTotientKernel_prime_pow {p : ℕ} (hp : p.Prime) :
    Summable fun e : ℕ ↦ ‖squarefreeTotientKernel (p ^ e)‖ :=
  summable_of_ne_finset_zero (s := range 3) fun e he ↦ by
    rw [squarefreeTotientKernel_apply_prime_pow_of_three_le hp (by simp at he; omega), norm_zero]

/-- Adjoining a prime `p ∉ s` to the set of allowed prime factors adds `-log p / (p (p - 1))` to
`∑ h(m) log m`: write `m = p ^ e m'` and `log m = e log p + log m'`. -/
private theorem hasSum_factoredNumbers_insert_squarefreeTotientKernel_mul_log {s : Finset ℕ}
    {p : ℕ} (hpp : p.Prime) (hp : p ∉ s) {L : ℝ}
    (ih : HasSum (fun m : Nat.factoredNumbers s ↦ squarefreeTotientKernel m * Real.log m) L) :
    HasSum (fun m : Nat.factoredNumbers (insert p s) ↦ squarefreeTotientKernel m * Real.log m)
      (-(Real.log p / ((p : ℝ) * (p - 1))) + L) := by
  have hmul : ∀ {m n : ℕ}, m.Coprime n →
      squarefreeTotientKernel (m * n) = squarefreeTotientKernel m * squarefreeTotientKernel n :=
    isMultiplicative_squarefreeTotientKernel.map_mul_of_coprime
  rw [← (Nat.equivProdNatFactoredNumbers hpp hp).hasSum_iff, Function.comp_def]
  have hS := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    isMultiplicative_squarefreeTotientKernel.map_one hmul
    summable_norm_squarefreeTotientKernel_prime_pow s
  have hhasS : HasSum (fun m : Nat.factoredNumbers s ↦ squarefreeTotientKernel m) 1 := by
    have h := hS.2
    rwa [prod_eq_one fun q hq ↦ tsum_squarefreeTotientKernel_prime_pow (mem_filter.mp hq).2]
      at h
  have hfinite : HasSum (fun e : ℕ ↦ squarefreeTotientKernel (p ^ e)) 1 := by
    rw [← tsum_squarefreeTotientKernel_prime_pow hpp]
    exact (summable_norm_squarefreeTotientKernel_prime_pow hpp).of_norm.hasSum
  have hlocLog : Summable fun e : ℕ ↦ ‖squarefreeTotientKernel (p ^ e) * (e * Real.log p)‖ :=
    summable_of_ne_finset_zero (s := range 3) fun e he ↦ by
      rw [squarefreeTotientKernel_apply_prime_pow_of_three_le hpp (by simp at he; omega),
        zero_mul, norm_zero]
  have hA : HasSum (fun x : ℕ × Nat.factoredNumbers s ↦
      squarefreeTotientKernel (p ^ x.1) * (x.1 * Real.log p) * squarefreeTotientKernel x.2)
      (-(Real.log p / ((p : ℝ) * (p - 1))) * 1) := by
    apply (hasSum_squarefreeTotientKernel_prime_pow_mul_log hpp).mul hhasS
    exact summable_mul_of_summable_norm
      (f := fun e : ℕ ↦ squarefreeTotientKernel (p ^ e) * (e * Real.log p))
      (g := fun m : Nat.factoredNumbers s ↦ squarefreeTotientKernel m) hlocLog hS.1
  have hB : HasSum (fun x : ℕ × Nat.factoredNumbers s ↦
      squarefreeTotientKernel (p ^ x.1) * (squarefreeTotientKernel x.2 * Real.log x.2))
      (1 * L) := by
    apply hfinite.mul ih
    exact summable_mul_of_summable_norm
      (f := fun e : ℕ ↦ squarefreeTotientKernel (p ^ e))
      (g := fun m : Nat.factoredNumbers s ↦ squarefreeTotientKernel m * Real.log m)
      (summable_norm_squarefreeTotientKernel_prime_pow hpp)
      (summable_norm_squarefreeTotientKernel_mul_log.subtype _)
  rw [mul_one] at hA
  rw [one_mul] at hB
  refine (hA.add hB).congr_fun fun x ↦ ?_
  have hm0 : ((x.2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mem_factoredNumbers.mp x.2.prop).1
  have hp0 : ((p : ℕ) : ℝ) ^ x.1 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpp.ne_zero)
  rw [Nat.equivProdNatFactoredNumbers_apply', Nat.factoredNumbers.map_prime_pow_mul hmul hpp hp,
    Nat.cast_mul, Nat.cast_pow, Real.log_mul hp0 hm0, Real.log_pow]
  ring

/-- Over the integers whose prime factors lie in a finite set `s`, `∑ h(m) log m` is
`-∑_{p ∈ s} log p / (p (p - 1))`. -/
private theorem hasSum_factoredNumbers_squarefreeTotientKernel_mul_log (s : Finset ℕ) :
    HasSum (fun m : Nat.factoredNumbers s ↦ squarefreeTotientKernel m * Real.log m)
      (∑ p ∈ s with p.Prime, -(Real.log p / ((p : ℝ) * (p - 1)))) := by
  induction s using Finset.induction with
  | empty =>
    rw [Nat.factoredNumbers_empty, filter_empty, sum_empty]
    convert hasSum_zero with m
    rw [show (m : ℕ) = 1 from m.prop, Nat.cast_one, Real.log_one, mul_zero]
  | insert p s hp ih =>
    rw [filter_insert]
    split_ifs with hpp
    · rw [sum_insert (mt (mem_of_mem_filter p) hp)]
      exact hasSum_factoredNumbers_insert_squarefreeTotientKernel_mul_log hpp hp ih
    · rwa [Nat.factoredNumbers_insert s hpp]

/-- `∑ h(d) log d = -∑_p log p / (p (p - 1))`: the derivative of the Euler factors of
`∑ h(d) d ^ (-s)` at `s = 0`. -/
theorem tsum_squarefreeTotientKernel_mul_log :
    ∑' d, squarefreeTotientKernel d * Real.log d =
      -∑' p : Nat.Primes, Real.log p / ((p : ℝ) * (p - 1)) := by
  set c : ℕ → ℝ := fun p ↦ -(Real.log p / ((p : ℝ) * (p - 1)))
  -- The primes' series converges: `log p / (p (p - 1)) ≤ 2 p ^ (-3 / 2)`.
  have hc : Summable fun p : Nat.Primes ↦ c p := by
    refine Summable.neg (((Nat.Primes.summable_rpow (r := -3 / 2)).2 (by norm_num)).mul_left 4
      |>.of_nonneg_of_le (fun p ↦ ?_) fun p ↦ ?_)
    · have : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
      exact div_nonneg (Real.log_nonneg this.le) (mul_nonneg (by linarith) (by linarith))
    · have hq2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
      set q : ℝ := ((p : ℕ) : ℝ)
      have hq0 : 0 < q := by linarith
      have hlog : Real.log q ≤ q ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hq0.le (by norm_num)
      have hsplit : q ^ (-3 / 2 : ℝ) * (q * q) = q ^ (1 / 2 : ℝ) := by
        rw [show q * q = q ^ (2 : ℝ) by rw [Real.rpow_two]; ring, ← Real.rpow_add hq0]
        norm_num
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith [mul_nonneg (Real.rpow_pos_of_pos hq0 (-3 / 2 : ℝ)).le
        (mul_nonneg hq0.le (sub_nonneg.2 hq2))]
  have hcN : HasSum ({p : ℕ | p.Prime}.indicator c) (∑' p : Nat.Primes, c p) :=
    hasSum_subtype_iff_indicator.mp hc.hasSum
  -- Both series are limits of the partial sums `∑_{p < N} c p`.
  have hlim : Filter.Tendsto (fun N : ℕ ↦ ∑ p ∈ N.primesBelow, c p) Filter.atTop
      (nhds (∑' d, squarefreeTotientKernel d * Real.log d)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := EulerProduct.norm_tsum_factoredNumbers_sub_tsum_lt
      summable_norm_squarefreeTotientKernel_mul_log.of_norm (by simp) hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hsub : N₀.primesBelow ⊆ N.primesBelow := fun p hp ↦
      Nat.mem_primesBelow.mpr ⟨(Nat.lt_of_mem_primesBelow hp).trans_le hN,
        Nat.prime_of_mem_primesBelow hp⟩
    have := hN₀ _ hsub
    rw [(hasSum_factoredNumbers_squarefreeTotientKernel_mul_log _).tsum_eq,
      filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primesBelow hp] at this
    rwa [dist_eq_norm, norm_sub_rev]
  have hpart : Filter.Tendsto (fun N : ℕ ↦ ∑ p ∈ N.primesBelow, c p) Filter.atTop
      (nhds (∑' p : Nat.Primes, c p)) := by
    convert hcN.tendsto_sum_nat using 2 with N
    simp only [Nat.primesBelow, sum_filter, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [tendsto_nhds_unique hlim hpart, tsum_neg]

/-! ### The exact form of the diagonal sum -/

/-- **The exact form of the squarefree reciprocal-totient sum.** For every real `u > 0`,
`∑_{1 ≤ q ≤ u} μ(q)² / φ(q) = log u + γ + ∑_p log p / (p (p - 1)) + R₁(u) + R₂(u)`, with the tail
`R₁(u) = ∑_{d > u} h(d) (log (d / u) - γ)` of the kernel series, written here with
`d = n + ⌊u⌋ + 1`, and `R₂(u) = ∑_{d ≤ u} h(d) (H(⌊u / d⌋) - log (u / d) - γ)`, where `h` is
`TauCeti.squarefreeTotientKernel`, `H` the harmonic numbers and `γ` Euler's constant. -/
theorem sum_Icc_moebius_sq_div_totient_eq {u : ℝ} (hu : 0 < u) :
    ∑ q ∈ Icc 1 ⌊u⌋₊, (μ q : ℝ) ^ 2 / φ q =
      Real.log u + Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, Real.log p / ((p : ℝ) * (p - 1)) +
        ∑' n : ℕ, squarefreeTotientKernel (n + (⌊u⌋₊ + 1)) *
          (Real.log (((n + (⌊u⌋₊ + 1) : ℕ) : ℝ) / u) - Real.eulerMascheroniConstant) +
        ∑ d ∈ Icc 1 ⌊u⌋₊, squarefreeTotientKernel d *
          (harmonic ⌊u / d⌋₊ - Real.log (u / d) - Real.eulerMascheroniConstant) := by
  set h := squarefreeTotientKernel
  set γ := Real.eulerMascheroniConstant
  set N := ⌊u⌋₊
  have hs₀ : Summable h := summable_norm_squarefreeTotientKernel.of_norm
  have hs₁ : Summable fun d : ℕ ↦ h d * Real.log d :=
    summable_norm_squarefreeTotientKernel_mul_log.of_norm
  -- Split each series at `N`; the term at `d = 0` vanishes.
  have hsplit {f : ℕ → ℝ} (hf : Summable f) (hf₀ : f 0 = 0) :
      ∑' d, f d = ∑ d ∈ Icc 1 N, f d + ∑' n, f (n + (N + 1)) := by
    rw [← hf.sum_add_tsum_nat_add (N + 1), range_eq_Ico,
      sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), hf₀]
    simp only [zero_add, Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
  have h₀ := hsplit hs₀ (by simp [h])
  have h₁ := hsplit hs₁ (by simp)
  rw [tsum_squarefreeTotientKernel] at h₀
  rw [tsum_squarefreeTotientKernel_mul_log] at h₁
  have ht₀ : Summable fun n ↦ h (n + (N + 1)) := (summable_nat_add_iff (N + 1)).2 hs₀
  have ht₁ : Summable fun n ↦ h (n + (N + 1)) * Real.log ((n + (N + 1) : ℕ) : ℝ) :=
    (summable_nat_add_iff (N + 1) (f := fun d : ℕ ↦ h d * Real.log d)).2 hs₁
  -- The tail, expanded with `log (d / u) = log d - log u`.
  have htail : ∑' n : ℕ, h (n + (N + 1)) * (Real.log (((n + (N + 1) : ℕ) : ℝ) / u) - γ) =
      ∑' n, h (n + (N + 1)) * Real.log ((n + (N + 1) : ℕ) : ℝ) -
        (Real.log u + γ) * ∑' n, h (n + (N + 1)) := by
    rw [← tsum_mul_left, ← ht₁.tsum_sub (ht₀.mul_left _)]
    refine tsum_congr fun n ↦ ?_
    rw [Real.log_div (by positivity) hu.ne']
    ring
  -- The head, expanded with `H(⌊u / d⌋) = log u - log d + γ + (H(⌊u / d⌋) - log (u / d) - γ)`.
  have hhead : ∑ q ∈ Icc 1 N, (μ q : ℝ) ^ 2 / φ q =
      (Real.log u + γ) * ∑ d ∈ Icc 1 N, h d - ∑ d ∈ Icc 1 N, h d * Real.log d +
        ∑ d ∈ Icc 1 N, h d * (harmonic ⌊u / d⌋₊ - Real.log (u / d) - γ) := by
    rw [sum_Icc_moebius_sq_div_totient_eq_sum_mul_harmonic, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hd).1)
    rw [Nat.floor_div_natCast, Real.log_div hu.ne' hd0]
    ring
  rw [hhead, htail]
  linear_combination -(Real.log u + γ) * h₀ + h₁

end TauCeti
