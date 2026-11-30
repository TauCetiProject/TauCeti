/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.SumPrimeReciprocals
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
import TauCeti.NumberTheory.ArithmeticFunction.Wintner.Basic
import TauCeti.NumberTheory.EulerProduct.Squarefree
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# The mean value of a product over prime divisors

Let `h` be a function on the primes with `‖h(p)‖ ≤ K / p`, and put `a(t) = ∏_{p ∣ t} (1 + h(p))`.
Then `a` has the mean value `C = ∏_p (1 + h(p) / p)`, with a square-root error term whose constant
depends only on `K`:

`‖∑_{1 ≤ t ≤ x} a(t) - x C‖ ≤ B √x` for every real `x ≥ 0`.

The function `a` is the divisor sum of the multiplicative function `g(d) = μ(d) ∏_{p ∣ d} (-h(p))`,
which is supported on the squarefree integers and equals `∏_{p ∣ d} h(p)` there: this is Mathlib's
expansion `ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub`. For squarefree `d` one
has `‖g(d)‖ ≤ K ^ ω(d) / d`, so `∑_d ‖g(d)‖ / √d` converges, with a bound depending only on `K`,
and the mean value estimate for divisor sums
(`TauCeti.norm_sum_Ioc_mul_zeta_sub_mul_tsum_le`) applies. The constant `∑_d g(d) / d` is the
Euler product `C`.

Taking `h(p) = (1 + f(p)) ^ n - 1` for a function `f` with `‖f(p)‖ ≤ c / p` gives the mean value of
`∏_{p ∣ t} (1 + f(p)) ^ n`, with a constant depending only on `n` and `c`.

## Main results

* `TauCeti.summable_norm_div_primes_of_norm_le_div`,
  `TauCeti.multipliable_one_add_div_primes_of_norm_le_div`: the Euler product
  `∏_p (1 + h(p) / p)` converges absolutely when `‖h(p)‖ ≤ K / p`; likewise
  `TauCeti.summable_norm_one_add_pow_sub_one_div_primes` and
  `TauCeti.multipliable_one_add_pow_sub_one_div_primes` for the constant of the second estimate.
* `TauCeti.exists_norm_sum_Ioc_prod_primeFactors_one_add_sub_le`: the mean value estimate for
  `∏_{p ∣ t} (1 + h(p))`.
* `TauCeti.exists_norm_sum_Ioc_prod_primeFactors_one_add_pow_sub_le`: the mean value estimate for
  `∏_{p ∣ t} (1 + f(p)) ^ n`.

## References

* A. N. Skorobogatov and E. Sofos, *Schinzel Hypothesis on average and rational points*,
  Invent. Math. 231 (2023), Lemma 4.3 and its proof, pp. 705–706.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.Omega
  ArithmeticFunction.omega

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The arithmetic function `d ↦ μ(d) ∏_{p ∣ d} (-h p)`. It is multiplicative, vanishes off the
squarefree integers, and its value at a squarefree `d` is `∏_{p ∣ d} h p`. -/
private noncomputable def primeDivisorWeight (h : ℕ → 𝕜) : ArithmeticFunction 𝕜 :=
  (μ : ArithmeticFunction 𝕜).pmul (prodPrimeFactors fun p ↦ -h p)

private theorem isMultiplicative_primeDivisorWeight (h : ℕ → 𝕜) :
    (primeDivisorWeight h).IsMultiplicative :=
  isMultiplicative_moebius.intCast.pmul (IsMultiplicative.prodPrimeFactors _)

private theorem primeDivisorWeight_of_squarefree (h : ℕ → 𝕜) {d : ℕ} (hd : Squarefree d) :
    primeDivisorWeight h d = ∏ p ∈ d.primeFactors, h p := by
  have hΩ : Ω d = #d.primeFactors := by
    rw [← (cardDistinctFactors_eq_cardFactors_iff_squarefree hd.ne_zero).2 hd,
      cardDistinctFactors_eq_card_primeFactors]
  -- The two signs `(-1) ^ ω(d)`, from `μ(d)` and from the product of the `-h p`, cancel.
  rw [primeDivisorWeight, pmul_apply, intCoe_apply, prodPrimeFactors_apply hd.ne_zero,
    moebius_apply_of_squarefree hd, hΩ, prod_neg]
  simp [← mul_assoc, ← pow_add]

private theorem primeDivisorWeight_of_not_squarefree (h : ℕ → 𝕜) {d : ℕ} (hd : ¬Squarefree d) :
    primeDivisorWeight h d = 0 := by
  rw [primeDivisorWeight, pmul_apply, intCoe_apply, moebius_eq_zero_of_not_squarefree hd,
    Int.cast_zero, zero_mul]

private theorem primeDivisorWeight_prime (h : ℕ → 𝕜) {p : ℕ} (hp : p.Prime) :
    primeDivisorWeight h p = h p := by
  rw [primeDivisorWeight_of_squarefree h hp.squarefree, hp.primeFactors, prod_singleton]

private theorem primeDivisorWeight_prime_pow (h : ℕ → 𝕜) {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    primeDivisorWeight h (p ^ k) = 0 :=
  primeDivisorWeight_of_not_squarefree h fun hsq ↦ by
    have := (Nat.squarefree_pow_iff hp.ne_one (by omega)).1 hsq
    omega

/-- For `t ≠ 0`, the divisor sum of the weight is `∏_{p ∣ t} (1 + h p)`: Mathlib's expansion
`∏_{p ∣ t} (1 - f p) = ∑_{d ∣ t} μ(d) f(d)` for the multiplicative `f(d) = ∏_{p ∣ d} (-h p)`. -/
private theorem primeDivisorWeight_mul_zeta_apply (h : ℕ → 𝕜) {t : ℕ} (ht : t ≠ 0) :
    (primeDivisorWeight h * ζ) t = ∏ p ∈ t.primeFactors, (1 + h p) := by
  have hexp := IsMultiplicative.prodPrimeFactors_one_sub _
    (IsMultiplicative.prodPrimeFactors fun p ↦ -h p) ht
  rw [coe_mul_zeta_apply]
  simp only [primeDivisorWeight, pmul_apply, intCoe_apply]
  rw [← hexp]
  refine prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [prodPrimeFactors_apply hpp.ne_zero, hpp.primeFactors, prod_singleton, sub_neg_eq_add]

/-- A bound `‖h p‖ ≤ K / p` at the primes forces `K ≥ 0`. -/
private theorem nonneg_of_forall_prime_norm_le_div {h : ℕ → 𝕜} {K : ℝ}
    (hh : ∀ p : ℕ, p.Prime → ‖h p‖ ≤ K / p) : 0 ≤ K := by
  have h2 := (norm_nonneg (h 2)).trans (hh 2 Nat.prime_two)
  rw [Nat.cast_ofNat] at h2
  linarith

/-- If `‖h p‖ ≤ K / p` at the primes, the weight at `d` has norm at most `K ^ ω(d) / d`, where
`ω(d)` is the number of prime divisors of `d`. -/
private theorem norm_primeDivisorWeight_le {h : ℕ → 𝕜} {K : ℝ}
    (hh : ∀ p : ℕ, p.Prime → ‖h p‖ ≤ K / p) (d : ℕ) :
    ‖primeDivisorWeight h d‖ ≤ K ^ #d.primeFactors / d := by
  have hK : 0 ≤ K := nonneg_of_forall_prime_norm_le_div hh
  by_cases hd : Squarefree d
  · rw [primeDivisorWeight_of_squarefree h hd, norm_prod]
    calc ∏ p ∈ d.primeFactors, ‖h p‖ ≤ ∏ p ∈ d.primeFactors, K / p :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
            hh p (Nat.prime_of_mem_primeFactors hp)
      _ = K ^ #d.primeFactors / d := by
          rw [prod_div_distrib, prod_const, ← Nat.cast_prod,
            Nat.prod_primeFactors_of_squarefree hd]
  · rw [primeDivisorWeight_of_not_squarefree h hd, norm_zero]
    positivity

/-- For each `K` there is a bound `B` such that for every `h` with `‖h p‖ ≤ K / p` at the primes,
the series `∑_d ‖w(d)‖ / √d` of the weight `w` converges, with sum at most `B`. -/
private theorem exists_summable_norm_primeDivisorWeight_div_sqrt (K : ℝ) :
    ∃ B : ℝ, ∀ h : ℕ → 𝕜, (∀ p : ℕ, p.Prime → ‖h p‖ ≤ K / p) →
      Summable (fun d : ℕ ↦ ‖primeDivisorWeight h d‖ / √d) ∧
        ∑' d : ℕ, ‖primeDivisorWeight h d‖ / √d ≤ B := by
  obtain ⟨A, -, hA⟩ := exists_pow_card_primeFactors_le_mul_rpow (C := max K 1)
    (le_max_right K 1) (ε := 1 / 4) (by norm_num)
  have hsum : Summable fun d : ℕ ↦ A * (d : ℝ) ^ (-(5 / 4) : ℝ) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left A
  refine ⟨∑' d : ℕ, A * (d : ℝ) ^ (-(5 / 4) : ℝ), fun h hh ↦ ?_⟩
  have hle : ∀ d : ℕ, ‖primeDivisorWeight h d‖ / √d ≤ A * (d : ℝ) ^ (-(5 / 4) : ℝ) := by
    intro d
    rcases d.eq_zero_or_pos with rfl | hd
    · simp
    have hd' : (0 : ℝ) < d := mod_cast hd
    have h1 : ‖primeDivisorWeight h d‖ ≤ A * (d : ℝ) ^ (1 / 4 : ℝ) / d :=
      (norm_primeDivisorWeight_le hh d).trans (div_le_div_of_nonneg_right
        ((pow_le_pow_left₀ (nonneg_of_forall_prime_norm_le_div hh) (le_max_left K 1) _).trans
          (hA d hd.ne')) hd'.le)
    calc ‖primeDivisorWeight h d‖ / √d ≤ A * (d : ℝ) ^ (1 / 4 : ℝ) / d / √d := by gcongr
      _ = A * (d : ℝ) ^ (-(5 / 4) : ℝ) := by
          rw [show (-(5 / 4) : ℝ) = 1 / 4 - 1 - 1 / 2 by norm_num, Real.rpow_sub hd',
            Real.rpow_sub hd', Real.rpow_one, Real.sqrt_eq_rpow]
          ring
  exact ⟨Summable.of_nonneg_of_le (fun d ↦ by positivity) hle hsum,
    Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun d ↦ by positivity) hle hsum) hsum⟩

/-- The Euler product of the mean value: if `∑_d ‖w(d)‖ / √d` converges for the weight `w`, then
`∑_d w(d) / d = ∏_p (1 + h p / p)`. -/
private theorem tsum_primeDivisorWeight_div {h : ℕ → 𝕜}
    (hsum : Summable fun d : ℕ ↦ ‖primeDivisorWeight h d‖ / √d) :
    ∑' d : ℕ, primeDivisorWeight h d / d = ∏' p : Nat.Primes, (1 + h p / p) := by
  have hnorm : Summable fun d : ℕ ↦ ‖primeDivisorWeight h d / (d : 𝕜)‖ :=
    ((summable_inv_smul_of_summable_norm_div_sqrt hsum).norm).congr fun d ↦ by
      rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast, inv_mul_eq_div]
  rw [← EulerProduct.eulerProduct_tprod (f := fun d : ℕ ↦ primeDivisorWeight h d / (d : 𝕜))
    (by simp [(isMultiplicative_primeDivisorWeight h).map_one]) (fun {m n} hmn ↦ by
      rw [(isMultiplicative_primeDivisorWeight h).map_mul_of_coprime hmn, Nat.cast_mul,
        mul_div_mul_comm])
    hnorm (by simp)]
  refine tprod_congr fun p ↦ ?_
  have hlocal := tsum_pow_eq_one_add_of_squarefree
    (g := fun d : ℕ ↦ primeDivisorWeight h d / (d : 𝕜)) (p := (p : ℕ))
    (by simp [(isMultiplicative_primeDivisorWeight h).map_one])
    fun {k} hk ↦ by rw [primeDivisorWeight_prime_pow h p.prop hk, zero_div]
  rw [hlocal, primeDivisorWeight_prime h p.prop]

/-- **Absolute convergence of the Euler product.** If `‖h p‖ ≤ K / p` at the primes, then the
series `∑_p ‖h p / p‖` over the primes converges. -/
theorem summable_norm_div_primes_of_norm_le_div {h : ℕ → 𝕜} {K : ℝ}
    (hh : ∀ p : ℕ, p.Prime → ‖h p‖ ≤ K / p) :
    Summable fun p : Nat.Primes ↦ ‖h p / (p : 𝕜)‖ := by
  have hsum : Summable fun p : Nat.Primes ↦ K * ((p : ℕ) : ℝ) ^ (-2 : ℝ) :=
    (Nat.Primes.summable_rpow.2 (by norm_num)).mul_left K
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  have hp0 : (0 : ℝ) < (p : ℕ) := mod_cast p.prop.pos
  rw [norm_div, RCLike.norm_natCast, Real.rpow_neg hp0.le, Real.rpow_two]
  calc ‖h p‖ / (p : ℕ) ≤ K / (p : ℕ) / (p : ℕ) :=
        div_le_div_of_nonneg_right (hh p p.prop) hp0.le
    _ = K * (((p : ℕ) : ℝ) ^ 2)⁻¹ := by
        field_simp

/-- If `‖h p‖ ≤ K / p` at the primes, the Euler product `∏_p (1 + h p / p)` over the primes
converges. -/
theorem multipliable_one_add_div_primes_of_norm_le_div {h : ℕ → 𝕜} {K : ℝ}
    (hh : ∀ p : ℕ, p.Prime → ‖h p‖ ≤ K / p) :
    Multipliable fun p : Nat.Primes ↦ 1 + h p / (p : 𝕜) :=
  multipliable_one_add_of_summable (summable_norm_div_primes_of_norm_le_div hh)

/-- If `‖f p‖ ≤ c / p` at the primes, then `‖(1 + f p) ^ n - 1‖ ≤ n c exp (n c) / p` at every
prime `p`. -/
theorem norm_one_add_pow_sub_one_le_div_of_prime (n : ℕ) {f : ℕ → 𝕜} {c : ℝ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ c / p) {p : ℕ} (hp : p.Prime) :
    ‖(1 + f p) ^ n - 1‖ ≤ n * c * Real.exp (n * c) / p := by
  have hc : 0 ≤ c := nonneg_of_forall_prime_norm_le_div hf
  have hp1 : (1 : ℝ) ≤ p := mod_cast hp.one_le
  have hfc : ‖f p‖ ≤ c := (hf p hp).trans (div_le_self hc hp1)
  calc ‖(1 + f p) ^ n - 1‖ ≤ n * ‖f p‖ * Real.exp (n * ‖f p‖) :=
        norm_one_add_pow_sub_one_le_mul_exp (f p) n
    _ ≤ n * (c / p) * Real.exp (n * c) := by gcongr; exact hf p hp
    _ = n * c * Real.exp (n * c) / p := by ring

/-- If `‖f p‖ ≤ c / p` at the primes, then the series `∑_p ‖((1 + f p) ^ n - 1) / p‖` over the
primes converges: the Euler product `∏_p (1 + ((1 + f p) ^ n - 1) / p)` converges absolutely. -/
theorem summable_norm_one_add_pow_sub_one_div_primes (n : ℕ) {f : ℕ → 𝕜} {c : ℝ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ c / p) :
    Summable fun p : Nat.Primes ↦ ‖((1 + f p) ^ n - 1) / (p : 𝕜)‖ :=
  summable_norm_div_primes_of_norm_le_div (h := fun p ↦ (1 + f p) ^ n - 1) fun _ hp ↦
    norm_one_add_pow_sub_one_le_div_of_prime n hf hp

/-- If `‖f p‖ ≤ c / p` at the primes, the Euler product `∏_p (1 + ((1 + f p) ^ n - 1) / p)` over
the primes converges. -/
theorem multipliable_one_add_pow_sub_one_div_primes (n : ℕ) {f : ℕ → 𝕜} {c : ℝ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ c / p) :
    Multipliable fun p : Nat.Primes ↦ 1 + ((1 + f p) ^ n - 1) / (p : 𝕜) :=
  multipliable_one_add_of_summable (summable_norm_one_add_pow_sub_one_div_primes n hf)

/-- **The mean value of a product over prime divisors.** For each `K` there is a constant `B`
such that for every `h` with `‖h p‖ ≤ K / p` at the primes and every real `x ≥ 0`,
`‖∑_{1 ≤ t ≤ x} ∏_{p ∣ t} (1 + h p) - x ∏_p (1 + h p / p)‖ ≤ B √x`. -/
theorem exists_norm_sum_Ioc_prod_primeFactors_one_add_sub_le (K : ℝ) :
    ∃ B : ℝ, ∀ h : ℕ → 𝕜, (∀ p : ℕ, p.Prime → ‖h p‖ ≤ K / p) → ∀ x : ℝ, 0 ≤ x →
      ‖∑ t ∈ Ioc 0 ⌊x⌋₊, ∏ p ∈ t.primeFactors, (1 + h p) -
          x * ∏' p : Nat.Primes, (1 + h p / p)‖ ≤ B * √x := by
  obtain ⟨B, hB⟩ := exists_summable_norm_primeDivisorWeight_div_sqrt (𝕜 := 𝕜) K
  refine ⟨B, fun h hh x hx ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hB h hh
  have key := norm_sum_Ioc_mul_zeta_sub_mul_tsum_le hsum hx
  rw [sum_congr rfl fun t ht ↦ primeDivisorWeight_mul_zeta_apply h (mem_Ioc.1 ht).1.ne',
    tsum_primeDivisorWeight_div hsum] at key
  calc _ ≤ √x * ∑' d : ℕ, ‖primeDivisorWeight h d‖ / √d := key
    _ ≤ B * √x := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg x)

/-- **The mean value of `∏_{p ∣ t} (1 + f p) ^ n`.** For each natural number `n` and real `c`
there is a constant `B` such that for every `f` with `‖f p‖ ≤ c / p` at the primes and every
real `x ≥ 0`,
`‖∑_{1 ≤ t ≤ x} ∏_{p ∣ t} (1 + f p) ^ n - x ∏_p (1 + ((1 + f p) ^ n - 1) / p)‖ ≤ B √x`. -/
theorem exists_norm_sum_Ioc_prod_primeFactors_one_add_pow_sub_le (n : ℕ) (c : ℝ) :
    ∃ B : ℝ, ∀ f : ℕ → 𝕜, (∀ p : ℕ, p.Prime → ‖f p‖ ≤ c / p) → ∀ x : ℝ, 0 ≤ x →
      ‖∑ t ∈ Ioc 0 ⌊x⌋₊, ∏ p ∈ t.primeFactors, (1 + f p) ^ n -
          x * ∏' p : Nat.Primes, (1 + ((1 + f p) ^ n - 1) / p)‖ ≤ B * √x := by
  obtain ⟨B, hB⟩ := exists_norm_sum_Ioc_prod_primeFactors_one_add_sub_le (𝕜 := 𝕜)
    (n * c * Real.exp (n * c))
  refine ⟨B, fun f hf x hx ↦ ?_⟩
  simpa only [add_sub_cancel] using hB (fun p ↦ (1 + f p) ^ n - 1)
    (fun _ hp ↦ norm_one_add_pow_sub_one_le_div_of_prime n hf hp) x hx

/-! ### Examples -/

/-- For `n = 0` the product over prime divisors is `1` and so is the constant: the estimate then
compares `⌊x⌋` with `x`. -/
example (f : ℕ → ℝ) (t : ℕ) :
    ∏ p ∈ t.primeFactors, (1 + f p) ^ 0 = 1 ∧
      ∏' p : Nat.Primes, (1 + ((1 + f p) ^ 0 - 1) / (p : ℝ)) = 1 := by
  simp

/-- For `n = 1`, `f(2) = 1 / 2` and `f(p) = 0` at the odd primes, the Euler factor of the constant
is `1 + (1 / 2) / 2 = 5 / 4` at `2` and `1` at an odd prime such as `3`, so the constant is
`5 / 4`. -/
example : (1 + (if (2 : ℕ) = 2 then (1 / 2 : ℝ) else 0) / (2 : ℕ)) = 5 / 4 ∧
    (1 + (if (3 : ℕ) = 2 then (1 / 2 : ℝ) else 0) / (3 : ℕ)) = 1 := by
  norm_num

/-- With the same `f`, the product over the prime divisors of `2` is `1 + 1 / 2 = 3 / 2`. -/
example : ∏ p ∈ (2 : ℕ).primeFactors, (1 + if p = 2 then (1 / 2 : ℝ) else 0) = 3 / 2 := by
  rw [Nat.prime_two.primeFactors, prod_singleton]
  norm_num

end TauCeti
