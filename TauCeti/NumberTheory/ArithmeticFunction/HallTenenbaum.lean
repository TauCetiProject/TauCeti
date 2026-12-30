/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Prime.Int
import TauCeti.NumberTheory.EulerProduct.Summable
import TauCeti.NumberTheory.PrimeCounting.PrimePowers

/-!
# Upper bounds for partial sums of nonnegative multiplicative functions

Let `f` be a nonnegative multiplicative function. If
`∑_{q ≤ y, q a prime power} f(q) log q ≤ A y` for `1 ≤ y ≤ x`, then

`(∑_{n ≤ x} f(n)) log x ≤ (A + 1) x ∑_{n ≤ x} f(n) / n`.

The proof writes `log n` as the sum of `log q` over the prime powers `q` exactly dividing `n`,
so that `f(n) log n ≤ ∑_{n = m q} f(m) f(q) log q`, and adds `log (x / n) ≤ x / n`.

If the values of `f` at the prime powers are at most `k`, the hypothesis holds with `A` depending
only on `k` by Chebyshev's bound, and the logarithmic sum on the right is at most a constant times
`exp (∑_{p ≤ x} f(p) / p)`. This gives

`(∑_{n ≤ x} f(n)) log x ≤ C x exp (∑_{p ≤ x} f(p) / p)`

with `C` depending only on `k`. For the indicator function of a set of integers defined by
conditions on their prime factors, the right side is of the expected order of magnitude.

## Main results

* `ArithmeticFunction.IsMultiplicative.sum_Ioc_mul_log_le`: the first bound.
* `TauCeti.exists_pos_sum_Ioc_div_le_mul_exp`: the bound
  `∑_{n ≤ N} f(n) / n ≤ C exp (∑_{p ≤ N} f(p) / p)`.
* `TauCeti.exists_pos_sum_Ioc_mul_log_le_mul_exp`: the second bound.

## References

* R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge Tracts in Mathematics 90 (1988), Theorem 01.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Theorem III.3.5.
-/

public section

open Finset

namespace ArithmeticFunction

variable {f : ArithmeticFunction ℝ}

/-- The arithmetic function `q ↦ f(q) log q` on the prime powers, extended by `0`. -/
private noncomputable def primePowLog (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun q ↦ if IsPrimePow q then f q * Real.log q else 0, by simp⟩

private theorem primePowLog_apply (f : ArithmeticFunction ℝ) (q : ℕ) :
    primePowLog f q = if IsPrimePow q then f q * Real.log q else 0 := rfl

private theorem primePowLog_nonneg (hf₀ : ∀ n, 0 ≤ f n) (q : ℕ) : 0 ≤ primePowLog f q := by
  rw [primePowLog_apply]
  split_ifs
  · exact mul_nonneg (hf₀ q) (Real.log_natCast_nonneg q)
  · exact le_rfl

/-- Splitting `log n` over the prime powers exactly dividing `n`. -/
private theorem IsMultiplicative.mul_log_le (hf : f.IsMultiplicative) (hf₀ : ∀ n, 0 ≤ f n)
    (n : ℕ) : f n * Real.log n ≤ (f * primePowLog f) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hv {p : ℕ} (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization])
  have hinj : Set.InjOn (fun p ↦ p ^ n.factorization p) n.primeFactors := fun p hp q hq h ↦
    ((Nat.prime_of_mem_primeFactors hp).pow_inj' (Nat.prime_of_mem_primeFactors hq)
      (hv hp) (hv hq) h).1
  have hterm (p : ℕ) (hp : p ∈ n.primeFactors) :
      f n * (n.factorization p * Real.log p) =
        f (n / p ^ n.factorization p) * primePowLog f (p ^ n.factorization p) := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hsplit : f n = f (p ^ n.factorization p) * f (n / p ^ n.factorization p) := by
      rw [← hf.map_mul_of_coprime ((Nat.coprime_ordCompl hpp hn).pow_left _),
        Nat.ordProj_mul_ordCompl_eq_self]
    rw [primePowLog_apply, ite_eq_left (hpp.isPrimePow.pow (hv hp)), hsplit, Nat.cast_pow,
      Real.log_pow]
    ring
  have hsub : n.primeFactors.image (fun p ↦ p ^ n.factorization p) ⊆ n.divisors :=
    image_subset_iff.2 fun p _ ↦ Nat.mem_divisors.2 ⟨Nat.ordProj_dvd n p, hn⟩
  calc f n * Real.log n
      = ∑ p ∈ n.primeFactors, f n * (n.factorization p * Real.log p) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, mul_sum]
    _ = ∑ p ∈ n.primeFactors,
          f (n / p ^ n.factorization p) * primePowLog f (p ^ n.factorization p) :=
        sum_congr rfl hterm
    _ = ∑ q ∈ n.primeFactors.image (fun p ↦ p ^ n.factorization p),
          f (n / q) * primePowLog f q := by rw [sum_image hinj]
    _ ≤ ∑ q ∈ n.divisors, f (n / q) * primePowLog f q :=
        sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦
          mul_nonneg (hf₀ _) (primePowLog_nonneg hf₀ q)
    _ = (f * primePowLog f) n := by
        rw [ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal' fun a b ↦ f a * primePowLog f b]

/-- **Partial sums of a nonnegative multiplicative function against its logarithmic sum.** If
`∑_{q ≤ y} f(q) log q ≤ A y` over the prime powers `q`, for every `1 ≤ y ≤ x`, then
`(∑_{n ≤ x} f(n)) log x ≤ (A + 1) x ∑_{n ≤ x} f(n) / n`. -/
theorem IsMultiplicative.sum_Ioc_mul_log_le (hf : f.IsMultiplicative) (hf₀ : ∀ n, 0 ≤ f n)
    {A x : ℝ} (hA : ∀ y : ℝ, 1 ≤ y → y ≤ x →
      ∑ q ∈ Ioc 0 ⌊y⌋₊ with IsPrimePow q, f q * Real.log q ≤ A * y) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, f n) * Real.log x ≤ (A + 1) * x * ∑ n ∈ Ioc 0 ⌊x⌋₊, f n / n := by
  rcases lt_or_ge x 1 with hx | hx
  · simp [Nat.floor_eq_zero.2 hx]
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlog : ∑ n ∈ Ioc 0 ⌊x⌋₊, f n * Real.log n ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, f n * (A * (x / n)) := by
    refine (sum_le_sum fun n _ ↦ hf.mul_log_le hf₀ n).trans ?_
    rw [sum_Ioc_mul_eq_sum_sum]
    refine sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (hf₀ n)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
    have h := hA (x / n) ((one_le_div hn0).2 ((Nat.le_floor_iff hx0.le).1 (mem_Ioc.1 hn).2))
      (div_le_self hx0.le (by exact_mod_cast (mem_Ioc.1 hn).1))
    simpa only [Nat.floor_div_natCast, sum_filter, primePowLog_apply] using h
  calc (∑ n ∈ Ioc 0 ⌊x⌋₊, f n) * Real.log x
      ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (f n * Real.log n + f n * (x / n)) := by
        rw [sum_mul]
        refine sum_le_sum fun n hn ↦ ?_
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hf₀ n)
        have h := Real.log_le_self (div_pos hx0 hn0).le
        rw [Real.log_div hx0.ne' hn0.ne'] at h
        linarith
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (f n * (A * (x / n)) + f n * (x / n)) := by
        rw [sum_add_distrib, sum_add_distrib]
        gcongr
    _ = (A + 1) * x * ∑ n ∈ Ioc 0 ⌊x⌋₊, f n / n := by
        rw [mul_sum]
        exact sum_congr rfl fun n _ ↦ by ring

/-- The local factor of `∑ f(n) / n` at a prime `p`, when the values of `f` at the prime powers lie
in `[0, k]`. -/
private theorem IsMultiplicative.summable_and_tsum_pow_div_le (hf : f.IsMultiplicative)
    (hf₀ : ∀ n, 0 ≤ f n) {k : ℝ} (hk : ∀ q, IsPrimePow q → f q ≤ k) {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ ↦ f (p ^ e) / (p ^ e : ℕ)) ∧
      ∑' e : ℕ, f (p ^ e) / (p ^ e : ℕ) ≤ 1 + (f p / p + 2 * k * ((p : ℝ) ^ 2)⁻¹) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom := (hasSum_geometric_of_lt_one (inv_nonneg.2 hp0.le) hr1).mul_left
    (k * ((p : ℝ) ^ 2)⁻¹)
  have hle (e : ℕ) : f (p ^ (e + 2)) / (p ^ (e + 2) : ℕ) ≤ k * ((p : ℝ) ^ 2)⁻¹ * (p : ℝ)⁻¹ ^ e := by
    have hpow : (((p ^ (e + 2) : ℕ) : ℝ))⁻¹ = ((p : ℝ) ^ 2)⁻¹ * (p : ℝ)⁻¹ ^ e := by
      push_cast
      ring
    rw [div_eq_mul_inv, hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk _ (hp.isPrimePow.pow (by lia))) (by positivity)
  have hnonneg (e : ℕ) : 0 ≤ f (p ^ e) / (p ^ e : ℕ) := div_nonneg (hf₀ _) (Nat.cast_nonneg _)
  have htail : Summable fun e : ℕ ↦ f (p ^ (e + 2)) / (p ^ (e + 2) : ℕ) :=
    hgeom.summable.of_nonneg_of_le (fun e ↦ hnonneg _) hle
  have hsum : Summable (fun e : ℕ ↦ f (p ^ e) / (p ^ e : ℕ)) :=
    (summable_nat_add_iff (f := fun e : ℕ ↦ f (p ^ e) / (p ^ e : ℕ)) 2).1 htail
  refine ⟨hsum, ?_⟩
  have hk0 : 0 ≤ k := (hf₀ p).trans (hk p hp.isPrimePow)
  have hinv : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith [inv_anti₀ two_pos hp2]
  calc ∑' e : ℕ, f (p ^ e) / (p ^ e : ℕ)
      = 1 + f p / p + ∑' e : ℕ, f (p ^ (e + 2)) / (p ^ (e + 2) : ℕ) := by
        rw [← hsum.sum_add_tsum_nat_add 2]
        simp [sum_range_succ, hf.map_one]
    _ ≤ 1 + f p / p + k * ((p : ℝ) ^ 2)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ := by
        gcongr
        exact hasSum_le hle htail.hasSum hgeom
    _ ≤ 1 + f p / p + k * ((p : ℝ) ^ 2)⁻¹ * 2 := by gcongr
    _ = _ := by ring

end ArithmeticFunction

namespace TauCeti

/-- **Euler-product upper bound for logarithmic sums.** For every `k` there is `C > 0` such that
`∑_{n ≤ N} f(n) / n ≤ C exp (∑_{p ≤ N} f(p) / p)` for every nonnegative multiplicative `f` with
values at most `k` at the prime powers, and every `N`. -/
theorem exists_pos_sum_Ioc_div_le_mul_exp (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ArithmeticFunction ℝ, f.IsMultiplicative → (∀ n, 0 ≤ f n) →
      (∀ q, IsPrimePow q → f q ≤ k) → ∀ N : ℕ,
        ∑ n ∈ Ioc 0 N, f n / n ≤ C * Real.exp (∑ p ∈ Nat.primesLE N, f p / p) := by
  refine ⟨Real.exp (2 * k * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹), Real.exp_pos _,
    fun f hf hf₀ hk N ↦ ?_⟩
  have hk0 : 0 ≤ k := (hf₀ 2).trans (hk 2 Nat.prime_two.isPrimePow)
  have hlocal {p : ℕ} (hp : p.Prime) := hf.summable_and_tsum_pow_div_le hf₀ hk hp
  have hprod := sum_erase_zero_le_prod_primesBelow_tsum (g := fun n ↦ f n / n)
    (fun n ↦ div_nonneg (hf₀ n) n.cast_nonneg)
    (fun {m n} h ↦ by rw [hf.map_mul_of_coprime h, Nat.cast_mul, mul_div_mul_comm])
    (fun hp ↦ (hlocal hp).1) (u := Ioc 0 N) (M := N + 1)
    fun n hn ↦ Nat.lt_succ_of_le (mem_Ioc.1 hn).2
  rw [erase_eq_of_notMem (by simp), Nat.primesBelow_eq_primesLE_sub_one, Nat.add_sub_cancel]
    at hprod
  calc ∑ n ∈ Ioc 0 N, f n / n
      ≤ ∏ p ∈ Nat.primesLE N, ∑' e : ℕ, f (p ^ e) / (p ^ e : ℕ) := hprod
    _ ≤ ∏ p ∈ Nat.primesLE N, (1 + (f p / p + 2 * k * ((p : ℝ) ^ 2)⁻¹)) :=
        prod_le_prod₀ (fun p _ ↦ tsum_nonneg fun e ↦ div_nonneg (hf₀ _) (Nat.cast_nonneg _))
          fun p hp ↦ (hlocal (Nat.prime_of_mem_primesLE hp)).2
    _ ≤ Real.exp (∑ p ∈ Nat.primesLE N, (f p / p + 2 * k * ((p : ℝ) ^ 2)⁻¹)) :=
        Real.prod_one_add_le_exp_sum _ fun p ↦
          add_nonneg (div_nonneg (hf₀ p) p.cast_nonneg) (by positivity)
    _ ≤ Real.exp (2 * k * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ + ∑ p ∈ Nat.primesLE N, f p / p) := by
        rw [sum_add_distrib, ← mul_sum, add_comm]
        gcongr
        exact (Real.summable_nat_pow_inv.2 one_lt_two).sum_le_tsum _ fun n _ ↦ by positivity
    _ = _ := Real.exp_add _ _

/-- **The Hall–Tenenbaum upper bound.** For every `k` there is `C > 0` such that
`(∑_{n ≤ x} f(n)) log x ≤ C x exp (∑_{p ≤ x} f(p) / p)` for every nonnegative multiplicative `f`
with values at most `k` at the prime powers, and every real `x ≥ 0`. -/
theorem exists_pos_sum_Ioc_mul_log_le_mul_exp (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ArithmeticFunction ℝ, f.IsMultiplicative → (∀ n, 0 ≤ f n) →
      (∀ q, IsPrimePow q → f q ≤ k) → ∀ x : ℝ, 0 ≤ x →
        (∑ n ∈ Ioc 0 ⌊x⌋₊, f n) * Real.log x ≤
          C * x * Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / p) := by
  obtain ⟨D, hD₀, hD⟩ := exists_pos_sum_Ioc_div_le_mul_exp k
  refine ⟨(6 * max k 0 + 1) * D, by positivity, fun f hf hf₀ hk x hx ↦ ?_⟩
  have hbound (y : ℝ) (hy : 1 ≤ y) (_ : y ≤ x) :
      ∑ q ∈ Ioc 0 ⌊y⌋₊ with IsPrimePow q, f q * Real.log q ≤ 6 * max k 0 * y := by
    calc ∑ q ∈ Ioc 0 ⌊y⌋₊ with IsPrimePow q, f q * Real.log q
        ≤ ∑ q ∈ Ioc 0 ⌊y⌋₊ with IsPrimePow q, max k 0 * Real.log q :=
          sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right
            ((hk q (mem_filter.1 hq).2).trans (le_max_left _ _)) (Real.log_natCast_nonneg q)
      _ ≤ max k 0 * (6 * y) := by
          rw [← mul_sum]
          gcongr
          exact sum_filter_isPrimePow_log_le (zero_le_one.trans hy)
      _ = 6 * max k 0 * y := by ring
  calc _ ≤ (6 * max k 0 + 1) * x * ∑ n ∈ Ioc 0 ⌊x⌋₊, f n / n :=
        hf.sum_Ioc_mul_log_le hf₀ hbound
    _ ≤ (6 * max k 0 + 1) * x *
          (D * Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, f p / p)) := by
        gcongr
        exact hD f hf hf₀ hk _
    _ = _ := by ring

end TauCeti
