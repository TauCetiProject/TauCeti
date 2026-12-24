/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.ArithmeticFunction.Liouville
import TauCeti.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.NumberTheory.EulerProduct.ZetaTwo
import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Squarefree

/-!
# The weight mass of Selberg's sieve for the reciprocal density

For a sieve with density `1 / p` at every prime, such as the integers of an interval, the
absolute values of Selberg's optimal weights at level `z` sum to `H₁(z) / S(z)`, where
`S(z) = ∑_{1 ≤ n ≤ z} μ(n)² / φ(n)` is the diagonal sum and

`H₁(z) = ∑_{1 ≤ n ≤ z} μ(n)² σ(n) / φ(n)`

is the weight mass (`TauCeti.selbergWeightMass`). It enters the remainder `R (H₁(z) / S(z))²` of
Büthe's weighted Selberg sieve, for weighted sums over the primes of an interval. This file proves
the explicit asymptotic

`|H₁(z) - (15 / π²) z| ≤ 200 √z` for every real `z ≥ 0`,

and its consequence `H₁(z) ≤ 1.53 z` for `z ≥ 10⁹`.

## The argument

The Dirichlet series of `μ(n)² σ(n) / φ(n)` is `(ζ(s) / ζ(2s)) h(s)` with
`h(s) = ∑ c(d) d^{-s} = ∏_p (1 + 2 / ((1 + p^s) (p - 1)))`, the series of the squarefree
integers times a series converging absolutely for `Re s > 1/2`. The kernel `c` is the convolution
of `μ² σ / φ` with the Liouville function `λ`, the Dirichlet inverse of `μ²`
(`ArithmeticFunction.liouville_mul_coe_zeta_mul_dilateSq_moebius`); its values are
`c(p^(k + 1)) = 2 (-1)^k / (p - 1)`. Hence `H₁(z) = ∑_{d ≤ z} c(d) Q(z / d)`, with `Q` the
squarefree count, and `|Q(y) - 6y/π²| ≤ 2√y + 5/3 ≤ (11/3) √y` for `y ≥ 1`
(`TauCeti.abs_squarefreeRemainder_le`). The main term is `(6/π²) z h(1)` with
`h(1) = ∏_p (p² + 1) / (p² - 1) = ζ(2)² / ζ(4) = 5/2`; the errors, including the tail of `h(1)`
beyond `z`, are at most `(11/3) √z ∑_d |c(d)| / √d`. The Euler factors of the last series are
`1 + 2 / ((p - 1)(√p - 1))`: their product over the primes up to `23` is below `29.7`, and the
factors beyond contribute at most `exp(1/2)`, because `2 / ((p - 1)(√p - 1)) ≤
2.6 (1 / √(p - 1) - 1 / √(p + 1))` for `p ≥ 29` and these differences telescope over the odd
integers. So `∑_d |c(d)| / √d ≤ 50` and `(11/3) · 50 < 200`.

## Main results

* `TauCeti.selbergWeightMass`: the weight mass `H₁(z)`.
* `TauCeti.abs_selbergWeightMass_sub_le`: `|H₁(z) - (15 / π²) z| ≤ 200 √z` for `z ≥ 0`.
* `TauCeti.selbergWeightMass_le`: `H₁(z) ≤ 1.53 z` for `z ≥ 10⁹`.

## References

* J. Büthe, *A Brun–Titchmarsh inequality for weighted sums over prime numbers*, Acta Arith.
  166 (2014), 289–299, arXiv:1410.7561, Lemma 4.4 and its proof (with the constant `47`).
-/

public section

open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma ArithmeticFunction.zeta Nat

namespace TauCeti

/-! ### The weight mass -/

/-- The weight mass `H₁(z) = ∑_{1 ≤ n ≤ z} μ(n)² σ(n) / φ(n)` of Selberg's sieve for the
reciprocal density, at a real argument; the sum runs over `Finset.Icc 1 ⌊z⌋₊`, so `H₁(z) = 0` for
`z < 1`. -/
noncomputable def selbergWeightMass (z : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊z⌋₊, (μ n : ℝ) ^ 2 * σ 1 n / φ n

/-- The defining sum of `H₁(z)`. -/
theorem selbergWeightMass_def (z : ℝ) :
    selbergWeightMass z = ∑ n ∈ Icc 1 ⌊z⌋₊, (μ n : ℝ) ^ 2 * σ 1 n / φ n := (rfl)

/-- At a natural number `N`, `H₁(N)` is the sum over `Finset.Icc 1 N`. -/
@[simp]
theorem selbergWeightMass_natCast (N : ℕ) :
    selbergWeightMass N = ∑ n ∈ Icc 1 N, (μ n : ℝ) ^ 2 * σ 1 n / φ n := by
  simp [selbergWeightMass]

/-- `H₁` is constant on each interval `[N, N + 1)`: `H₁(z) = H₁(⌊z⌋₊)`. -/
@[simp high]
theorem selbergWeightMass_natFloor (z : ℝ) : selbergWeightMass ⌊z⌋₊ = selbergWeightMass z := by
  simp [selbergWeightMass]

/-- `H₁(z) = 0` for `z < 1`: the sum is empty. -/
theorem selbergWeightMass_of_lt_one {z : ℝ} (hz : z < 1) : selbergWeightMass z = 0 := by
  simp [selbergWeightMass_def, Nat.floor_eq_zero.2 hz]

/-! ### The kernel -/

/-- The summand `μ(n)² σ(n) / φ(n)` as an arithmetic function. -/
private noncomputable def weightMassTerm : ArithmeticFunction ℝ :=
  (moebiusSqDivTotient ℝ).pmul (σ 1 : ArithmeticFunction ℝ)

private theorem weightMassTerm_apply (n : ℕ) :
    weightMassTerm n = (μ n : ℝ) ^ 2 * σ 1 n / φ n := by
  rw [weightMassTerm, pmul_apply, moebiusSqDivTotient_apply, natCoe_apply]
  ring

private theorem isMultiplicative_weightMassTerm : weightMassTerm.IsMultiplicative :=
  isMultiplicative_moebiusSqDivTotient.pmul isMultiplicative_sigma.natCast

/-- The values at prime powers: `1`, then `(p + 1) / (p - 1)`, then `0`. -/
private theorem weightMassTerm_apply_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    weightMassTerm (p ^ k) =
      if k = 0 then 1 else if k = 1 then ((p : ℝ) + 1) / (p - 1) else 0 := by
  rw [weightMassTerm, pmul_apply, moebiusSqDivTotient_apply_prime_pow hp, natCoe_apply,
    sigma_one_apply_prime_pow hp]
  rcases k with _ | _ | k
  · simp
  · simp [sum_range_succ, div_eq_inv_mul, add_comm]
  · simp

/-- The kernel `c = (μ² σ / φ) * λ` of the weight mass, with `H₁(z) = ∑_{d ≤ z} c(d) Q(z / d)`. -/
private noncomputable def weightMassKernel : ArithmeticFunction ℝ :=
  weightMassTerm * ((liouville : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)

private theorem isMultiplicative_weightMassKernel : weightMassKernel.IsMultiplicative :=
  isMultiplicative_weightMassTerm.mul isMultiplicative_liouville.intCast

/-- `c(p^(k + 1)) = 2 (-1)^k / (p - 1)`. -/
private theorem weightMassKernel_apply_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    weightMassKernel (p ^ (k + 1)) = 2 * (-1) ^ k / ((p : ℝ) - 1) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.one_lt.ne')
  have hliou (j : ℕ) : ((liouville : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) (p ^ j) =
      (-1) ^ j := by
    rw [intCoe_apply, liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
    norm_cast
  rw [weightMassKernel, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b ↦ weightMassTerm a *
      ((liouville : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) b),
    Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  rw [sum_eq_zero fun i _ ↦ by
    rw [weightMassTerm_apply_prime_pow hp]
    simp]
  simp only [weightMassTerm_apply_prime_pow hp, Nat.pow_div (by omega : 0 + 1 ≤ k + 1) hp.pos,
    Nat.pow_div (by omega : 0 ≤ k + 1) hp.pos, hliou]
  simp only [zero_add, one_ne_zero, ↓reduceIte, add_tsub_cancel_right, Nat.sub_zero, one_mul]
  field_simp
  ring

/-- `|c(p^(k + 1))| = 2 / (p - 1)`. -/
private theorem abs_weightMassKernel_apply_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |weightMassKernel (p ^ (k + 1))| = 2 / ((p : ℝ) - 1) := by
  have hp1 : (0 : ℝ) < p - 1 := sub_pos.2 (by exact_mod_cast hp.one_lt)
  rw [weightMassKernel_apply_prime_pow_succ hp, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, mul_one, abs_two, abs_of_pos hp1]

/-- `λ * μ² = 1` over `ℝ`, so the kernel convolved with `μ²` is the summand of `H₁`. -/
private theorem weightMassKernel_mul_moebiusSq :
    weightMassKernel *
        (((ζ : ArithmeticFunction ℤ) * (μ : ArithmeticFunction ℤ).dilateSq :
          ArithmeticFunction ℤ) : ArithmeticFunction ℝ) = weightMassTerm := by
  rw [weightMassKernel, mul_assoc, ← intCoe_mul, liouville_mul_coe_zeta_mul_dilateSq_moebius,
    intCoe_one, mul_one]

/-- **The convolution identity** `H₁(z) = ∑_{d ≤ z} c(d) Q(z / d)`. -/
private theorem selbergWeightMass_eq_sum_mul_squarefreeCount (z : ℝ) :
    selbergWeightMass z =
      ∑ d ∈ Icc 1 ⌊z⌋₊, weightMassKernel d * squarefreeCount (z / d) := by
  have hIoc (M : ℕ) : Ioc 0 M = Icc 1 M := by ext; simp [Nat.lt_iff_add_one_le]
  have h := sum_Ioc_mul_eq_sum_sum weightMassKernel
    (((ζ : ArithmeticFunction ℤ) * (μ : ArithmeticFunction ℤ).dilateSq :
      ArithmeticFunction ℤ) : ArithmeticFunction ℝ) ⌊z⌋₊
  rw [weightMassKernel_mul_moebiusSq] at h
  simp only [hIoc] at h
  rw [selbergWeightMass_def, ← sum_congr rfl fun n _ ↦ weightMassTerm_apply n, h]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [squarefreeCount_def, Nat.floor_div_natCast]
  congr 1
  have hμ := coe_zeta_mul_dilateSq_moebius_apply (R := ℤ)
  simp only [intCoe_int, Int.cast_id] at hμ
  refine sum_congr rfl fun m _ ↦ ?_
  rw [intCoe_apply, hμ]
  norm_cast

/-! ### The majorant `∑ |c(d)| / √d` -/

/-- The majorant `g(n) = |c(n)| / √n` of the errors. -/
private noncomputable def weightMassMajorant (n : ℕ) : ℝ :=
  |weightMassKernel n| / √n

private theorem weightMassMajorant_nonneg (n : ℕ) : 0 ≤ weightMassMajorant n := by
  unfold weightMassMajorant
  positivity

private theorem weightMassMajorant_one : weightMassMajorant 1 = 1 := by
  simp [weightMassMajorant, isMultiplicative_weightMassKernel.map_one]

private theorem weightMassMajorant_mul {m n : ℕ} (h : m.Coprime n) :
    weightMassMajorant (m * n) = weightMassMajorant m * weightMassMajorant n := by
  simp only [weightMassMajorant, isMultiplicative_weightMassKernel.map_mul_of_coprime h, abs_mul,
    Nat.cast_mul, sqrt_mul (Nat.cast_nonneg m)]
  ring

/-- `g(p^(k + 1)) = (2 / (p - 1)) (1 / √p)^(k + 1)`. -/
private theorem weightMassMajorant_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    weightMassMajorant (p ^ (k + 1)) = 2 / ((p : ℝ) - 1) * (1 / √p) ^ (k + 1) := by
  have hsqrt : √((p : ℝ) ^ (k + 1)) = √p ^ (k + 1) := by
    rw [← sqrt_sq (pow_nonneg (sqrt_nonneg (p : ℝ)) (k + 1)), ← pow_mul, mul_comm, pow_mul,
      sq_sqrt (Nat.cast_nonneg p)]
  rw [weightMassMajorant, abs_weightMassKernel_apply_prime_pow_succ hp, Nat.cast_pow, hsqrt,
    one_div_pow, mul_one_div]

/-- The Euler factor of the majorant: `∑ₑ g(p^e) = 1 + 2 / ((p - 1)(√p - 1))`. -/
private theorem hasSum_weightMassMajorant_prime_pow {p : ℕ} (hp : p.Prime) :
    HasSum (fun e ↦ weightMassMajorant (p ^ e)) (1 + 2 / (((p : ℝ) - 1) * (√p - 1))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs1 : 1 < √(p : ℝ) := by
    rw [lt_sqrt zero_le_one]
    linarith
  have hr0 : 0 ≤ 1 / √(p : ℝ) := by positivity
  have hr1 : 1 / √(p : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    exact hs1
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (2 / ((p : ℝ) - 1) * (1 / √p))
  have hfun : (fun e ↦ weightMassMajorant (p ^ (e + 1))) =
      fun e ↦ 2 / ((p : ℝ) - 1) * (1 / √p) * (1 / √p) ^ e := by
    funext e
    rw [weightMassMajorant_prime_pow_succ hp, pow_succ']
    ring
  have hval : 2 / (((p : ℝ) - 1) * (√p - 1)) =
      2 / ((p : ℝ) - 1) * (1 / √p) * (1 - 1 / √p)⁻¹ := by
    have : √(p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : √(p : ℝ) ≠ 0 := by linarith
    field_simp
  have htail : HasSum (fun e ↦ weightMassMajorant (p ^ (e + 1)))
      (2 / (((p : ℝ) - 1) * (√p - 1))) := by
    rw [hfun, hval]
    exact h
  have h0 := HasSum.zero_add (f := fun e ↦ weightMassMajorant (p ^ e)) htail
  rwa [pow_zero, weightMassMajorant_one] at h0

/-- The local excess `F(n) = 2 / ((n - 1)(√n - 1))` of the Euler factors of the majorant is
nonnegative at every natural number. -/
private theorem two_div_mul_sqrt_sub_one_nonneg (n : ℕ) :
    0 ≤ 2 / (((n : ℝ) - 1) * (√n - 1)) := by
  rcases n with _ | _ | n
  · norm_num
  · norm_num
  · have h1 : (1 : ℝ) < (n + 2 : ℕ) := by push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h2 : 1 < √((n + 2 : ℕ) : ℝ) := by rw [lt_sqrt zero_le_one]; linarith
    have : 0 < ((n + 2 : ℕ) : ℝ) - 1 := by linarith
    have : 0 < √((n + 2 : ℕ) : ℝ) - 1 := by linarith
    positivity

/-- For `t ≥ 29`, `2 / ((t - 1)(√t - 1)) ≤ 2.6 (1 / √(t - 1) - 1 / √(t + 1))`: the left side is at
most `2.6 t^{-3/2}`, and `t^{-3/2} ≤ 1 / √(t - 1) - 1 / √(t + 1)` because the product of
`√(t - 1) √(t + 1) ≤ t` and `√(t - 1) + √(t + 1) ≤ 2 √t` is at most `2 t^{3/2}`. -/
private theorem two_div_mul_sqrt_sub_one_le {t : ℝ} (ht : 29 ≤ t) :
    2 / ((t - 1) * (√t - 1)) ≤ 2.6 * (1 / √(t - 1) - 1 / √(t + 1)) := by
  have ht0 : 0 ≤ t := by linarith
  have hw2 : √t ^ 2 = t := sq_sqrt ht0
  have hu2 : √(t - 1) ^ 2 = t - 1 := sq_sqrt (by linarith)
  have hv2 : √(t + 1) ^ 2 = t + 1 := sq_sqrt (by linarith)
  set w := √t
  set u := √(t - 1)
  set v := √(t + 1)
  have hw5 : 5.38 ≤ w := (le_sqrt (by norm_num) ht0).2 (by linarith)
  have hu0 : 0 < u := sqrt_pos.2 (by linarith)
  have hv0 : 0 < v := sqrt_pos.2 (by linarith)
  have huv : u * v ≤ w ^ 2 := by
    have h : (u * v) ^ 2 ≤ (w ^ 2) ^ 2 := by
      rw [mul_pow, hu2, hv2, hw2]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h
  have hupv : u + v ≤ 2 * w := by
    have h : (u + v) ^ 2 ≤ (2 * w) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h
  have hvu : (v - u) * (u + v) = 2 := by nlinarith
  have hvu0 : 0 < v - u := by nlinarith
  have hstep : 1 ≤ (v - u) * w := by nlinarith [mul_le_mul_of_nonneg_left hupv hvu0.le, hvu]
  have h1 : 1 / w ^ 3 ≤ 1 / u - 1 / v := by
    rw [div_sub_div _ _ hu0.ne' hv0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (u * v) ≤ w ^ 2 := by rw [one_mul]; exact huv
      _ ≤ ((v - u) * w) * w ^ 2 := le_mul_of_one_le_left (by positivity) hstep
      _ = (1 * v - u * 1) * w ^ 3 := by ring
  have h2 : 2 / ((t - 1) * (w - 1)) ≤ 2.6 * (1 / w ^ 3) := by
    rw [← hw2, mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hw5) (sub_nonneg.2 hw5)) (sub_nonneg.2 hw5),
      mul_nonneg (sub_nonneg.2 hw5) (sub_nonneg.2 hw5)]
  calc 2 / ((t - 1) * (w - 1)) ≤ 2.6 * (1 / w ^ 3) := h2
    _ ≤ 2.6 * (1 / u - 1 / v) := by gcongr

/-- The odd primes beyond `23` contribute at most `1/2` to the logarithm of the Euler product of
the majorant: with `a(m) = 1 / √(2m)`, the excess at `p = 2m + 1 ≥ 29` is at most
`2.6 (a(m) - a(m + 1))`, and these telescope to at most `2.6 a(14) = 2.6 / √28`. -/
private theorem sum_filter_primesBelow_two_div_mul_sqrt_sub_one_le (M : ℕ) :
    ∑ p ∈ M.primesBelow with ¬p ≤ 23, 2 / (((p : ℝ) - 1) * (√p - 1)) ≤ 1 / 2 := by
  set a : ℕ → ℝ := fun m ↦ 1 / √(2 * (m : ℝ)) with ha
  set S := {p ∈ M.primesBelow | ¬p ≤ 23}
  have hS {p : ℕ} (hp : p ∈ S) : 29 ≤ p ∧ p = 2 * (p / 2) + 1 ∧ p < M := by
    rw [mem_filter, Nat.mem_primesBelow] at hp
    obtain ⟨⟨hpM, hp⟩, hp23⟩ := hp
    have h29 : 29 ≤ p := by
      by_contra h
      have h24 : 24 ≤ p := by omega
      interval_cases p <;> norm_num at hp
    have hodd := hp.odd_of_ne_two (by omega)
    refine ⟨h29, ?_, hpM⟩
    obtain ⟨k, rfl⟩ := hodd
    omega
  have ha_anti {m : ℕ} (hm : 1 ≤ m) : 0 ≤ a m - a (m + 1) := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [ha, sub_nonneg]
    push_cast
    exact one_div_le_one_div_of_le (sqrt_pos.2 (by linarith)) (sqrt_le_sqrt (by linarith))
  have hsqrt28 : (5.2 : ℝ) ≤ √(2 * (14 : ℕ)) :=
    (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  calc ∑ p ∈ S, 2 / (((p : ℝ) - 1) * (√p - 1))
      ≤ ∑ p ∈ S, 2.6 * (a (p / 2) - a (p / 2 + 1)) := sum_le_sum fun p hp ↦ by
        obtain ⟨h29, hodd, -⟩ := hS hp
        have hcast : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by
          conv_lhs => rw [hodd]
          push_cast
          ring
        have h := two_div_mul_sqrt_sub_one_le (t := p) (by exact_mod_cast h29)
        rw [ha]
        convert h using 4 <;> rw [hcast] <;> push_cast <;> ring_nf
    _ = ∑ m ∈ S.image (· / 2), 2.6 * (a m - a (m + 1)) := by
        rw [sum_image fun p hp q hq hpq ↦ by
          have := (hS hp).2.1
          have := (hS hq).2.1
          omega]
    _ ≤ ∑ m ∈ Ico 14 M, 2.6 * (a m - a (m + 1)) := by
        refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m hm _ ↦ ?_
        · obtain ⟨p, hp, rfl⟩ := mem_image.1 hm
          obtain ⟨h29, hodd, hpM⟩ := hS hp
          exact mem_Ico.2 ⟨by omega, by omega⟩
        · exact mul_nonneg (by norm_num) (ha_anti (by have := (mem_Ico.1 hm).1; omega))
    _ = 2.6 * (a 14 - a (14 + (M - 14))) := by
        rw [← mul_sum, sum_Ico_eq_sum_range, ← sum_range_sub' (fun k ↦ a (14 + k))]
        rfl
    _ ≤ 2.6 * a 14 := by
        have : 0 ≤ a (14 + (M - 14)) := by rw [ha]; positivity
        linarith
    _ ≤ 1 / 2 := by
        rw [ha, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith

/-- `Nat.primesBelow 24` lists the primes up to `23`. -/
private theorem primesBelow_twentyFour :
    Nat.primesBelow 24 = {2, 3, 5, 7, 11, 13, 17, 19, 23} := by
  decide

/-- The Euler factor `1 + 2 / ((p - 1)(√p - 1))` is at most `1 + 2 / ((p - 1)(s - 1))` for every
lower bound `1 < s ≤ √p`. -/
private theorem one_add_two_div_mul_sqrt_sub_one_le {p s : ℝ} (hs : 1 < s) (hsp : s ^ 2 ≤ p) :
    1 + 2 / ((p - 1) * (√p - 1)) ≤ 1 + 2 / ((p - 1) * (s - 1)) := by
  have hp : 1 < p := by nlinarith
  have hsq : s ≤ √p := le_sqrt_of_sq_le hsp
  have : 0 < p - 1 := by linarith
  have : 0 < s - 1 := by linarith
  gcongr

/-- **The Euler product of the majorant** over the primes below any `M` is at most `50`: the
factors at the primes up to `23` multiply to less than `29.7`, and those beyond contribute at most
`exp (1/2) < 1.65`. -/
private theorem prod_primesBelow_one_add_two_div_mul_sqrt_sub_one_le (M : ℕ) :
    ∏ p ∈ M.primesBelow, (1 + 2 / (((p : ℝ) - 1) * (√p - 1))) ≤ 50 := by
  set F : ℕ → ℝ := fun n ↦ 2 / (((n : ℝ) - 1) * (√n - 1))
  have hF0 (n : ℕ) : 0 ≤ F n := two_div_mul_sqrt_sub_one_nonneg n
  have hone (n : ℕ) : 0 ≤ 1 + F n := add_nonneg zero_le_one (hF0 n)
  -- the primes up to `23`
  have hsmall : ∏ p ∈ M.primesBelow with p ≤ 23, (1 + F p) ≤ 29.7 := by
    refine (prod_le_prod_of_subset_of_one_le₀ (t := Nat.primesBelow 24) (fun p hp ↦ ?_)
      (fun p _ ↦ hone p) fun p _ _ ↦ le_add_of_nonneg_right (hF0 p)).trans ?_
    · rw [mem_filter, Nat.mem_primesBelow] at hp
      exact Nat.mem_primesBelow.2 ⟨by omega, hp.1.2⟩
    let s : ℕ → ℝ := fun p ↦
      if p = 2 then 1.414 else if p = 3 then 1.732 else if p = 5 then 2.236 else
      if p = 7 then 2.645 else if p = 11 then 3.316 else if p = 13 then 3.605 else
      if p = 17 then 4.123 else if p = 19 then 4.358 else 4.795
    have hs (p : ℕ) (hp : p ∈ Nat.primesBelow 24) : 1 < s p ∧ s p ^ 2 ≤ p := by
      rw [primesBelow_twentyFour] at hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [s]
    refine (prod_le_prod₀ (fun p _ ↦ hone p) fun p hp ↦
      one_add_two_div_mul_sqrt_sub_one_le (hs p hp).1 (hs p hp).2).trans ?_
    rw [primesBelow_twentyFour]
    norm_num [s]
  -- the primes beyond `23`
  have hlarge : ∏ p ∈ M.primesBelow with ¬p ≤ 23, (1 + F p) ≤ 1.65 := by
    have hexp : exp (1 / 2 : ℝ) ≤ 1.65 := by
      have h := exp_one_lt_d9
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, exp_add] at h
      nlinarith [exp_pos (1 / 2 : ℝ)]
    exact (prod_one_add_le_exp_sum _ hF0).trans ((exp_le_exp.2
      (sum_filter_primesBelow_two_div_mul_sqrt_sub_one_le M)).trans hexp)
  calc ∏ p ∈ M.primesBelow, (1 + F p)
      = (∏ p ∈ M.primesBelow with p ≤ 23, (1 + F p)) *
          ∏ p ∈ M.primesBelow with ¬p ≤ 23, (1 + F p) :=
        (prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ 29.7 * 1.65 := mul_le_mul hsmall hlarge (prod_nonneg fun p _ ↦ hone p) (by norm_num)
    _ ≤ 50 := by norm_num

/-- Every finite partial sum of the majorant is at most `50`: it is dominated by the Euler product
over the primes below a bound for its support. -/
private theorem sum_weightMassMajorant_le (u : Finset ℕ) : ∑ n ∈ u, weightMassMajorant n ≤ 50 := by
  set M := u.sup id + 1
  have hloc {p : ℕ} (hp : p.Prime) : Summable fun e : ℕ ↦ ‖weightMassMajorant (p ^ e)‖ :=
    (hasSum_weightMassMajorant_prime_pow hp).summable.congr fun e ↦
      (Real.norm_of_nonneg (weightMassMajorant_nonneg _)).symm
  have hsmooth : HasSum (M.smoothNumbers.indicator weightMassMajorant)
      (∏ p ∈ M.primesBelow, ∑' e, weightMassMajorant (p ^ e)) :=
    hasSum_subtype_iff_indicator.1
      (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum weightMassMajorant_one
        weightMassMajorant_mul hloc M).2
  calc ∑ n ∈ u, weightMassMajorant n
      = ∑ n ∈ u, M.smoothNumbers.indicator weightMassMajorant n := sum_congr rfl fun n hn ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · rw [Set.indicator_apply]
          split_ifs <;> simp [weightMassMajorant]
        · exact (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hn0
            (Nat.lt_succ_of_le (le_sup (f := id) hn))) _).symm
    _ ≤ ∏ p ∈ M.primesBelow, ∑' e, weightMassMajorant (p ^ e) :=
        sum_le_hasSum _ (fun n _ ↦ Set.indicator_nonneg (fun n _ ↦ weightMassMajorant_nonneg n) n)
          hsmooth
    _ = ∏ p ∈ M.primesBelow, (1 + 2 / (((p : ℝ) - 1) * (√p - 1))) :=
        prod_congr rfl fun p hp ↦
          (hasSum_weightMassMajorant_prime_pow (Nat.prime_of_mem_primesBelow hp)).tsum_eq
    _ ≤ 50 := prod_primesBelow_one_add_two_div_mul_sqrt_sub_one_le M

private theorem summable_weightMassMajorant : Summable weightMassMajorant :=
  summable_of_sum_le weightMassMajorant_nonneg sum_weightMassMajorant_le

/-- **`∑_d |c(d)| / √d ≤ 50`.** -/
private theorem tsum_weightMassMajorant_le : ∑' n, weightMassMajorant n ≤ 50 :=
  Real.tsum_le_of_sum_le weightMassMajorant_nonneg sum_weightMassMajorant_le

/-! ### The main term `h(1) = 5/2` -/

/-- The Euler factor of `∑ c(d) / d` at `p` is `1 + 2 / ((p - 1)(p + 1))`: the values
`c(p^(k + 1)) / p^(k + 1) = (2 / ((p - 1) p)) (-1/p)^k` form a geometric series. -/
private theorem hasSum_weightMassKernel_div_prime_pow {p : ℕ} (hp : p.Prime) :
    HasSum (fun e ↦ weightMassKernel (p ^ e) / ((p ^ e : ℕ) : ℝ))
      (1 + 2 / (((p : ℝ) - 1) * (p + 1))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr : |(-1 / (p : ℝ))| < 1 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith), div_lt_one (by linarith)]
    linarith
  have h := (hasSum_geometric_of_abs_lt_one hr).mul_left (2 / (((p : ℝ) - 1) * p))
  have hfun : (fun e ↦ weightMassKernel (p ^ (e + 1)) / ((p ^ (e + 1) : ℕ) : ℝ)) =
      fun e ↦ 2 / (((p : ℝ) - 1) * p) * (-1 / (p : ℝ)) ^ e := by
    funext e
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    rw [weightMassKernel_apply_prime_pow_succ hp, div_pow, Nat.cast_pow]
    field_simp
    ring
  have hval : 2 / (((p : ℝ) - 1) * (p + 1)) = 2 / (((p : ℝ) - 1) * p) * (1 - -1 / (p : ℝ))⁻¹ := by
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) + 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have htail : HasSum (fun e ↦ weightMassKernel (p ^ (e + 1)) / ((p ^ (e + 1) : ℕ) : ℝ))
      (2 / (((p : ℝ) - 1) * (p + 1))) := by
    rw [hfun, hval]
    exact h
  have h0 := HasSum.zero_add (f := fun e ↦ weightMassKernel (p ^ e) / ((p ^ e : ℕ) : ℝ)) htail
  simpa [isMultiplicative_weightMassKernel.map_one] using h0

/-- **`h(1) = ∑ c(d) / d = 5/2`**: the Euler factors are
`1 + 2 / ((p - 1)(p + 1)) = (1 - p⁻⁴) / (1 - p⁻²)²`, whose product is
`ζ(2)² / ζ(4) = (π² / 6)² / (π⁴ / 90) = 5/2`. -/
private theorem hasSum_weightMassKernel_div : HasSum (fun n ↦ weightMassKernel n / n) (5 / 2) := by
  set f : ArithmeticFunction ℝ := weightMassKernel.pmul (invId ℝ) with hf
  have hf_apply (n : ℕ) : f n = weightMassKernel n / n := by
    rw [hf, pmul_apply, invId_apply, div_eq_mul_inv]
  have hmult : f.IsMultiplicative := isMultiplicative_weightMassKernel.pmul isMultiplicative_invId
  -- absolute convergence, by comparison with the majorant
  have hsum : Summable (‖f ·‖) := by
    refine summable_weightMassMajorant.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hf_apply, Real.norm_eq_abs, abs_div, Nat.abs_cast, weightMassMajorant]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt : √(n : ℝ) ≤ n := by
      rw [sqrt_le_left (by linarith)]
      nlinarith
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sqrt_pos.2 (by linarith)) hsqrt
  have hprod := hmult.eulerProduct_hasProd hsum
  -- the Euler product of `ζ(2)² / ζ(4)`
  have hζ : HasProd (fun p : Nat.Primes ↦ ∑' e, f ((p : ℕ) ^ e)) (5 / 2) := by
    have h := (hasProd_one_sub_one_div_prime_pow_four.mul
      (hasProd_one_sub_one_div_prime_sq.inv₀ (by positivity))).mul
      (hasProd_one_sub_one_div_prime_sq.inv₀ (by positivity))
    have hval : 90 / π ^ 4 * (6 / π ^ 2)⁻¹ * (6 / π ^ 2)⁻¹ = 5 / 2 := by
      field_simp
      ring
    rw [hval] at h
    convert h using 2 with p
    have hp := p.prop
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp.two_le
    rw [((hasSum_weightMassKernel_div_prime_pow hp).congr_fun fun e ↦ (hf_apply _)).tsum_eq]
    have : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
    have : ((p : ℕ) : ℝ) + 1 ≠ 0 := by linarith
    have : ((p : ℕ) : ℝ) ≠ 0 := by linarith
    have : ((p : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  have htsum : ∑' n, f n = 5 / 2 := hprod.unique hζ
  have h := (hsum.of_norm).hasSum
  rw [htsum] at h
  exact h.congr_fun fun n ↦ (hf_apply n).symm

/-! ### The asymptotic -/

/-- The terms of `∑_{d > N} c(d) / d` beyond `N = ⌊z⌋₊` are at most `g(d) / √z`, since
`|c(d)| / d = g(d) / √d` and `√d > √z`. -/
private theorem abs_tsum_weightMassKernel_div_le {z : ℝ} (hz : 0 < z) :
    |∑' k : ℕ, weightMassKernel (k + (⌊z⌋₊ + 1)) / ((k + (⌊z⌋₊ + 1) : ℕ) : ℝ)| ≤
      (∑' k : ℕ, weightMassMajorant (k + (⌊z⌋₊ + 1))) / √z := by
  have hs : Summable fun k : ℕ ↦ weightMassMajorant (k + (⌊z⌋₊ + 1)) / √z :=
    ((summable_nat_add_iff (⌊z⌋₊ + 1)).2 summable_weightMassMajorant).div_const _
  rw [← Real.norm_eq_abs, ← tsum_div_const]
  refine tsum_of_norm_bounded hs.hasSum fun k ↦ ?_
  have hzn : z < ((k + (⌊z⌋₊ + 1) : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one z
    push_cast
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  set n : ℕ := k + (⌊z⌋₊ + 1)
  have hn0 : (0 : ℝ) < n := hz.trans hzn
  have hsqrt : √z * √(n : ℝ) ≤ n := by
    calc √z * √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) := by gcongr
      _ = n := mul_self_sqrt hn0.le
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, weightMassMajorant, div_div, mul_comm √(n : ℝ)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsqrt

/-- A summable sequence vanishing at `0`, split after `N`:
`∑ f = ∑_{1 ≤ n ≤ N} f(n) + ∑_k f(k + N + 1)`. -/
private theorem sum_Icc_add_tsum_nat_add {f : ℕ → ℝ} (hf : Summable f) (hf₀ : f 0 = 0) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n + ∑' k, f (k + (N + 1)) = ∑' n, f n := by
  rw [← hf.sum_add_tsum_nat_add (N + 1), range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos N),
    hf₀]
  simp only [zero_add, Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc]

/-- **The error of the weight mass**:
`H₁(z) - 15 z / π² = ∑_{d ≤ z} c(d) R(z / d) - (6 z / π²) ∑_{d > z} c(d) / d`, where `R` is the
squarefree remainder, from `H₁(z) = ∑_{d ≤ z} c(d) Q(z / d)` and `∑_d c(d) / d = 5/2`. -/
private theorem selbergWeightMass_sub_eq (z : ℝ) :
    selbergWeightMass z - 15 * z / π ^ 2 =
      ∑ d ∈ Icc 1 ⌊z⌋₊, weightMassKernel d * squarefreeRemainder (z / d) -
        6 * z / π ^ 2 *
          ∑' k : ℕ, weightMassKernel (k + (⌊z⌋₊ + 1)) / ((k + (⌊z⌋₊ + 1) : ℕ) : ℝ) := by
  have hsplit := sum_Icc_add_tsum_nat_add hasSum_weightMassKernel_div.summable (by simp) ⌊z⌋₊
  rw [hasSum_weightMassKernel_div.tsum_eq] at hsplit
  have hterm (d : ℕ) : weightMassKernel d * squarefreeCount (z / d) =
      weightMassKernel d * squarefreeRemainder (z / d) +
        6 * z / π ^ 2 * (weightMassKernel d / d) := by
    rw [squarefreeRemainder_def]
    ring
  rw [selbergWeightMass_eq_sum_mul_squarefreeCount, sum_congr rfl fun d _ ↦ hterm d,
    sum_add_distrib, ← mul_sum, show 15 * z / π ^ 2 = 6 * z / π ^ 2 * (5 / 2) by ring, ← hsplit]
  ring

/-- The remainders of the squarefree count contribute at most `(11/3) √z ∑_{d ≤ z} g(d)`, by
`|R(y)| ≤ 2√y + 5/3 ≤ (11/3) √y` for `y = z / d ≥ 1`. -/
private theorem abs_sum_weightMassKernel_mul_squarefreeRemainder_le (z : ℝ) :
    |∑ d ∈ Icc 1 ⌊z⌋₊, weightMassKernel d * squarefreeRemainder (z / d)| ≤
      11 / 3 * √z * ∑ d ∈ Icc 1 ⌊z⌋₊, weightMassMajorant d := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd ↦ ?_)
  obtain ⟨hd1, hdN⟩ := mem_Icc.1 hd
  have hz : 0 ≤ z := zero_le_one.trans (Nat.one_le_floor_iff z |>.1 (hd1.trans hdN))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hzd : 1 ≤ z / d := (one_le_div hd0).2 ((Nat.cast_le.2 hdN).trans (Nat.floor_le hz))
  have hR := abs_squarefreeRemainder_le (div_nonneg hz hd0.le)
  have hR' : |squarefreeRemainder (z / d)| ≤ 11 / 3 * √(z / d) := by
    have := one_le_sqrt.2 hzd
    linarith
  rw [abs_mul, weightMassMajorant]
  calc |weightMassKernel d| * |squarefreeRemainder (z / d)|
      ≤ |weightMassKernel d| * (11 / 3 * √(z / d)) := by gcongr
    _ = 11 / 3 * √z * (|weightMassKernel d| / √d) := by
      rw [sqrt_div' z hd0.le]
      ring

/-- **Büthe's explicit asymptotic for the weight mass.** For every real `z ≥ 0`,
`|H₁(z) - 15 z / π²| ≤ 200 √z`, where `H₁(z) = ∑_{1 ≤ n ≤ z} μ(n)² σ(n) / φ(n)`.

Büthe proves the constant `47`; the constant `200` is what the elementary estimates of the
squarefree count and of the Euler product of `∑ |c(d)| / √d` give. -/
theorem abs_selbergWeightMass_sub_le {z : ℝ} (hz : 0 ≤ z) :
    |selbergWeightMass z - 15 * z / π ^ 2| ≤ 200 * √z := by
  have hπ : 4 ≤ π ^ 2 := by nlinarith [two_le_pi]
  rcases lt_or_ge z 1 with hz1 | hz1
  · rw [selbergWeightMass_of_lt_one hz1, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hzs : z ≤ √z := le_sqrt_of_sq_le (by nlinarith)
    calc 15 * z / π ^ 2 ≤ 15 * z / 4 := by gcongr
      _ ≤ 200 * √z := by linarith
  have hz0 : 0 < z := by linarith
  set N := ⌊z⌋₊
  set tail := ∑' k : ℕ, weightMassKernel (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ)
  set gtail := ∑' k : ℕ, weightMassMajorant (k + (N + 1))
  have hgtail : 0 ≤ gtail := tsum_nonneg fun k ↦ weightMassMajorant_nonneg _
  -- the tail of `h(1)` beyond `z`
  have hsecond : 6 * z / π ^ 2 * |tail| ≤ 11 / 3 * √z * gtail := by
    have h6 : 6 / π ^ 2 ≤ 11 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc 6 * z / π ^ 2 * |tail| ≤ 6 * z / π ^ 2 * (gtail / √z) := by
          gcongr
          exact abs_tsum_weightMassKernel_div_le hz0
      _ = 6 / π ^ 2 * √z * gtail := by
        rw [show 6 * z / π ^ 2 * (gtail / √z) = 6 / π ^ 2 * (z / √z) * gtail by ring, div_sqrt]
      _ ≤ 11 / 3 * √z * gtail := by gcongr
  rw [selbergWeightMass_sub_eq]
  calc |∑ d ∈ Icc 1 N, weightMassKernel d * squarefreeRemainder (z / d) - 6 * z / π ^ 2 * tail|
      ≤ |∑ d ∈ Icc 1 N, weightMassKernel d * squarefreeRemainder (z / d)| +
          6 * z / π ^ 2 * |tail| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * z / π ^ 2)]
    _ ≤ 11 / 3 * √z * ∑ d ∈ Icc 1 N, weightMassMajorant d + 11 / 3 * √z * gtail :=
        add_le_add (abs_sum_weightMassKernel_mul_squarefreeRemainder_le z) hsecond
    _ = 11 / 3 * √z * ∑' n, weightMassMajorant n := by
        rw [← mul_add, sum_Icc_add_tsum_nat_add summable_weightMassMajorant
          (by simp [weightMassMajorant]) N]
    _ ≤ 11 / 3 * √z * 50 := by gcongr; exact tsum_weightMassMajorant_le
    _ ≤ 200 * √z := by nlinarith [sqrt_nonneg z]

/-- **The weight mass is at most `1.53 z` from `10⁹` on**, the form of
`TauCeti.abs_selbergWeightMass_sub_le` that bounds the remainder of the weighted Selberg sieve:
`15 / π² < 1.52` and `200 √z ≤ 0.01 z` for `z ≥ 4 · 10⁸`. -/
theorem selbergWeightMass_le {z : ℝ} (hz : 10 ^ 9 ≤ z) : selbergWeightMass z ≤ 1.53 * z := by
  have h := (abs_le.1 (abs_selbergWeightMass_sub_le (by linarith))).2
  have hπ : 9.869 ≤ π ^ 2 := by nlinarith [pi_gt_d4]
  have hmain : 15 * z / π ^ 2 ≤ 1.52 * z := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsz : 20000 ≤ √z := (le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have herr : 200 * √z ≤ 0.01 * z := by
    have hzz : z = √z * √z := (mul_self_sqrt (by linarith)).symm
    nlinarith
  linarith

end TauCeti
