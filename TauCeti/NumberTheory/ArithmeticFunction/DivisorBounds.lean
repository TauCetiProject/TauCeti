/-
Copyright (c) 2026 The PrimeNumberTheoremAnd and Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PrimeNumberTheoremAnd contributors, The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.TwistedDivisorSum
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.SpecialFunctions.Log.ProdPowDvd
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
public import TauCeti.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.SumLogDiv.AddPow
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.Divisors
import TauCeti.NumberTheory.PrimeCounting

/-!
# Bounds for divisor sums

The absolute value of a complex twisted divisor sum is bounded by the ordinary divisor
sum. For exponent `e > 1`, exchanging complementary divisors bounds the latter by
`n^e ∑' d, d^(-e)`. In particular, the twisted sums are `O(n^e)`, uniformly in the
characters. These estimates control the Fourier coefficients of character Eisenstein series
of weight at least three. The restriction `e > 1` is essential: the reciprocal series
diverges at exponent one.

More generally, `sigma_le_rpow_mul_tsum` bounds `σₖ(n)` by `n^s ∑' d, d^(-s)`
when `k ≤ s` and `s > 1`. In particular, it bounds `σ₁(n)`
by `n^s ∑' d, d^(-s)` for every real `s > 1`. Thus `σ₁(n) = O(n^(1+ε))` for
every `ε > 0`, as needed for the exceptional weight-two Eisenstein series.

The divisor count also satisfies `d(n) ≤ Cε n^ε` for every `ε > 0`
(`exists_pos_card_divisors_le_rpow`), and so does every fixed power of it, for `n ≠ 0`
(`exists_pos_card_divisors_pow_le_rpow`). This controls weight-one Eisenstein coefficients.
The estimate follows from the prime-factor product for `d(n)`: sufficiently large primes
need no constant, while the finitely many small primes contribute a bounded factor.
For large `n` the power absorbs the constant: for every `δ > 0`, all sufficiently large `n`
satisfy `d(n) ≤ n^δ` (`eventually_card_divisors_le_rpow`).
Comparing every fixed Dirichlet-convolution power of zeta with a power of the divisor count
gives the same subpolynomial bound for every fixed order, including order zero.

For a real `x ≥ 1` and a natural number `n ≠ 0`, the power `x ^ Ω n` of the number of prime
factors counted with multiplicity is at most `n ^ log₂ x`
(`ArithmeticFunction.pow_cardFactors_le_rpow_logb`), from `2 ^ Ω n ≤ n` for `n ≠ 0`
(`ArithmeticFunction.two_pow_cardFactors_le`).

Wigert's theorem gives the maximal order of the divisor count on the logarithmic scale:
`limsup (log d(n) * log (log n) / log n) = log 2` (Hardy and Wright, Theorem 317). The upper half
is formalized as `eventually_card_divisors_le_exp`: for every `ε > 0`, all sufficiently large `n`
satisfy `d(n) ≤ exp ((log 2 + ε) * log n / log (log n))`. Since
`log d(n) = ∑_{p ∈ n.primeFactors} log (v_p(n) + 1)` (`Nat.log_card_divisors`), one splits the
finite set `n.primeFactors` (empty for `n = 0`) at a real cutoff `y > 1`. Each of the at most `y`
elements `p ≤ y` contributes at most `log (1 + log n / log 2)`, because `2 ^ v_p(n) ≤ n`. For the
elements `p > y`, the bound `v + 1 ≤ 2 ^ v` and
`∑_{p ∈ n.primeFactors} v_p(n) * log p = log n` (for `n ≠ 0`) give a total of at most
`log 2 * log n / log y`. This is `Nat.log_card_divisors_le`, valid for every `n` and `y > 1`.
With `y = (log n) ^ (1 - δ)` and `δ = ε / (2 * log 2 + ε)`, the bound for the first part is
negligible and the upper bound for the second part simplifies to
`(log 2 + ε / 2) * log n / log (log n)`. This splitting of the prime divisors at a power of
`log n` is the argument of Koukoulopoulos, Exercise 2.9.

The ordered divisor functions also satisfy coefficient-one harmonic and summatory mean
bounds, with natural cutoffs including zero and real cutoffs at least one. The pointwise
coefficient comparisons give explicit mean bounds for three to the number of distinct prime
factors and for the squared ordinary divisor count. The ordinary divisor count itself satisfies
`∑_{n ≤ Z} σ₀(n) ≤ Z (1 + log Z)`. Over the integers, the pairs `(c, d)` with `d ∣ c` and
`0 < |c| < Y` therefore number at most `4 Y (1 + log Y)`, where a pointwise bound for each
`σ₀(|c|)` would lose a power of `Y`.

The `j`-th power of the divisor count `τ(n)` satisfies the harmonic bound
`∑_{n ≤ N} τ(n) ^ j / n ≤ H_N ^ (2 ^ j)`
(`ArithmeticFunction.sum_Ioc_card_divisors_pow_div_le_harmonic_pow`, from the pointwise
comparison `ArithmeticFunction.card_divisors_pow_le_zeta_pow`), and the weight `τ(n) ^ j / n` is
submultiplicative (`Nat.card_divisors_pow_div_mul_le`).

The Nicolas–Tenenbaum bound `ArithmeticFunction.sum_Ioc_zeta_pow_le_div_factorial_mul_log_add_pow`
bounds `∑_{1 ≤ n ≤ x} τ_{k+1}(n)` by `x (log x + k)^k / k!` for real `x ≥ 1`, where
`τ_{k+1}(n)` counts ordered factorizations of `n` into `k + 1` positive integers. In
Bordellès' class-number estimates, one bounds the class number by such a divisor sum, taking
the order to be the field degree and the cutoff at least the Minkowski bound. The
Nicolas–Tenenbaum estimate then gives an explicit upper bound without a regulator term.

The coefficient-one summatory bound also shows that the number of `j`-tuples of positive integers
with product at most `N` is `o(N (log N) ^ m)` for every `m ≥ j`
(`ArithmeticFunction.tendsto_card_prod_le_div_of_le`).

These mean bounds extend Arend Mellendijk's 2023 formalization of the squarefree divisor
majorants in [Prime Number Theorem and More][PNT-Aux]. Heath-Brown's Lemma 3.1, in notes by
Boris Moroz, treats that squarefree harmonic estimate and a coarser summatory logarithmic
exponent; the bounds here sum over all positive integers and improve the summatory exponent.

[PNT-Aux]: https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/3d28926f52e7cfcb2f872dcff7c6a5266579f7e5/PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/AuxResults.lean

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §5.9, Proposition 5.9.1.
* O. Bordellès, *Explicit upper bounds for the average order of d_n(m) and application to class
  number*, J. Inequal. Pure Appl. Math. 3 (2002), Art. 38, equation (1.2).
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Theorem 317.
* D. Koukoulopoulos, *The Distribution of Prime Numbers*, Graduate Studies in Mathematics 203,
  AMS (2019), Exercise 2.9(b), (e), (f), pp. 33–34.
-/

public noncomputable section

namespace TauCeti

/-- The norm of a twisted divisor sum is at most the ordinary real divisor sum. -/
theorem norm_twistedDivisorSum_le (e : ℕ) {u v : ℕ}
    (psi : DirichletCharacter ℂ u) (phi : DirichletCharacter ℂ v) (n : ℕ) :
    ‖DirichletCharacter.twistedDivisorSum e psi phi n‖ ≤
      ∑ d ∈ n.divisors, (d : ℝ) ^ e := by
  rw [DirichletCharacter.twistedDivisorSum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  calc
    ‖psi (n / d)‖ * ‖phi d‖ * (d : ℝ) ^ e ≤ 1 * 1 * (d : ℝ) ^ e := by
      gcongr
      · exact DirichletCharacter.norm_le_one _ _
      · exact DirichletCharacter.norm_le_one _ _
    _ = (d : ℝ) ^ e := by ring

/-- For `k ≤ s` and `s > 1`, the divisor sum `σₖ(n)` is bounded by `n^s` times the
convergent reciprocal-power series. This includes `n = 0`, where the divisor sum is zero. -/
theorem sigma_le_rpow_mul_tsum (k : ℕ) {s : ℝ} (hk : (k : ℝ) ≤ s) (hs : 1 < s)
    (n : ℕ) :
    (ArithmeticFunction.sigma k n : ℝ) ≤
      (n : ℝ) ^ s * ∑' d : ℕ, ((d : ℝ) ^ s)⁻¹ := by
  have hsum := Real.summable_nat_rpow_inv.mpr hs
  rw [ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum]
  calc
    (∑ d ∈ n.divisors, (((n / d) ^ k : ℕ) : ℝ)) ≤
        ∑ d ∈ n.divisors, (n : ℝ) ^ s * ((d : ℝ) ^ s)⁻¹ := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
      have hq : 1 ≤ ((n / d : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
      calc
        _ = ((n / d : ℕ) : ℝ) ^ (k : ℝ) := by
          rw [Nat.cast_pow, Real.rpow_natCast]
        _ ≤ ((n / d : ℕ) : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le hq hk
        _ = (n : ℝ) ^ s * ((d : ℝ) ^ s)⁻¹ := by
          rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0,
            Real.div_rpow (Nat.cast_nonneg n) (Nat.cast_nonneg d), div_eq_mul_inv]
    _ = (n : ℝ) ^ s * ∑ d ∈ n.divisors, ((d : ℝ) ^ s)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (n : ℝ) ^ s * ∑' d : ℕ, ((d : ℝ) ^ s)⁻¹ := by
      gcongr
      exact hsum.sum_le_tsum n.divisors (fun d _ ↦ by positivity)

/-- For exponent greater than one, a divisor sum is bounded by `n^e` times the convergent
reciprocal-power series. This includes `n = 0`, whose divisor set is empty. -/
theorem sum_divisors_pow_le (e : ℕ) (he : 1 < e) (n : ℕ) :
    ∑ d ∈ n.divisors, (d : ℝ) ^ e ≤
      (n : ℝ) ^ e * ∑' d : ℕ, ((d : ℝ) ^ e)⁻¹ := by
  simpa only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow,
    Real.rpow_natCast] using sigma_le_rpow_mul_tsum e le_rfl (by exact_mod_cast he) n

/-- Bound a factor in the divisor-count product, with a correction only below the cutoff. -/
private theorem prime_factor_divisor_count_le {ε : ℝ} (hε : 0 < ε) {P : ℕ}
    (hP : ∀ p : ℕ, P ≤ p → 2 ≤ (p : ℝ) ^ ε) {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (n.factorization p + 1 : ℝ) ≤
      (if p < P then 2 ^ ε / (2 ^ ε - 1) else 1) *
        ((p : ℝ) ^ ε) ^ n.factorization p := by
  let b : ℝ := 2 ^ ε
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hε
  split_ifs with h
  · -- Bernoulli's inequality bounds the contribution of every small prime uniformly.
    have he := one_add_mul_le_pow (a := b - 1) (by linarith : -2 ≤ b - 1)
      (n.factorization p)
    rw [add_sub_cancel] at he
    have hpow : 1 ≤ b ^ n.factorization p := one_le_pow₀ hb.le
    have hmul : (n.factorization p + 1 : ℝ) * (b - 1) ≤ b * b ^ n.factorization p := by
      nlinarith
    calc
      _ ≤ b / (b - 1) * b ^ n.factorization p := by
        simpa only [div_mul_eq_mul_div] using (le_div_iff₀ (sub_pos.mpr hb)).mpr hmul
      _ ≤ b / (b - 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
        gcongr
        exact Real.rpow_le_rpow (by norm_num)
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le) hε.le
  · rw [one_mul]
    have htwo := hP p (by omega)
    have he : n.factorization p + 1 ≤ 2 ^ n.factorization p := Nat.lt_two_pow_self
    exact (by exact_mod_cast he : (n.factorization p + 1 : ℝ) ≤
      (2 : ℝ) ^ n.factorization p).trans (pow_le_pow_left₀ (by norm_num) htwo _)

/-- For every positive real `ε`, the number of divisors of `n` is bounded by `C n^ε`
with a positive constant independent of `n`. This includes `n = 0`, whose divisor set is empty. -/
theorem exists_pos_card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (2 : ℝ)))
  let A : ℝ := 2 ^ ε / (2 ^ ε - 1)
  have hb : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hA : 1 ≤ A := (le_div_iff₀ (sub_pos.mpr hb)).mpr (by linarith)
  refine ⟨A ^ P, by positivity, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hε.ne']
  have hprod : (∏ p ∈ n.primeFactors, (if p < P then A else 1)) ≤ A ^ P := by
    rw [← Finset.prod_filter]
    simpa using Finset.prod_le_prod_of_subset_of_one_le₀
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun _ _ ↦ hA.trans' zero_le_one) (fun _ _ _ ↦ hA)
  have hfactor : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm ε,
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    norm_cast
    rw [← Nat.prod_primeFactors_pow_factorization hn]
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := by
      rw [Nat.card_divisors hn, Nat.cast_prod]
      simp
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < P then A else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        (fun _ hp ↦ prime_factor_divisor_count_le hε hP hp)
    _ = (∏ p ∈ n.primeFactors, (if p < P then A else 1)) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hfactor]
    _ ≤ A ^ P * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hprod (by positivity)

/-- For every positive real `δ`, all sufficiently large natural numbers `n` have at most `n^δ`
divisors: the constant of `exists_pos_card_divisors_le_rpow` at `ε = δ / 2` is eventually at
most `n^(δ / 2)`. -/
theorem eventually_card_divisors_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, (n.divisors.card : ℝ) ≤ (n : ℝ) ^ δ := by
  obtain ⟨C, -, hC⟩ := exists_pos_card_divisors_le_rpow (half_pos hδ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_const_mul_rpow_le_rpow (half_lt_self hδ) C)] with n hn
  exact (hC n).trans hn

/-- Every fixed power of the number of divisors is subpolynomial: for each `k` and each `ε > 0`
there is a positive constant `C` with `τ(n) ^ k ≤ C n ^ ε` for every `n ≠ 0`. -/
theorem exists_pos_card_divisors_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ^ k ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, hbound⟩ := exists_pos_card_divisors_le_rpow
    (show 0 < ε / (k + 1 : ℝ) by positivity)
  refine ⟨C ^ (k + 1), by positivity, fun n hn ↦ ?_⟩
  have hcard : 1 ≤ n.divisors.card :=
    Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩)
  calc (n.divisors.card : ℝ) ^ k ≤ (n.divisors.card : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast hcard) (Nat.le_succ _)
    _ ≤ (C * (n : ℝ) ^ (ε / (k + 1 : ℝ))) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) (hbound n) _
    _ = C ^ (k + 1) * (n : ℝ) ^ ε := by
        rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n),
          Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (by positivity)]

end TauCeti

namespace ArithmeticFunction

open Finset Nat
open scoped zeta

/-- Every fixed Dirichlet-convolution power of zeta is subpolynomial. The bound includes
order zero, which is the convolution identity, and index zero, where every coefficient is zero. -/
theorem exists_pos_zeta_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((ζ ^ k : ArithmeticFunction ℕ) n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  cases k with
  | zero =>
    refine ⟨1, by norm_num, fun n ↦ ?_⟩
    by_cases hn : n = 1
    · simp [hn]
    · simp only [pow_zero, ArithmeticFunction.one_apply_ne hn, Nat.cast_zero]
      positivity
  | succ k =>
    obtain ⟨C, hC, hbound⟩ := TauCeti.exists_pos_card_divisors_pow_le_rpow k hε
    refine ⟨C, hC, fun n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow hε.ne']
    calc ((ζ ^ (k + 1)) n : ℝ) ≤ (n.divisors.card : ℝ) ^ k := by
          exact_mod_cast zeta_pow_succ_apply_le_card_divisors_pow k n
      _ ≤ C * (n : ℝ) ^ ε := hbound n hn

open scoped ArithmeticFunction.Omega in
/-- For a real number `x ≥ 1` and a nonzero natural number `n`, `x ^ Ω n ≤ n ^ log₂ x`, with the
natural-number exponent `Ω n` on the left and the real exponent `Real.logb 2 x` on the right.
It follows from `2 ^ Ω n ≤ n` (`ArithmeticFunction.two_pow_cardFactors_le`). -/
theorem pow_cardFactors_le_rpow_logb {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    x ^ Ω n ≤ (n : ℝ) ^ Real.logb 2 x := by
  calc x ^ Ω n = ((2 : ℝ) ^ (Ω n : ℝ)) ^ Real.logb 2 x := by
        rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
    _ ≤ (n : ℝ) ^ Real.logb 2 x := by
        gcongr
        · exact Real.logb_nonneg (by norm_num) hx
        · rw [Real.rpow_natCast]
          exact_mod_cast two_pow_cardFactors_le hn


open scoped omega

private theorem sum_zeta_pow_succ_div_eq (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, ((ζ ^ (k + 1)) n : ℝ) / n) =
      ∑ d ∈ Ioc 0 N, ((ζ ^ k) d : ℝ) / d *
        ∑ m ∈ Ioc 0 (N / d), (m : ℝ)⁻¹ := by
  have h := sum_Ioc_mul_eq_sum_sum
    ((((ζ ^ k : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)).pdiv ↑ArithmeticFunction.id)
    (((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).pdiv ↑ArithmeticFunction.id) N
  have hdiv :
      ((((ζ ^ k : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) * ↑ζ).pdiv
        ↑ArithmeticFunction.id) =
      (((ζ ^ k : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).pdiv ↑ArithmeticFunction.id) *
        (((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).pdiv ↑ArithmeticFunction.id) := by
    ext n
    simp only [pdiv_apply, natCoe_apply, id_apply, ArithmeticFunction.mul_apply, sum_div]
    apply sum_congr rfl
    intro a ha
    have hprod := (Nat.mem_divisorsAntidiagonal.mp ha).1
    rw [← hprod, Nat.cast_mul, mul_div_mul_comm]
  rw [← hdiv, ← natCoe_mul, ← pow_succ] at h
  have hinv (m : ℕ) :
      (((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).pdiv ↑ArithmeticFunction.id) m =
        (m : ℝ)⁻¹ := by
    by_cases hm : m = 0 <;> simp [hm, pdiv_apply, natCoe_apply, id_apply, zeta_apply]
  simp_rw [hinv] at h
  simpa only [pdiv_apply, natCoe_apply, id_apply] using h

/-- The harmonic mean of the fixed-order divisor function is bounded by a power of the
ordinary harmonic sum, including cutoff zero and convolution order zero. -/
theorem sum_Ioc_zeta_pow_div_le_harmonic_pow (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, ((ζ ^ k) n : ℝ) / n) ≤ (harmonic N : ℝ) ^ k := by
  have hH : 0 ≤ (harmonic N : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact sum_nonneg fun n _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)
  induction k with
  | zero =>
    simp only [pow_zero, ArithmeticFunction.one_apply, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ite_div, one_div, zero_div]
    rw [sum_ite_eq']
    split_ifs <;> norm_num
  | succ k ih =>
    rw [sum_zeta_pow_succ_div_eq, pow_succ]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, ((ζ ^ k) d : ℝ) / d * (harmonic N : ℝ) := by
        apply sum_le_sum
        intro d _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
          ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
        exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self N d))
          (by intros; positivity)
      _ = (∑ d ∈ Ioc 0 N, ((ζ ^ k) d : ℝ) / d) * (harmonic N : ℝ) := by
        rw [sum_mul]
      _ ≤ (harmonic N : ℝ) ^ k * (harmonic N : ℝ) :=
        mul_le_mul_of_nonneg_right ih hH

/-- The summatory fixed-order divisor function has the corresponding harmonic bound. -/
theorem sum_Ioc_zeta_pow_le_mul_harmonic_pow (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, ((ζ ^ k) n : ℝ)) ≤
      N * (harmonic N : ℝ) ^ (k - 1) := by
  cases k with
  | zero =>
    by_cases hN : N = 0
    · simp [hN]
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
      simp [ArithmeticFunction.one_apply, sum_ite_eq', hN1]
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have heq := sum_Ioc_mul_zeta_eq_sum (ζ ^ k) N (R := ℕ)
    simp only [natCoe_nat] at heq
    rw [pow_succ, ← Nat.cast_sum, heq, Nat.cast_sum]
    simp only [Nat.cast_mul]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, ((ζ ^ k) d : ℝ) * ((N : ℝ) / d) := by
        apply sum_le_sum
        intro d _
        exact mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)
      _ = N * ∑ d ∈ Ioc 0 N, ((ζ ^ k) d : ℝ) / d := by
        rw [mul_sum]
        apply sum_congr rfl
        intro d _
        ring
      _ ≤ N * (harmonic N : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (sum_Ioc_zeta_pow_div_le_harmonic_pow k N) (by positivity)

/-- The harmonic ordered-divisor bound with a real cutoff and coefficient one. -/
theorem sum_Ioc_zeta_pow_div_le_one_add_log_pow (k : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) :
    (∑ n ∈ Ioc 0 ⌊Z⌋₊, ((ζ ^ k) n : ℝ) / n) ≤ (1 + Real.log Z) ^ k := by
  have hH : 0 ≤ (harmonic ⌊Z⌋₊ : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact sum_nonneg fun n _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)
  exact (sum_Ioc_zeta_pow_div_le_harmonic_pow k ⌊Z⌋₊).trans
    (pow_le_pow_left₀ hH (harmonic_floor_le_one_add_log Z hZ) k)

/-- `τ(n) ^ j / n ≤ (ζ ^ (2 ^ j)) n / n` for every `n`, including `n = 0`, where both sides are
`0`. -/
private theorem card_divisors_pow_div_le_zeta_pow_div (j n : ℕ) :
    (#n.divisors : ℝ) ^ j / n ≤ ((ζ ^ 2 ^ j) n : ℝ) / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact div_le_div_of_nonneg_right (mod_cast card_divisors_pow_le_zeta_pow j hn) n.cast_nonneg

/-- For all `j` and `N`, `∑_{1 ≤ n ≤ N} τ(n) ^ j / n ≤ H_N ^ (2 ^ j)`, where `τ(n)` is the number
of divisors of `n` and `H_N` is the harmonic number. Both sides are `0` at `N = 0`. -/
theorem sum_Ioc_card_divisors_pow_div_le_harmonic_pow (j N : ℕ) :
    ∑ n ∈ Ioc 0 N, (#n.divisors : ℝ) ^ j / n ≤ (harmonic N : ℝ) ^ 2 ^ j :=
  (sum_le_sum fun n _ ↦ card_divisors_pow_div_le_zeta_pow_div j n).trans
    (sum_Ioc_zeta_pow_div_le_harmonic_pow (2 ^ j) N)

/-- For every `j` and every real `Z ≥ 1`,
`∑_{1 ≤ n ≤ Z} τ(n) ^ j / n ≤ (1 + log Z) ^ (2 ^ j)`, where `τ(n)` is the number of divisors of
`n`. -/
theorem sum_Ioc_card_divisors_pow_div_le_one_add_log_pow (j : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) :
    ∑ n ∈ Ioc 0 ⌊Z⌋₊, (#n.divisors : ℝ) ^ j / n ≤ (1 + Real.log Z) ^ 2 ^ j :=
  (sum_le_sum fun n _ ↦ card_divisors_pow_div_le_zeta_pow_div j n).trans
    (sum_Ioc_zeta_pow_div_le_one_add_log_pow (2 ^ j) hZ)

/-- The summatory ordered-divisor bound with a real cutoff and coefficient one. -/
theorem sum_Ioc_zeta_pow_le_mul_one_add_log_pow (k : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) :
    (∑ n ∈ Ioc 0 ⌊Z⌋₊, ((ζ ^ k) n : ℝ)) ≤
      Z * (1 + Real.log Z) ^ (k - 1) := by
  have hH : 0 ≤ (harmonic ⌊Z⌋₊ : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact sum_nonneg fun n _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)
  exact (sum_Ioc_zeta_pow_le_mul_harmonic_pow k ⌊Z⌋₊).trans
    (mul_le_mul (Nat.floor_le (zero_le_one.trans hZ))
      (pow_le_pow_left₀ hH (harmonic_floor_le_one_add_log Z hZ) (k - 1))
      (pow_nonneg hH _) (zero_le_one.trans hZ))

/-- The Nicolas–Tenenbaum bound for the summatory ordered divisor function of order `k + 1`,
valid for real cutoffs at least one. See Bordellès (2002), equation (1.2). -/
theorem sum_Ioc_zeta_pow_le_div_factorial_mul_log_add_pow (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, ((ζ ^ (k + 1)) n : ℝ)) ≤
      x / (k.factorial : ℝ) * (Real.log x + k) ^ k := by
  induction k generalizing x with
  | zero =>
    simpa only [Nat.zero_add, pow_zero, div_one, mul_one, Nat.factorial_zero, Nat.cast_one,
      Nat.sub_self] using sum_Ioc_zeta_pow_le_mul_one_add_log_pow 1 hx
  | succ k ih =>
    have hconv :
        (∑ n ∈ Ioc 0 ⌊x⌋₊, ((ζ ^ (k + 1 + 1)) n : ℝ)) =
          ∑ d ∈ Ioc 0 ⌊x⌋₊, ∑ m ∈ Ioc 0 ⌊x / (d : ℝ)⌋₊, ((ζ ^ (k + 1)) m : ℝ) := by
      rw [pow_succ' ζ (k + 1), ← Nat.cast_sum, sum_Ioc_mul_eq_sum_sum, Nat.cast_sum]
      refine sum_congr rfl fun d hd ↦ ?_
      rw [zeta_apply_ne (mem_Ioc.mp hd).1.ne', one_mul, Nat.cast_sum, Nat.floor_div_natCast]
    rw [hconv]
    calc
      _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, (x / d) / (k.factorial : ℝ) *
          (Real.log (x / d) + k) ^ k := by
        refine sum_le_sum fun d hd ↦ ih ?_
        have hm := mem_Ioc.mp hd
        have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hm.1
        rw [le_div_iff₀ hd₀, one_mul]
        exact (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (zero_le_one.trans hx))
      _ = x / (k.factorial : ℝ) *
          ∑ d ∈ Ioc 0 ⌊x⌋₊, (Real.log (x / d) + k) ^ k / d := by
        rw [mul_sum]
        exact sum_congr rfl fun d _ ↦ by ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left
          (TauCeti.sum_Ioc_log_div_add_pow_div_le k hx (Nat.cast_nonneg k))
          (by positivity)).trans_eq ?_
        rw [Nat.factorial_succ, Nat.cast_mul, div_mul_eq_div_div]
        push_cast
        ring

/-- A coefficient-one summatory bound for three to the number of distinct prime factors. -/
theorem sum_Ioc_three_pow_cardDistinctFactors_le_mul_one_add_log_sq {Z : ℝ} (hZ : 1 ≤ Z) :
    (∑ n ∈ Ioc 0 ⌊Z⌋₊, (3 : ℝ) ^ ω n) ≤ Z * (1 + Real.log Z) ^ 2 := by
  refine le_trans (sum_le_sum fun n hn ↦ ?_) (sum_Ioc_zeta_pow_le_mul_one_add_log_pow 3 hZ)
  exact_mod_cast pow_cardDistinctFactors_le_zeta_pow 3 (ne_of_gt (mem_Ioc.mp hn).1)

/-- A coefficient-one summatory bound for the squared ordinary divisor function. -/
theorem sum_Ioc_sigma_zero_sq_le_mul_one_add_log_cube {Z : ℝ} (hZ : 1 ≤ Z) :
    (∑ n ∈ Ioc 0 ⌊Z⌋₊, (sigma 0 n : ℝ) ^ 2) ≤ Z * (1 + Real.log Z) ^ 3 := by
  refine le_trans (sum_le_sum fun n _ ↦ ?_) (sum_Ioc_zeta_pow_le_mul_one_add_log_pow 4 hZ)
  exact_mod_cast sigma_zero_sq_le_zeta_pow_four n

/-- The summatory divisor function satisfies `∑_{n ≤ Z} σ₀(n) ≤ Z (1 + log Z)` for `Z ≥ 1`. -/
theorem sum_Ioc_sigma_zero_le_mul_one_add_log {Z : ℝ} (hZ : 1 ≤ Z) :
    (∑ n ∈ Ioc 0 ⌊Z⌋₊, (sigma 0 n : ℝ)) ≤ Z * (1 + Real.log Z) := by
  simpa only [sq, zeta_mul_zeta, Nat.add_one_sub_one, pow_one] using
    sum_Ioc_zeta_pow_le_mul_one_add_log_pow 2 hZ

open Filter Topology in
/-- The number of `j`-tuples of positive integers with product at most `N` is of smaller order than
`N (log N) ^ m` if `j ≤ m`. -/
theorem tendsto_card_prod_le_div_of_le {j m : ℕ} (hjm : j ≤ m) :
    Tendsto (fun N : ℕ ↦
      (#{a ∈ Fintype.piFinset fun _ : Fin j ↦ Icc 1 N | ∏ i, a i ≤ N} : ℝ) /
        (N * Real.log N ^ m)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpos (N : ℕ) : 0 ≤
      (#{a ∈ Fintype.piFinset fun _ : Fin j ↦ Icc 1 N | ∏ i, a i ≤ N} : ℝ) /
        (N * Real.log N ^ m) := by positivity
  rcases j with _ | j
  · -- There is at most one tuple of length zero.
    refine squeeze_zero' (.of_forall hpos) ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with N hL hN
    have hcard : #{a ∈ Fintype.piFinset fun _ : Fin 0 ↦ Icc 1 N | ∏ i, a i ≤ N} ≤ 1 :=
      card_le_one_of_subsingleton _
    gcongr
    · exact_mod_cast hcard
    · exact le_mul_of_one_le_right (Nat.cast_nonneg N) (one_le_pow₀ hL)
  · refine squeeze_zero' (.of_forall hpos) ?_ (hlog.const_div_atTop ((2 : ℝ) ^ j))
    filter_upwards [hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with N hL hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hcard := sum_Ioc_zeta_pow_le_mul_one_add_log_pow (j + 1) hN1
    rw [Nat.floor_natCast, ← Nat.cast_sum, Nat.add_sub_cancel,
      ← card_piFinset_Icc_filter_prod_le_eq_sum_zeta_pow] at hcard
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ N * (1 + Real.log N) ^ j * Real.log N := by gcongr
      _ ≤ N * (2 * Real.log N) ^ j * Real.log N := by gcongr; linarith
      _ = 2 ^ j * (N * Real.log N ^ (j + 1)) := by ring
      _ ≤ 2 ^ j * (N * Real.log N ^ m) := by gcongr

end ArithmeticFunction

namespace TauCeti

open Finset

/-- An integer pair `(c, d)` with `d ∣ c` and `0 < |c| < Y` has `c = ±a` for a natural number
`0 < a ≤ Y`, and `d` an integer divisor of `a`. -/
private theorem setOf_ne_zero_and_abs_lt_and_dvd_subset (Y : ℝ) :
    {p : ℤ × ℤ | p.1 ≠ 0 ∧ |(p.1 : ℝ)| < Y ∧ p.2 ∣ p.1} ⊆
      ↑((Ioc 0 ⌊Y⌋₊).biUnion fun a : ℕ ↦ ({(a : ℤ), -(a : ℤ)} : Finset ℤ) ×ˢ (a : ℤ).divisors) := by
  rintro ⟨c, d⟩ ⟨hc, hcY, hd⟩
  simp only [coe_biUnion, coe_Ioc, Set.mem_iUnion, Set.mem_Ioc, coe_product, Set.mem_prod,
    mem_coe, mem_insert, mem_singleton, Int.mem_divisors, exists_prop]
  refine ⟨c.natAbs, ⟨Int.natAbs_pos.mpr hc, Nat.le_floor ?_⟩, Int.natAbs_eq c,
    Int.dvd_natAbs.mpr hd, by simpa using hc⟩
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact hcY.le

/-- There are finitely many integer pairs `(c, d)` with `d ∣ c` and `0 < |c| < Y`. -/
theorem finite_setOf_ne_zero_and_abs_lt_and_dvd (Y : ℝ) :
    {p : ℤ × ℤ | p.1 ≠ 0 ∧ |(p.1 : ℝ)| < Y ∧ p.2 ∣ p.1}.Finite :=
  (finite_toSet _).subset (setOf_ne_zero_and_abs_lt_and_dvd_subset Y)

/-- The integer pairs `(c, d)` with `d ∣ c` and `0 < |c| < Y` number at most `4 Y (1 + log Y)`
for `Y ≥ 1`. This is the summatory divisor bound over the integers, both signs of `c` and of
`d` being counted. -/
theorem ncard_setOf_ne_zero_and_abs_lt_and_dvd_le {Y : ℝ} (hY : 1 ≤ Y) :
    ({p : ℤ × ℤ | p.1 ≠ 0 ∧ |(p.1 : ℝ)| < Y ∧ p.2 ∣ p.1}.ncard : ℝ) ≤
      4 * (Y * (1 + Real.log Y)) := by
  classical
  -- Each `a` contributes two signs of `c` and the `2 σ₀(a)` integer divisors of `a`.
  have hcard : {p : ℤ × ℤ | p.1 ≠ 0 ∧ |(p.1 : ℝ)| < Y ∧ p.2 ∣ p.1}.ncard ≤
      ∑ a ∈ Ioc 0 ⌊Y⌋₊, 4 * ArithmeticFunction.sigma 0 a := by
    refine (Set.ncard_le_ncard (setOf_ne_zero_and_abs_lt_and_dvd_subset Y)
      (finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine card_biUnion_le.trans (sum_le_sum fun a _ ↦ ?_)
    rw [card_product, Int.card_divisors, Int.natAbs_natCast,
      ArithmeticFunction.sigma_zero_apply]
    have := Nat.mul_le_mul_right (2 * #a.divisors)
      (card_le_two : #({(a : ℤ), -(a : ℤ)} : Finset ℤ) ≤ 2)
    omega
  calc ({p : ℤ × ℤ | p.1 ≠ 0 ∧ |(p.1 : ℝ)| < Y ∧ p.2 ∣ p.1}.ncard : ℝ)
      ≤ ∑ a ∈ Ioc 0 ⌊Y⌋₊, 4 * (ArithmeticFunction.sigma 0 a : ℝ) := by exact_mod_cast hcard
    _ = 4 * ∑ a ∈ Ioc 0 ⌊Y⌋₊, (ArithmeticFunction.sigma 0 a : ℝ) := (mul_sum _ _ _).symm
    _ ≤ 4 * (Y * (1 + Real.log Y)) := by
        gcongr
        exact ArithmeticFunction.sum_Ioc_sigma_zero_le_mul_one_add_log hY

end TauCeti

/-! ### The maximal order of the divisor count: upper bound -/

namespace Nat

open Finset

/-- For all `d` and `l` and every `j`, `τ(d l) ^ j / (d l) ≤ (τ(d) ^ j / d) (τ(l) ^ j / l)` in a
linearly ordered field, where `τ(n)` is the number of divisors of `n`: the weight `τ(n) ^ j / n`
is submultiplicative, by `Nat.card_divisors_mul_le`. -/
theorem card_divisors_pow_div_mul_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (j d l : ℕ) :
    (#(d * l).divisors : K) ^ j / (d * l : ℕ) ≤
      (#d.divisors : K) ^ j / d * ((#l.divisors : K) ^ j / l) := by
  rw [_root_.div_mul_div_comm, ← Nat.cast_mul, ← mul_pow, ← Nat.cast_mul]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (mod_cast Nat.card_divisors_mul_le d l) j)
    (Nat.cast_nonneg _)

variable {y : ℝ}

/-- The elements `p ≤ y` of `n.primeFactors` contribute at most
`y * log (1 + log n / log 2)` to `log d(n) = ∑_{p ∈ n.primeFactors} log (v_p(n) + 1)`, for every
real `y ≥ 0`. For `n = 0` the set `n.primeFactors` is empty and the sum is zero. Together with
the bound for the elements `p > y` this gives `Nat.log_card_divisors_le`. -/
theorem sum_primeFactors_filter_le_log_factorization_add_one_le (n : ℕ) (hy : 0 ≤ y) :
    ∑ p ∈ n.primeFactors with ((p : ℕ) : ℝ) ≤ y, Real.log (n.factorization p + 1) ≤
      y * Real.log (1 + Real.log n / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB : 0 ≤ Real.log (1 + Real.log n / Real.log 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (Real.log_natCast_nonneg n) hlog2.le))
  have hterm : ∀ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ y),
      Real.log (n.factorization p + 1) ≤ Real.log (1 + Real.log n / Real.log 2) := by
    intro p hp
    have hpn := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    have hpow : (2 : ℝ) ^ n.factorization p ≤ n := by
      exact_mod_cast (Nat.pow_le_pow_left hpn.1.two_le _).trans (Nat.ordProj_le p hpn.2.2)
    have hv : (n.factorization p : ℝ) ≤ Real.log n / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr (Real.le_log_of_pow_le two_pos hpow)
    exact Real.log_le_log (by positivity) (by linarith)
  have hcard : (#{p ∈ n.primeFactors | ((p : ℕ) : ℝ) ≤ y} : ℝ) ≤ y := by
    have hsub : {p ∈ n.primeFactors | ((p : ℕ) : ℝ) ≤ y} ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primesLE.2 ⟨Nat.le_floor hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    calc (#{p ∈ n.primeFactors | ((p : ℕ) : ℝ) ≤ y} : ℝ) ≤ Nat.primeCounting ⌊y⌋₊ := by
          exact_mod_cast (Finset.card_le_card hsub).trans_eq
            (Nat.primesLE_card_eq_primeCounting _)
      _ ≤ ⌊y⌋₊ := by exact_mod_cast Nat.primeCounting_le_self _
      _ ≤ y := Nat.floor_le hy
  calc ∑ p ∈ n.primeFactors with ((p : ℕ) : ℝ) ≤ y, Real.log (n.factorization p + 1)
      ≤ #{p ∈ n.primeFactors | ((p : ℕ) : ℝ) ≤ y} • Real.log (1 + Real.log n / Real.log 2) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = #{p ∈ n.primeFactors | ((p : ℕ) : ℝ) ≤ y} * Real.log (1 + Real.log n / Real.log 2) :=
        nsmul_eq_mul _ _
    _ ≤ y * Real.log (1 + Real.log n / Real.log 2) := mul_le_mul_of_nonneg_right hcard hB

/-- The elements `p > y` of `n.primeFactors` contribute at most `log 2 * log n / log y` to
`log d(n) = ∑_{p ∈ n.primeFactors} log (v_p(n) + 1)`, for every real `y > 1`. For `n = 0` the set
`n.primeFactors` is empty and the sum is zero. Together with the bound for the elements `p ≤ y`
this gives `Nat.log_card_divisors_le`. -/
theorem sum_primeFactors_filter_gt_log_factorization_add_one_le (n : ℕ) (hy : 1 < y) :
    ∑ p ∈ n.primeFactors with y < ((p : ℕ) : ℝ), Real.log (n.factorization p + 1) ≤
      Real.log 2 * Real.log n / Real.log y := by
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hterm : ∀ p ∈ n.primeFactors.filter (fun p : ℕ ↦ y < (p : ℝ)),
      Real.log (n.factorization p + 1) ≤
        Real.log 2 / Real.log y * (n.factorization p * Real.log p) := by
    intro p hp
    have hyp : y < p := (Finset.mem_filter.mp hp).2
    have hpow : (n.factorization p + 1 : ℝ) ≤ 2 ^ n.factorization p := by
      exact_mod_cast Nat.add_one_le_iff.2 Nat.lt_two_pow_self
    have h1 : Real.log (n.factorization p + 1) ≤ n.factorization p * Real.log 2 :=
      (Real.le_pow_iff_log_le (by positivity) two_pos).mp hpow
    have h2 : Real.log y ≤ Real.log p := Real.log_le_log (by linarith) hyp.le
    have h3 : (n.factorization p : ℝ) * Real.log 2 * Real.log y ≤
        Real.log 2 * (n.factorization p * Real.log p) := by
      nlinarith [mul_nonneg (n.factorization p).cast_nonneg (Real.log_pos one_lt_two).le]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlogy]
    exact (mul_le_mul_of_nonneg_right h1 hlogy.le).trans h3
  have hsum : ∑ p ∈ n.primeFactors with y < ((p : ℕ) : ℝ),
      (n.factorization p * Real.log p : ℝ) ≤ Real.log n :=
    n.sum_factorization_mul_log_le_log _
  calc ∑ p ∈ n.primeFactors with y < ((p : ℕ) : ℝ), Real.log (n.factorization p + 1)
      ≤ ∑ p ∈ n.primeFactors with y < ((p : ℕ) : ℝ),
          Real.log 2 / Real.log y * (n.factorization p * Real.log p) := Finset.sum_le_sum hterm
    _ = Real.log 2 / Real.log y *
          ∑ p ∈ n.primeFactors with y < ((p : ℕ) : ℝ), (n.factorization p * Real.log p : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.log 2 / Real.log y * Real.log n :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg (Real.log_pos one_lt_two).le hlogy.le)
    _ = Real.log 2 * Real.log n / Real.log y := by ring

/-- For every natural number `n` and every real cutoff `y > 1`, the logarithm of the number of
divisors of `n` is at most `y * log (1 + log n / log 2) + log 2 * log n / log y`. -/
theorem log_card_divisors_le (n : ℕ) (hy : 1 < y) :
    Real.log (#n.divisors) ≤
      y * Real.log (1 + Real.log n / Real.log 2) + Real.log 2 * Real.log n / Real.log y := by
  rw [log_card_divisors,
    ← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p : ℕ ↦ (p : ℝ) ≤ y)]
  simp only [not_le]
  exact _root_.add_le_add
    (sum_primeFactors_filter_le_log_factorization_add_one_le n (by linarith))
    (sum_primeFactors_filter_gt_log_factorization_add_one_le n hy)

end Nat

namespace TauCeti

open Filter Real

/-- **Upper bound for the maximal order of the divisor function** (Wigert). For every `ε > 0`,
every sufficiently large natural number `n` has at most
`exp ((log 2 + ε) * log n / log (log n))` divisors. -/
theorem eventually_card_divisors_le_exp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n.divisors.card : ℝ) ≤ exp ((log 2 + ε) * log n / log (log n)) := by
  have hD : 0 < 2 * log 2 + ε := by positivity
  have hδ : 0 < ε / (2 * log 2 + ε) := div_pos hε hD
  have hδ1 : 1 - ε / (2 * log 2 + ε) = 2 * log 2 / (2 * log 2 + ε) := by
    field_simp
    ring
  have hδ1pos : 0 < 1 - ε / (2 * log 2 + ε) := by
    rw [hδ1]
    positivity
  have htend : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually
      ((isLittleO_rpow_one_sub_mul_log_one_add_div_div_log_atTop hδ (log 2)).bound (half_pos hε)),
    htend.eventually (eventually_gt_atTop 1)] with n hsmall hL
  have hlogL : 0 < log (log n) := log_pos hL
  rw [norm_of_nonneg (div_nonneg (by linarith) hlogL.le), hδ1] at hsmall
  have hsmall' := (le_norm_self _).trans hsmall
  have hy : 1 < log n ^ (1 - ε / (2 * log 2 + ε)) := one_lt_rpow hL hδ1pos
  have hbound := Nat.log_card_divisors_le n hy
  rw [log_rpow (by linarith), hδ1] at hbound
  have hlarge : log 2 * log n / (2 * log 2 / (2 * log 2 + ε) * log (log n)) =
      (log 2 + ε / 2) * log n / log (log n) := by
    field_simp
  rw [hlarge] at hbound
  refine le_exp_of_log_le ?_
  calc log (n.divisors.card : ℝ)
      ≤ ε / 2 * (log n / log (log n)) + (log 2 + ε / 2) * log n / log (log n) :=
        hbound.trans (add_le_add hsmall' le_rfl)
    _ = (log 2 + ε) * log n / log (log n) := by ring

end TauCeti
