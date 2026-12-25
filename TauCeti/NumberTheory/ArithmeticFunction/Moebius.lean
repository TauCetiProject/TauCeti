/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import TauCeti.NumberTheory.ArithmeticFunction.DilateSq
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import TauCeti.Data.Nat.Totient
import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# The square of the Möbius function, divisor-count Möbius inversion and upper-divisor sums

In the Dirichlet ring of arithmetic functions, `ζ * ζ = σ 0` is the divisor-count function
`n ↦ #n.divisors`, and its Dirichlet inverse is the convolution square `μ * μ` of the Möbius
function: `(μ * μ) * σ 0 = 1`. At a prime power `p ^ k`, `(μ * μ) (p ^ k)` takes the values
`1`, `-2`, `1`, and `0` for `k = 0`, `1`, `2`, and `k ≥ 3` respectively.

Convolutions weighted by `#(N / M).divisors` arise whenever an ambient invariant at level `N`
decomposes over pairs `(M, d)` with `d * M ∣ N` whose contribution depends only on `M` — most
notably in the Atkin–Lehner–Li decomposition of spaces of cusp forms by level-raising operators,
where each divisor level `M ∣ N` contributes `#(N / M).divisors` isomorphic copies of its new
subspace. Inverting `g(n) = ∑_{d ∣ n} #(n / d).divisors • f(d)` yields
`f(n) = ∑_{d ∣ n} (μ * μ)(n / d) • g(d)`, turning ambient dimension formulas into newspace
dimension formulas. Because `μ * μ` takes negative values (such as `-2` at primes), the target must
admit subtraction (`AddCommGroup` or `NonAssocRing`), and natural-valued dimensions are cast to `ℤ`
before inverting. The `_on` and `_of_dvd` variants handle quantities (such as fixed-nebentypus
dimensions along raised characters) defined or obeying the convolution identity only on the
divisors of a fixed nonzero level `N`.

The four Dirichlet-inverse lemmas for `μ * μ` and `σ 0` and the four global / divisor-closed
divisor-count inversion equivalences closely adapt the statement pattern and proof plan of
`ArithmeticFunction.moebius_mul_coe_zeta`..`ArithmeticFunction.coe_zeta_mul_coe_moebius` and
`ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq`..`sum_eq_iff_sum_mul_moebius_eq_on` in
`Mathlib.NumberTheory.ArithmeticFunction.Moebius`.

For squarefree `n`, `μ(n) = (-1) ^ #n.primeFactors`
(`ArithmeticFunction.moebius_eq_neg_one_pow_card_primeFactors`).

For squarefree `m`, the Möbius function summed over the divisors of `m` that are multiples
of `l` vanishes unless `l = m`, when the sum is `μ l` (`ArithmeticFunction.sum_moebius_upper`).

Summing `μ²` over the divisors of `n ≠ 0` counts its squarefree divisors, giving `2 ^ ω(n)`
(`ArithmeticFunction.sum_divisors_moebius_sq`); this is the convolution identity `μ² * ζ = 2 ^ ω`
behind the Dirichlet series `ζ(s)² / ζ(2s)` of `2 ^ ω`. Over an interval `L < m ≤ M` the same
squares sum to at most `M - L` (`ArithmeticFunction.sum_Ioc_moebius_sq_le`), the Möbius coefficient
energy of bilinear estimates. Since `|μ(n)| ≤ 1`, multiplying by `μ(n)` never increases an
absolute value (`ArithmeticFunction.abs_moebius_mul_le`) or norm
(`ArithmeticFunction.norm_mul_moebius_le`). The norm bound also holds for integer scalar
multiplication in a seminormed additive group (`ArithmeticFunction.norm_moebius_smul_le`).

Summed over the divisors `d` with `d² ∣ n`, the Möbius function gives back its own square:
`μ(n)² = ∑_{d² ∣ n} μ(d)` (`ArithmeticFunction.sum_divisors_filter_sq_dvd_moebius`). The right side
is multiplicative in `n` (`ArithmeticFunction.IsMultiplicative.sum_divisors_filter_pow_dvd_mul`),
so the identity reduces to prime powers, where both sides are `1` for exponents at most `1` and
`0` beyond. This identity and its proof by multiplicativity are adapted from `moebius_sq_eq` in
[Alex Kontorovich, Terence Tao and contributors, *Prime Number Theorem and More*][PNT-moebius-sq].

The quotient `n / φ(n)` is the sum of `μ(d)² / φ(d)` over the divisors `d` of `n`
(`Nat.div_totient_eq_sum_divisors_moebius_sq_div_totient`): by Mathlib's
`ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub` applied to `f = μ / φ`, the sum is
the product over the primes `p` of `n` of `1 - f(p) = (1 - 1 / p)⁻¹`, which is `n / φ(n)` by
`TauCeti.Nat.prod_inv_one_sub_inv_eq_div_totient`.

The multiplicative functions `n ↦ μ(n)² / φ(n)` (`ArithmeticFunction.moebiusSqDivTotient`),
`n ↦ 1 / n` (`ArithmeticFunction.invId`) and `n ↦ μ(n) / n` (`ArithmeticFunction.moebiusDivId`)
are bundled as arithmetic functions over a field, with their values at prime powers; `μ(n) / n` is
the Dirichlet inverse of `1 / n` (`ArithmeticFunction.moebiusDivId_mul_invId`).

## Main results

* `ArithmeticFunction.moebius_mul_moebius_mul_coe_sigma_zero`,
  `ArithmeticFunction.coe_sigma_zero_mul_moebius_mul_moebius`,
  `ArithmeticFunction.coe_moebius_mul_coe_moebius_mul_coe_sigma_zero`,
  `ArithmeticFunction.coe_sigma_zero_mul_coe_moebius_mul_coe_moebius`: `μ * μ` and `σ 0` are
  Dirichlet inverses.
* `ArithmeticFunction.moebius_mul_moebius_apply_prime_pow`,
  `ArithmeticFunction.moebius_mul_moebius_apply_prime`,
  `ArithmeticFunction.moebius_mul_moebius_apply_mul_of_prime`: values of `μ * μ` at prime powers,
  at primes and at products of two distinct primes.
* `ArithmeticFunction.intCoe_moebius_mul_moebius_mul_apply_prime`,
  `ArithmeticFunction.intCoe_moebius_mul_moebius_mul_apply_prime_pow_add_two`: the convolution
  of `μ * μ` with `f` at prime powers is the second difference of `f`, and
  `ArithmeticFunction.IsMultiplicative.intCoe_moebius_mul_moebius_mul_eq` identifies it with a
  multiplicative function from these values.
* `ArithmeticFunction.sum_card_divisors_smul_eq_iff_sum_moebius_mul_moebius_smul_eq`,
  `ArithmeticFunction.sum_card_divisors_smul_eq_iff_sum_moebius_mul_moebius_smul_eq_on`,
  `ArithmeticFunction.sum_card_divisors_mul_eq_iff_sum_moebius_mul_moebius_mul_eq`,
  `ArithmeticFunction.sum_card_divisors_mul_eq_iff_sum_moebius_mul_moebius_mul_eq_on`: Möbius
  inversion for convolution against `#(n / d).divisors`.
* `ArithmeticFunction.eq_sum_divisors_moebius_mul_moebius_smul_of_dvd`,
  `ArithmeticFunction.eq_sum_divisors_moebius_mul_moebius_mul_of_dvd`: specialization to the
  divisors of a fixed nonzero integer `N`.
* `ArithmeticFunction.sum_filter_natAbs_coprime_eq_sum_divisors_smul`: expand a sum over integers
  coprime to a modulus into sums over multiples of its divisors.
* `ArithmeticFunction.sum_divisors_moebius_sq`: `∑_{d ∣ n} μ(d)² = 2 ^ ω(n)` for `n ≠ 0`.
* `ArithmeticFunction.sum_divisors_filter_dvd_moebius`: `∑_{d ∣ r, d ∣ k} μ(d)` is `1` if
  `gcd(k, r) = 1` and `0` otherwise, for `r ≠ 0`.
* `ArithmeticFunction.sum_Ioc_moebius_sq_le`: `∑_{L<m≤M} μ(m)² ≤ M - L`.
* `ArithmeticFunction.abs_moebius_mul_le`: `|μ(n) a| ≤ |a|` in a ring whose linear order is
  compatible with addition.
* `ArithmeticFunction.IsMultiplicative.moebius_sq_mul_nonneg`: `μ(n)² f(n) ≥ 0` for a
  multiplicative `f` with nonnegative prime values.
* `ArithmeticFunction.moebius_sq_apply_prime_pow`,
  `ArithmeticFunction.sum_divisors_filter_sq_dvd_moebius_prime_pow`: both sides of
  `μ(n)² = ∑_{d² ∣ n} μ(d)` at prime powers.
* `ArithmeticFunction.sum_divisors_filter_sq_dvd_moebius`: `∑_{d² ∣ n} μ(d) = μ(n)²`.
* `ArithmeticFunction.sum_range_filter_sq_dvd_moebius_eq_ite` expresses the squarefree indicator
  of `n` as the sum of `μ(d)` over `d² ∣ n` up to a cutoff that bounds every such `d`.
* `ArithmeticFunction.coe_zeta_mul_dilateSq_moebius_apply`: the convolution form
  `(ζ * μ_□)(n) = μ(n)²`, with `μ_□` the dilation `ArithmeticFunction.dilateSq` of `μ` by squares.
* `Nat.div_totient_eq_sum_divisors_moebius_sq_div_totient`:
  `n / φ(n) = ∑_{d ∈ n.divisors} μ(d)² / φ(d)` for every `n`, in a division ring of
  characteristic zero.
* `Nat.Coprime.moebius_sq_div_totient_mul`: `μ(n)² / φ(n)` is multiplicative on coprime
  arguments.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Theorem 5.8.3.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53 (2004),
  (1.33).

[PNT-moebius-sq]: https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/bfce4045596606d2495e00701eaec933d8893910/PrimeNumberTheoremAnd/IwaniecKowalskiCh1.lean#L1295-L1420
-/

public section

open Finset Nat

namespace ArithmeticFunction

open scoped Moebius zeta ArithmeticFunction.sigma

/-- Möbius inversion for a finite sum over integers prime to `r`. The sum at divisor `d`
is over the multiples of `d` in the original finset, including zero if present. -/
theorem sum_filter_natAbs_coprime_eq_sum_divisors_smul {A : Type*} [AddCommGroup A]
    (s : Finset ℤ) (f : ℤ → A) {r : ℕ} (hr : r ≠ 0) :
    ∑ n ∈ s with n.natAbs.Coprime r, f n =
      ∑ d ∈ r.divisors, μ d • ∑ n ∈ s with (d : ℤ) ∣ n, f n := by
  simp_rw [sum_filter, Finset.smul_sum, smul_ite, smul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← sum_filter, ← sum_smul]
  have hfilter : (r.divisors.filter fun d : ℕ ↦ (d : ℤ) ∣ n) = (n.natAbs.gcd r).divisors := by
    rw [← Nat.divisors_filter_dvd_of_dvd hr (Nat.gcd_dvd_right n.natAbs r)]
    ext d
    simp only [mem_filter, Int.natCast_dvd, Nat.dvd_gcd_iff]
    exact ⟨fun h ↦ ⟨h.1, h.2, dvd_of_mem_divisors h.1⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
  rw [hfilter, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  by_cases h : n.natAbs.gcd r = 1 <;> simp [Nat.Coprime, h]

variable {G R : Type*}

/-! ### Dirichlet inverse `μ * μ` of `σ 0` -/

/-- `μ * μ` is the left Dirichlet inverse of `σ 0` over `ℤ`. -/
@[simp]
theorem moebius_mul_moebius_mul_coe_sigma_zero :
    (μ * μ * σ 0 : ArithmeticFunction ℤ) = 1 :=
  calc (μ * μ * σ 0 : ArithmeticFunction ℤ)
      = μ * (μ * ζ) * ζ := by rw [← coe_zeta_mul_coe_zeta, ← mul_assoc (μ * μ), mul_assoc μ μ]
    _ = 1 := by rw [moebius_mul_coe_zeta, mul_one, moebius_mul_coe_zeta]

/-- `μ * μ` is the right Dirichlet inverse of `σ 0` over `ℤ`. -/
@[simp]
theorem coe_sigma_zero_mul_moebius_mul_moebius :
    ((σ 0 : ArithmeticFunction ℤ) * (μ * μ) : ArithmeticFunction ℤ) = 1 := by
  rw [mul_comm, moebius_mul_moebius_mul_coe_sigma_zero]

/-- `μ * μ` is the left Dirichlet inverse of `σ 0` over any ring. -/
@[simp]
theorem coe_moebius_mul_coe_moebius_mul_coe_sigma_zero [Ring R] :
    (μ * μ * σ 0 : ArithmeticFunction R) = 1 := by
  rw [← coe_coe, ← intCoe_mul, ← intCoe_mul, moebius_mul_moebius_mul_coe_sigma_zero, intCoe_one]

/-- `μ * μ` is the right Dirichlet inverse of `σ 0` over any ring. -/
@[simp]
theorem coe_sigma_zero_mul_coe_moebius_mul_coe_moebius [Ring R] :
    ((σ 0 : ArithmeticFunction R) * (μ * μ) : ArithmeticFunction R) = 1 := by
  rw [← coe_coe, ← intCoe_mul, ← intCoe_mul, coe_sigma_zero_mul_moebius_mul_moebius, intCoe_one]

/-! ### Prime-power values of `μ * μ` -/

/-- At a prime power `p ^ k`, `(μ * μ) (p ^ k)` is `1` at `k = 0`, `-2` at `k = 1`, `1` at `k = 2`,
and `0` for `k ≥ 3`. -/
theorem moebius_mul_moebius_apply_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (μ * μ) (p ^ k) =
      if k = 0 then 1 else if k = 1 then -2 else if k = 2 then 1 else 0 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ μ a * μ b),
    Nat.sum_divisors_prime_pow hp]
  have hterm : ∑ j ∈ range (k + 1), μ (p ^ j) * μ (p ^ k / p ^ j) =
      ∑ j ∈ range (k + 1), μ (p ^ j) * μ (p ^ (k - j)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hp.pos]
  rw [hterm]
  rcases k with _ | _ | _ | k
  · simp
  · simp [Finset.sum_range_succ, moebius_apply_prime hp]
  · simp [Finset.sum_range_succ, moebius_apply_prime hp,
      moebius_apply_prime_pow hp (by decide : 2 ≠ 0)]
  · have hk0 : k + 3 ≠ 0 := by omega
    have hk1 : k + 3 ≠ 1 := by omega
    have hk2 : k + 3 ≠ 2 := by omega
    simp only [hk0, hk1, hk2, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < k + 4 := Finset.mem_range.mp hj
    rcases le_or_gt 2 j with hj2 | hj2
    · have hj0 : j ≠ 0 := by omega
      have hj1 : j ≠ 1 := by omega
      simp [moebius_apply_prime_pow hp hj0, hj1]
    · have hsub0 : k + 3 - j ≠ 0 := by omega
      have hsub1 : k + 3 - j ≠ 1 := by omega
      simp [moebius_apply_prime_pow hp hsub0, hsub1]

/-- At a prime `p`, `(μ * μ) p = -2`. -/
theorem moebius_mul_moebius_apply_prime {p : ℕ} (hp : p.Prime) : (μ * μ) p = -2 := by
  simpa using moebius_mul_moebius_apply_prime_pow hp 1

/-- At a product `p * q` of distinct primes, `(μ * μ) (p * q) = 4`: `μ * μ` is multiplicative and
takes the value `-2` at primes. -/
theorem moebius_mul_moebius_apply_mul_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : (μ * μ) (p * q) = 4 := by
  rw [(isMultiplicative_moebius.mul isMultiplicative_moebius).map_mul_of_coprime
    ((Nat.coprime_primes hp hq).2 hpq), moebius_mul_moebius_apply_prime hp,
    moebius_mul_moebius_apply_prime hq]
  norm_num

/-! ### Convolution with `μ * μ` at prime powers -/

section Ring

variable [Ring R]

/-- Convolution with `μ * μ` at a prime `p`: `((μ * μ) * f)(p) = f(p) - 2 f(1)`. -/
theorem intCoe_moebius_mul_moebius_mul_apply_prime (f : ArithmeticFunction R) {p : ℕ}
    (hp : p.Prime) : (((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction R) * f) p =
      f p - 2 * f 1 := by
  rw [mul_apply_prime _ _ hp, intCoe_apply, intCoe_apply, moebius_mul_moebius_apply_prime hp]
  simp
  abel

/-- Convolution with `μ * μ` at `p ^ (k + 2)`, for a prime `p`, is the second difference
`f(p ^ (k + 2)) - 2 f(p ^ (k + 1)) + f(p ^ k)`. -/
theorem intCoe_moebius_mul_moebius_mul_apply_prime_pow_add_two (f : ArithmeticFunction R) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    (((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction R) * f) (p ^ (k + 2)) =
      f (p ^ (k + 2)) - 2 * f (p ^ (k + 1)) + f (p ^ k) := by
  rw [mul_apply_prime_pow _ _ hp, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ ((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction R) (p ^ i) * f (p ^ j)),
    show (k + 2).succ = 3 + k by omega, sum_range_add]
  have h0 : ∑ i ∈ range k, ((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction R) (p ^ (3 + i)) *
      f (p ^ (k + 2 - (3 + i))) = 0 :=
    sum_eq_zero fun i _ ↦ by
      have h3 : 3 + i ≠ 0 ∧ 3 + i ≠ 1 ∧ 3 + i ≠ 2 := by omega
      rw [intCoe_apply, moebius_mul_moebius_apply_prime_pow hp]
      simp [h3]
  rw [h0, add_zero]
  simp only [sum_range_succ, range_zero, sum_empty, intCoe_apply,
    moebius_mul_moebius_apply_prime_pow hp]
  norm_num
  abel

end Ring

/-- For multiplicative `f` and `g`, `(μ * μ) * f = g` as soon as the second differences of `f` along
the powers of every prime are the values of `g`: `f(p) - 2 = g(p)` and
`f(p ^ (k + 2)) - 2 f(p ^ (k + 1)) + f(p ^ k) = g(p ^ (k + 2))`. -/
theorem IsMultiplicative.intCoe_moebius_mul_moebius_mul_eq [CommRing R] {f g : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) (h1 : ∀ p, p.Prime → f p - 2 = g p)
    (h2 : ∀ p k, p.Prime → f (p ^ (k + 2)) - 2 * f (p ^ (k + 1)) + f (p ^ k) = g (p ^ (k + 2))) :
    ((μ * μ : ArithmeticFunction ℤ) : ArithmeticFunction R) * f = g := by
  have hβ := ((isMultiplicative_moebius.mul isMultiplicative_moebius).intCast (R := R)).mul hf
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ hβ _ hg).2 fun p i hp ↦ ?_
  rcases i with _ | _ | k
  · rw [pow_zero, hβ.map_one, hg.map_one]
  · rw [zero_add, pow_one, intCoe_moebius_mul_moebius_mul_apply_prime _ hp, hf.map_one, mul_one,
      h1 p hp]
  · rw [intCoe_moebius_mul_moebius_mul_apply_prime_pow_add_two _ hp, h2 p k hp]

/-! ### Möbius inversion for divisor-count convolutions -/

/-- **Divisor-count Möbius inversion** for functions to an `AddCommGroup`. -/
theorem sum_card_divisors_smul_eq_iff_sum_moebius_mul_moebius_smul_eq
    [AddCommGroup G] {f g : ℕ → G} :
    (∀ n > 0, ∑ d ∈ n.divisors, #(n / d).divisors • f d = g n) ↔
      ∀ n > 0, ∑ d ∈ n.divisors, (μ * μ) (n / d) • g d = f n := by
  let f' : ArithmeticFunction G := ⟨fun x ↦ if x = 0 then 0 else f x, rfl⟩
  let g' : ArithmeticFunction G := ⟨fun x ↦ if x = 0 then 0 else g x, rfl⟩
  have hσ (n : ℕ) :
      ((σ 0 : ArithmeticFunction ℤ) • f') n =
        ∑ d ∈ n.divisors, #(n / d).divisors • f d := by
    rw [ArithmeticFunction.smul_apply,
      Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ ((σ 0 : ArithmeticFunction ℤ) x) • f' y)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [f', sigma_zero_apply, hd0]
  have hμ (n : ℕ) :
      ((μ * μ) • g') n = ∑ d ∈ n.divisors, (μ * μ) (n / d) • g d := by
    rw [ArithmeticFunction.smul_apply,
      Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (μ * μ) x • g' y)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [g', hd0]
  trans (σ 0 : ArithmeticFunction ℤ) • f' = g'
  · rw [ArithmeticFunction.ext_iff]
    refine forall_congr' fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      simp [hpos, hσ n, g', hn]
  trans (μ * μ) • g' = f'
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h, ← mul_smul, moebius_mul_moebius_mul_coe_sigma_zero, one_smul]
    · rw [← h, ← mul_smul, coe_sigma_zero_mul_moebius_mul_moebius, one_smul]
  · rw [ArithmeticFunction.ext_iff]
    refine forall_congr' fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      simp [hpos, hμ n, f', hn]

/-- **Divisor-count Möbius inversion on a divisor-closed set**, for functions to an
`AddCommGroup`. -/
theorem sum_card_divisors_smul_eq_iff_sum_moebius_mul_moebius_smul_eq_on
    [AddCommGroup G] {f g : ℕ → G} (s : Set ℕ) (hs : ∀ m n, m ∣ n → n ∈ s → m ∈ s) :
    (∀ n > 0, n ∈ s → ∑ d ∈ n.divisors, #(n / d).divisors • f d = g n) ↔
      ∀ n > 0, n ∈ s → ∑ d ∈ n.divisors, (μ * μ) (n / d) • g d = f n := by
  refine ⟨fun h n hn hns ↦ ?_, fun h n hn hns ↦ ?_⟩
  · have hinv := (sum_card_divisors_smul_eq_iff_sum_moebius_mul_moebius_smul_eq
      (f := f) (g := fun m ↦ ∑ d ∈ m.divisors, #(m / d).divisors • f d)).mp (fun _ _ ↦ rfl) n hn
    rw [← hinv]
    exact Finset.sum_congr rfl fun d hd ↦ by
      rw [h d (Nat.pos_of_mem_divisors hd) (hs d n (Nat.dvd_of_mem_divisors hd) hns)]
  · have hinv := (sum_card_divisors_smul_eq_iff_sum_moebius_mul_moebius_smul_eq
      (f := fun m ↦ ∑ d ∈ m.divisors, (μ * μ) (m / d) • g d) (g := g)).mpr (fun _ _ ↦ rfl) n hn
    rw [← hinv]
    exact Finset.sum_congr rfl fun d hd ↦ by
      rw [h d (Nat.pos_of_mem_divisors hd) (hs d n (Nat.dvd_of_mem_divisors hd) hns)]

/-- **Divisor-count Möbius inversion** for functions to a ring. -/
theorem sum_card_divisors_mul_eq_iff_sum_moebius_mul_moebius_mul_eq
    [NonAssocRing R] {f g : ℕ → R} :
    (∀ n > 0, ∑ d ∈ n.divisors, (#(n / d).divisors : R) * f d = g n) ↔
      ∀ n > 0, ∑ d ∈ n.divisors, ((μ * μ) (n / d) : R) * g d = f n := by
  simpa only [nsmul_eq_mul, zsmul_eq_mul] using
    sum_card_divisors_smul_eq_iff_sum_moebius_mul_moebius_smul_eq (f := f) (g := g)

/-- **Divisor-count Möbius inversion on a divisor-closed set**, for functions to a ring. -/
theorem sum_card_divisors_mul_eq_iff_sum_moebius_mul_moebius_mul_eq_on
    [NonAssocRing R] {f g : ℕ → R} (s : Set ℕ) (hs : ∀ m n, m ∣ n → n ∈ s → m ∈ s) :
    (∀ n > 0, n ∈ s → ∑ d ∈ n.divisors, (#(n / d).divisors : R) * f d = g n) ↔
      ∀ n > 0, n ∈ s → ∑ d ∈ n.divisors, ((μ * μ) (n / d) : R) * g d = f n := by
  simpa only [nsmul_eq_mul, zsmul_eq_mul] using
    sum_card_divisors_smul_eq_iff_sum_moebius_mul_moebius_smul_eq_on (f := f) (g := g) s hs

/-- **Divisor-count Möbius inversion at a fixed nonzero level**, for functions to an
`AddCommGroup`: if `∑_{d ∣ m} #(m / d).divisors • f d = g m` holds for every divisor `m ∣ N`,
then `f N = ∑_{d ∣ N} (μ * μ) (N / d) • g d`. -/
theorem eq_sum_divisors_moebius_mul_moebius_smul_of_dvd [AddCommGroup G] {N : ℕ} (hN : N ≠ 0)
    {f g : ℕ → G} (h : ∀ m, m ∣ N → ∑ d ∈ m.divisors, #(m / d).divisors • f d = g m) :
    f N = ∑ d ∈ N.divisors, (μ * μ) (N / d) • g d :=
  ((sum_card_divisors_smul_eq_iff_sum_moebius_mul_moebius_smul_eq_on {m | m ∣ N}
    fun _ _ hmn hmN ↦ hmn.trans hmN).mp (fun m _ hmN ↦ h m hmN) N (Nat.pos_of_ne_zero hN)
      dvd_rfl).symm

/-- **Divisor-count Möbius inversion at a fixed nonzero level**, for functions to a ring: if
`∑_{d ∣ m} #(m / d).divisors * f d = g m` holds for every divisor `m ∣ N`, then
`f N = ∑_{d ∣ N} (μ * μ) (N / d) * g d`. -/
theorem eq_sum_divisors_moebius_mul_moebius_mul_of_dvd [NonAssocRing R] {N : ℕ} (hN : N ≠ 0)
    {f g : ℕ → R} (h : ∀ m, m ∣ N → ∑ d ∈ m.divisors, (#(m / d).divisors : R) * f d = g m) :
    f N = ∑ d ∈ N.divisors, ((μ * μ) (N / d) : R) * g d :=
  ((sum_card_divisors_mul_eq_iff_sum_moebius_mul_moebius_mul_eq_on {m | m ∣ N}
    fun _ _ hmn hmN ↦ hmn.trans hmN).mp (fun m _ hmN ↦ h m hmN) N (Nat.pos_of_ne_zero hN)
      dvd_rfl).symm

/-! ### Squarefree values -/

/-- For squarefree `n`, `μ(n)` is `-1` raised to the number of prime factors of `n`. -/
theorem moebius_eq_neg_one_pow_card_primeFactors {n : ℕ} (h : Squarefree n) :
    μ n = (-1) ^ #n.primeFactors := by
  rw [moebius_apply_of_squarefree h, ← cardDistinctFactors_eq_card_primeFactors,
    (cardDistinctFactors_eq_cardFactors_iff_squarefree h.ne_zero).2 h]

/-! ### Upper-divisor sums -/

/-- The Möbius sum over divisors of a squarefree number that are multiples of `l`. -/
theorem sum_moebius_upper (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) =
      if l = m then (μ l : ℤ) else 0 := by
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on'
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd) (by simp)).mpr
  intro m hm
  rw [sum_divisorsAntidiagonal' (f := fun x y => μ x • if l = y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [ite_eq_left hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [ite_eq_left rfl, smul_eq_mul, ← isMultiplicative_moebius.map_mul_of_coprime, hmul]
      exact coprime_of_squarefree_mul (hmul.symm ▸ hm)
    · intro d _ hdl
      rw [ite_eq_right hdl.symm, smul_zero]
    · intro h
      exact False.elim (h (mem_divisors.mpr ⟨hl, hm.ne_zero⟩))
  · rw [ite_eq_right hl, sum_eq_zero]
    intro d hd
    rw [ite_eq_right, smul_zero]
    intro h
    exact hl (h ▸ dvd_of_mem_divisors hd)

/-! ### Squares of the Möbius function over divisors -/

open scoped omega in
/-- The squares of the Möbius function summed over the divisors of a nonzero `n` count its
squarefree divisors, which are the products of subsets of its distinct prime factors:
`∑_{d ∣ n} μ(d)² = 2 ^ ω(n)`. -/
theorem sum_divisors_moebius_sq [Ring R] {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : R) ^ 2 = 2 ^ ω n := by
  have hsq (d : ℕ) : (μ d : R) ^ 2 = if Squarefree d then 1 else 0 := by
    split_ifs with hd
    · rw [← Int.cast_pow, moebius_sq_eq_one_of_squarefree hd, Int.cast_one]
    · simp [moebius_eq_zero_of_not_squarefree hd]
  simp_rw [hsq, ← sum_filter, sum_divisors_filter_squarefree hn, sum_const, card_powerset,
    factors_eq]
  simp [cardDistinctFactors_eq_card_primeFactors]

/-- The squares of the Möbius function over an interval `L < m ≤ M` sum to at most its length
`M - L`: each `μ(m)²` is `0` or `1`. -/
theorem sum_Ioc_moebius_sq_le [Ring R] [PartialOrder R] [IsOrderedRing R] (L M : ℕ) :
    ∑ m ∈ Ioc L M, (μ m : R) ^ 2 ≤ ((M - L : ℕ) : R) := by
  rw [← Nat.card_Ioc, ← nsmul_one]
  refine sum_le_card_nsmul _ _ _ fun m _ ↦ ?_
  rw [← Int.cast_pow, moebius_sq]
  split_ifs <;> simp

/-! ### Absolute values and norms -/

/-- Scaling by a value of the Möbius function does not increase the norm. -/
theorem norm_moebius_smul_le [SeminormedAddGroup G] (n : ℕ) (a : G) :
    ‖μ n • a‖ ≤ ‖a‖ := by
  rcases moebius_eq_or n with h | h | h <;> simp [h]

/-- Right multiplication by a value of the Möbius function does not increase the norm. -/
theorem norm_mul_moebius_le [SeminormedRing R] (n : ℕ) (a : R) :
    ‖a * (μ n : R)‖ ≤ ‖a‖ := by
  rw [← (Int.cast_commute (μ n) a).eq, ← zsmul_eq_mul]
  exact norm_moebius_smul_le n a

/-- Multiplying by a value of the Möbius function does not increase the absolute value:
`|μ(n) a| ≤ |a|`, as `μ(n)` is `0` or `±1`. -/
theorem abs_moebius_mul_le [NonAssocRing R] [LinearOrder R] [AddLeftMono R] (n : ℕ) (a : R) :
    |(μ n : R) * a| ≤ |a| := by
  obtain h | h | h : μ n = 0 ∨ μ n = 1 ∨ μ n = -1 := by
    have := abs_le.mp (abs_moebius_le_one (n := n))
    omega
  all_goals simp [h]

/-! ### Nonnegativity on squarefree integers -/

/-- A multiplicative function with nonnegative prime values is nonnegative on squarefree
integers, so `μ(n)² f(n) ≥ 0` for every `n`. -/
theorem IsMultiplicative.moebius_sq_mul_nonneg [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {f : ArithmeticFunction R} (hf : f.IsMultiplicative)
    (hf0 : ∀ p : ℕ, p.Prime → 0 ≤ f p) (n : ℕ) : 0 ≤ (μ n : R) ^ 2 * f n := by
  by_cases hn : Squarefree n
  · rw [← Int.cast_pow, moebius_sq_eq_one_of_squarefree hn, Int.cast_one, one_mul,
      ← hf.prod_primeFactors hn]
    exact prod_nonneg fun p hp ↦ hf0 p (prime_of_mem_primeFactors hp)
  · simp [moebius_eq_zero_of_not_squarefree hn]

/-- The Möbius function summed over the divisors `d` of `r ≠ 0` that divide `k` is `1` if `k` is
prime to `r` and `0` otherwise. -/
theorem sum_divisors_filter_dvd_moebius [AddCommGroupWithOne R] {r : ℕ} (hr : r ≠ 0) (k : ℕ) :
    ∑ d ∈ r.divisors with d ∣ k, (μ d : R) = if k.Coprime r then 1 else 0 := by
  -- The divisors of `r` that divide `k` are the divisors of `gcd(k, r)`.
  have hfilter : {d ∈ r.divisors | d ∣ k} = (k.gcd r).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff]
    tauto
  have h := congrArg (fun g : ArithmeticFunction ℤ ↦ (g (k.gcd r) : R)) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply, Int.cast_sum] at h
  rw [hfilter, h]
  by_cases hk : k.gcd r = 1
  · rw [ite_eq_left hk, ite_eq_left (Nat.coprime_iff_gcd_eq_one.mpr hk), Int.cast_one]
  · rw [ite_eq_right hk, ite_eq_right (mt Nat.coprime_iff_gcd_eq_one.mp hk), Int.cast_zero]

/-- For `n` positive, the sum of `μ(d / m)` over the multiples `d` of `m` that divide `n` is
`1` if `m = n` and `0` otherwise. -/
theorem sum_divisors_ite_moebius [AddCommGroupWithOne R] (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (if m ∣ d then (μ (d / m) : R) else 0) =
      if m = n then 1 else 0 := by
  by_cases hmn : m ∣ n
  · obtain ⟨k, rfl⟩ := hmn
    have hm : 0 < m := Nat.pos_of_mul_pos_right hn
    have hk : ∑ e ∈ k.divisors, (μ e : R) = if k = 1 then 1 else 0 := by
      simpa using sum_divisors_filter_dvd_moebius (R := R)
        (Nat.pos_of_mul_pos_left hn).ne' 0
    have hk1 : m = m * k ↔ k = 1 := by simp [hm.ne']
    rw [← sum_filter, if_congr hk1 rfl rfl, ← hk]
    refine (sum_nbij' (m * ·) (· / m) (fun e he ↦ ?_) (fun d hd ↦ ?_) (fun e _ ↦ ?_)
      (fun d hd ↦ ?_) fun e _ ↦ ?_).symm
    · simp_all [Nat.mul_dvd_mul_iff_left, hm.ne']
    · obtain ⟨hd, e, rfl⟩ := mem_filter.1 hd
      simp_all [Nat.mul_dvd_mul_iff_left]
    · exact Nat.mul_div_cancel_left e hm
    · exact Nat.mul_div_cancel' (mem_filter.1 hd).2
    · rw [Nat.mul_div_cancel_left e hm]
  · rw [ite_eq_right fun h ↦ hmn h.dvd, sum_eq_zero fun d hd ↦ ite_eq_right fun h ↦ hmn ?_]
    exact h.trans (Nat.dvd_of_mem_divisors hd)

/-! ### The Möbius function over square divisors -/

/-- At a prime power, `μ(p ^ k)²` is `1` for `k ≤ 1` and `0` for `k ≥ 2`. -/
theorem moebius_sq_apply_prime_pow [Ring R] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (μ (p ^ k) : R) ^ 2 = if k ≤ 1 then 1 else 0 := by
  rcases k with _ | _ | k
  · simp
  · simp [moebius_apply_prime hp]
  · simp [moebius_apply_prime_pow hp]

/-- At a prime power, `∑_{d² ∣ p ^ k} μ(d)` is `1` for `k ≤ 1` and `μ(1) + μ(p) = 0` for
`k ≥ 2`. -/
theorem sum_divisors_filter_sq_dvd_moebius_prime_pow [Ring R] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ d ∈ (p ^ k).divisors with d ^ 2 ∣ p ^ k, (μ d : R) = if k ≤ 1 then 1 else 0 := by
  rw [sum_filter, Nat.sum_divisors_prime_pow hp]
  simp_rw [← pow_mul, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  rcases k with _ | _ | k
  · simp
  · simp [sum_range_succ]
  · rw [sum_range_succ', sum_range_succ']
    simp [moebius_apply_prime hp, moebius_apply_prime_pow hp]

/-- **`μ²` as a sum over square divisors** (Iwaniec–Kowalski (1.33)):
`μ(n)² = ∑_{d² ∣ n} μ(d)`. Both sides are `1` when `n` is squarefree and `0` otherwise
(`ArithmeticFunction.moebius_sq`). -/
theorem sum_divisors_filter_sq_dvd_moebius [Ring R] (n : ℕ) :
    ∑ d ∈ n.divisors with d ^ 2 ∣ n, (μ d : R) = (μ n : R) ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ =>
    rw [sum_divisors_filter_sq_dvd_moebius_prime_pow hp, moebius_sq_apply_prime_pow hp]
  | zero => simp
  | one => simp [sum_filter]
  | coprime m n _ _ hmn hm hn =>
    have hf := (isMultiplicative_moebius.intCast (R := R)).sum_divisors_filter_pow_dvd_mul 2 hmn
    simp only [intCoe_apply] at hf
    rw [hf, hm, hn, isMultiplicative_moebius.map_mul_of_coprime hmn, Int.cast_mul,
      (Int.cast_commute _ _).mul_pow]

/-- If `L` bounds every `d` with `d ^ 2 ∣ n`, then summing `μ(d)` over `d ≤ L` with
`d ^ 2 ∣ n` gives the squarefree indicator of `n`. The cutoff condition implies `n ≠ 0`. -/
theorem sum_range_filter_sq_dvd_moebius_eq_ite [Ring R] {n L : ℕ}
    (hL : ∀ d : ℕ, d ^ 2 ∣ n → d ≤ L) :
    ∑ d ∈ range (L + 1) with d ^ 2 ∣ n, (μ d : R) = if Squarefree n then 1 else 0 := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact Nat.not_succ_le_self L (hL (L + 1) (dvd_zero _))
  have hfilter : {d ∈ range (L + 1) | d ^ 2 ∣ n} = {d ∈ n.divisors | d ^ 2 ∣ n} := by
    ext d
    simp only [mem_filter, mem_range, Nat.mem_divisors]
    exact ⟨fun hd ↦ ⟨⟨(dvd_pow_self d two_ne_zero).trans hd.2, hn⟩, hd.2⟩,
      fun hd ↦ ⟨Nat.lt_succ_of_le (hL d hd.2), hd.2⟩⟩
  rw [hfilter, sum_divisors_filter_sq_dvd_moebius, ← Int.cast_pow, moebius_sq]
  split_ifs <;> simp

/-- **`μ² = ζ * μ_□`**: the convolution of `ζ` with the dilation of `μ` by squares is `μ²`,
`(ζ * μ_□)(n) = ∑_{d² ∣ n} μ(d) = μ(n)²`, in any ring. -/
theorem coe_zeta_mul_dilateSq_moebius_apply [Ring R] (n : ℕ) :
    ((ζ : ArithmeticFunction R) * (μ : ArithmeticFunction R).dilateSq) n = (μ n : R) ^ 2 := by
  rw [mul_dilateSq_apply, ← sum_divisors_filter_sq_dvd_moebius]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [mem_filter, mem_divisors] at hd
  rw [natCoe_apply, zeta_apply_ne ((Nat.div_ne_zero_iff_of_dvd hd.2).2
    ⟨hd.1.2, pow_ne_zero 2 (ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1)⟩), Nat.cast_one, one_mul,
    intCoe_apply]

/-! ### The totient quotient as a sum over squarefree divisors -/

section Totient

variable {K : Type*}

/-- For coprime `m` and `n`, `μ(m n)² / φ(m n) = (μ(m)² / φ(m)) (μ(n)² / φ(n))` in a field. -/
theorem _root_.Nat.Coprime.moebius_sq_div_totient_mul [Field K] {m n : ℕ} (h : m.Coprime n) :
    (μ (m * n) : K) ^ 2 / (m * n).totient =
      (μ m : K) ^ 2 / m.totient * ((μ n : K) ^ 2 / n.totient) := by
  rw [isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h, Int.cast_mul,
    Nat.cast_mul, mul_pow, mul_div_mul_comm]

/-- The arithmetic function `n ↦ μ(n)² / φ(n)` with values in a field `K`. -/
noncomputable def moebiusSqDivTotient (K : Type*) [Field K] : ArithmeticFunction K :=
  ⟨fun n ↦ (μ n : K) ^ 2 / n.totient, by simp⟩

@[simp]
theorem moebiusSqDivTotient_apply [Field K] (n : ℕ) :
    moebiusSqDivTotient K n = (μ n : K) ^ 2 / n.totient := (rfl)

/-- `n ↦ μ(n)² / φ(n)` is multiplicative. -/
theorem isMultiplicative_moebiusSqDivTotient [Field K] :
    (moebiusSqDivTotient K).IsMultiplicative :=
  ⟨by simp, fun h ↦ by simpa only [moebiusSqDivTotient_apply] using h.moebius_sq_div_totient_mul⟩

/-- `μ(n)² / φ(n)` is nonnegative in an ordered field. -/
theorem moebiusSqDivTotient_nonneg [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) :
    0 ≤ moebiusSqDivTotient K n := by
  rw [moebiusSqDivTotient_apply]
  positivity

/-- At a prime power, `μ(p ^ k)² / φ(p ^ k)` is `1` for `k = 0`, `1 / (p - 1)` for `k = 1` and
`0` for `k ≥ 2`. -/
theorem moebiusSqDivTotient_apply_prime_pow [Field K] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    moebiusSqDivTotient K (p ^ k) =
      if k = 0 then 1 else if k = 1 then ((p : K) - 1)⁻¹ else 0 := by
  rw [moebiusSqDivTotient_apply, moebius_sq_apply_prime_pow hp]
  rcases k with _ | _ | k
  · simp
  · simp [Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  · simp

/-- The arithmetic function `n ↦ μ(n) / φ(n)`, with the totient bundled as
`ArithmeticFunction.jordanTotient 1`. -/
private noncomputable def moebiusDivTotient (K : Type*) [Field K] : ArithmeticFunction K :=
  ((μ : ArithmeticFunction ℤ) : ArithmeticFunction K).pdiv ↑(jordanTotient 1)

private theorem moebiusDivTotient_apply [Field K] (n : ℕ) :
    moebiusDivTotient K n = (μ n : K) / n.totient := by
  rw [moebiusDivTotient, pdiv_apply, intCoe_apply, intCoe_apply, jordanTotient_one_apply,
    Int.cast_natCast]

private theorem isMultiplicative_moebiusDivTotient [Field K] :
    (moebiusDivTotient K).IsMultiplicative :=
  isMultiplicative_moebius.intCast.pdiv (isMultiplicative_jordanTotient 1).intCast

/-- **The totient quotient as a sum over squarefree divisors.** For every natural number `n`,
`n / φ(n) = ∑_{d ∈ n.divisors} μ(d)² / φ(d)` in a division ring of characteristic zero. At `n = 0`
both sides are `0`: the finite set `Nat.divisors 0` is empty, and division by `φ(0) = 0` gives
`0`. -/
theorem _root_.Nat.div_totient_eq_sum_divisors_moebius_sq_div_totient [DivisionRing K]
    [CharZero K] (n : ℕ) :
    (n : K) / n.totient = ∑ d ∈ n.divisors, (μ d : K) ^ 2 / d.totient := by
  -- Both sides are casts of rationals, so it suffices to prove the identity in `ℚ`.
  suffices h : (n : ℚ) / n.totient = ∑ d ∈ n.divisors, (μ d : ℚ) ^ 2 / d.totient by
    simpa only [Rat.cast_div, Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast]
      using congrArg (Rat.cast : ℚ → K) h
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← TauCeti.Nat.prod_inv_one_sub_inv_eq_div_totient (Nat.cast_ne_zero.2 hn)]
  -- With `f = μ / φ`, each Euler factor `(1 - 1 / p)⁻¹` is `1 - f(p)`, and the product of the
  -- `1 - f(p)` over the primes of `n` expands as `∑_{d ∣ n} μ(d) f(d)`.
  calc ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹)⁻¹
      = ∏ p ∈ n.primeFactors, (1 - moebiusDivTotient ℚ p) := prod_congr rfl fun p hp ↦ by
        have hpp := prime_of_mem_primeFactors hp
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
        have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.2 (Nat.cast_ne_one.2 hpp.one_lt.ne')
        rw [moebiusDivTotient_apply, moebius_apply_prime hpp, Nat.totient_prime hpp,
          Nat.cast_pred hpp.pos]
        push_cast
        field_simp
        ring
    _ = ∑ d ∈ n.divisors, (μ d : ℚ) * moebiusDivTotient ℚ d :=
        isMultiplicative_moebiusDivTotient.prodPrimeFactors_one_sub _ hn
    _ = ∑ d ∈ n.divisors, (μ d : ℚ) ^ 2 / d.totient := sum_congr rfl fun d _ ↦ by
        rw [moebiusDivTotient_apply, mul_div_assoc', sq]

end Totient

/-! ### The Möbius function divided by the identity -/

section InvId

variable {K : Type*} [Field K]

/-- The arithmetic function `n ↦ 1 / n` with values in a field `K`. -/
noncomputable def invId (K : Type*) [Field K] : ArithmeticFunction K :=
  ⟨fun n ↦ (n : K)⁻¹, by simp⟩

@[simp]
theorem invId_apply (n : ℕ) : invId K n = (n : K)⁻¹ := (rfl)

/-- `n ↦ 1 / n` is multiplicative. -/
theorem isMultiplicative_invId : (invId K).IsMultiplicative :=
  ⟨by simp, fun {m n} _ ↦ by simp only [invId_apply, Nat.cast_mul, mul_inv]⟩

/-- The arithmetic function `n ↦ μ(n) / n` with values in a field `K`, the Dirichlet inverse of
`ArithmeticFunction.invId` (`ArithmeticFunction.moebiusDivId_mul_invId`). -/
noncomputable def moebiusDivId (K : Type*) [Field K] : ArithmeticFunction K :=
  ⟨fun n ↦ (μ n : K) / n, by simp⟩

@[simp]
theorem moebiusDivId_apply (n : ℕ) : moebiusDivId K n = (μ n : K) / n := (rfl)

/-- `n ↦ μ(n) / n` is multiplicative. -/
theorem isMultiplicative_moebiusDivId : (moebiusDivId K).IsMultiplicative :=
  ⟨by simp, fun {m n} h ↦ by
    simp only [moebiusDivId_apply, isMultiplicative_moebius.map_mul_of_coprime h, Int.cast_mul,
      Nat.cast_mul, mul_div_mul_comm]⟩

/-- At a prime power, `μ(p ^ k) / p ^ k` is `1` for `k = 0`, `-1 / p` for `k = 1` and `0` for
`k ≥ 2`. -/
theorem moebiusDivId_apply_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    moebiusDivId K (p ^ k) = if k = 0 then 1 else if k = 1 then -(p : K)⁻¹ else 0 := by
  rw [moebiusDivId_apply]
  rcases k with _ | _ | k
  · simp
  · simp [moebius_apply_prime hp, neg_div]
  · simp [moebius_apply_prime_pow hp]

/-- `n ↦ μ(n) / n` is the Dirichlet inverse of `n ↦ 1 / n`. -/
theorem moebiusDivId_mul_invId : moebiusDivId K * invId K = 1 := by
  ext n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply]
  have hμ := congrArg (fun f : ArithmeticFunction ℤ ↦ (f n : K)) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply, Int.cast_sum] at hμ
  calc ∑ x ∈ n.divisorsAntidiagonal, moebiusDivId K x.1 * invId K x.2
      = ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : K) / n := sum_congr rfl fun x hx ↦ by
        rw [moebiusDivId_apply, invId_apply, ← (Nat.mem_divisorsAntidiagonal.mp hx).1,
          Nat.cast_mul, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
    _ = (∑ d ∈ n.divisors, (μ d : K)) / n := by
        rw [← sum_div, Nat.sum_divisorsAntidiagonal (fun a _ ↦ (μ a : K))]
    _ = if n = 1 then 1 else 0 := by
        rw [hμ]
        split_ifs with h1
        · simp [h1]
        · simp

end InvId

/-- The Möbius sum over common divisors is the indicator of coprimality. -/
theorem sum_moebius_divisors_ite_dvd {K : Type*} [Ring K] {N : ℕ} (hN : N ≠ 0) (d : ℤ) :
    (∑ r ∈ N.divisors, if (r : ℤ) ∣ d then (μ r : K) else 0) =
      if IsCoprime (N : ℤ) d then 1 else 0 := by
  have hfilt : (N.divisors.filter fun r : ℕ ↦ (r : ℤ) ∣ d) = (Nat.gcd N d.natAbs).divisors := by
    ext r
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, Int.natCast_dvd]
    have hgcd : Nat.gcd N d.natAbs ≠ 0 := fun h ↦ hN (Nat.gcd_eq_zero_iff.mp h).1
    tauto
  rw [← Finset.sum_filter, hfilt]
  have hmz := congrArg (fun f : ArithmeticFunction K ↦ f (Nat.gcd N d.natAbs))
    (coe_moebius_mul_coe_zeta (R := K))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at hmz
  rw [hmz]
  simp only [show Nat.gcd N d.natAbs = 1 ↔ IsCoprime (N : ℤ) d by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]]

end ArithmeticFunction
