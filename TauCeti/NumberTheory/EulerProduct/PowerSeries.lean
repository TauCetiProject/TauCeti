/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.NumberTheory.ArithmeticFunction.BellSeries
import TauCeti.NumberTheory.ArithmeticFunction.LFunction
import TauCeti.NumberTheory.ArithmeticFunction.OfPowerSeries
import TauCeti.NumberTheory.LSeries.EulerProduct

/-!
# Euler products of power-series local factors

An `L`-function is often given by its local factors: for every prime `p` a power series
`L(p; T)` with constant coefficient `1`, the `L`-function being the Euler product
`∏_p L(p; p^(-s))`. Mathlib builds the corresponding formal Dirichlet series as
`ArithmeticFunction.eulerProduct (fun p : Nat.Primes ↦ ofPowerSeries p (L p))`. This file
computes its coefficients and proves the analytic Euler product for it.

* **Coefficients.** The Bell series of the formal Euler product at `p` is `L(p; T)`, so its value
  at `p ^ k` is the coefficient of `T ^ k` in `L(p; T)`. It is multiplicative, so its value at
  `n ≠ 0` is `∏_{p ^ k ∥ n} [T ^ k] L(p; T)`.
* **Euler product.** Where its `L`-series converges absolutely, each local series
  `∑_k [T ^ k] L(p; T) p^(-k s)` converges absolutely and the `L`-series is the product of these
  over all primes.
* **Removing finitely many factors.** Replacing the local factors at a finite set `S` of primes by
  `1` keeps the coefficients prime to `S` and kills the others; the old `L`-series is the new one
  times the local series at the primes of `S`.

The normalization `L(p; 0) = 1` is used throughout. It makes the partial products stabilize at
every coefficient, and without it the coefficients are not those of the local factors: with
`L(2; T) = L(3; T) = 2` and `L(p; T) = 1` for `p ≥ 5`, the coefficient at `1` is `4`, not
`[T ^ 0] L(2; T) = 2`.

## Main results

* `Nat.Primes.northcott_coe`: only finitely many primes lie below a bound, so Mathlib's
  `ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries` applies to families indexed by primes.
* `ArithmeticFunction.bellSeries_ofPowerSeries_of_not_dvd`: the Bell series at `p` of a local
  factor at a base prime to `p` is constant.
* `ArithmeticFunction.bellSeries_eulerProduct_ofPowerSeries`: the Bell series at `p` is `L(p; T)`.
* `ArithmeticFunction.eulerProduct_ofPowerSeries_apply_prime_pow`,
  `ArithmeticFunction.eulerProduct_ofPowerSeries_apply`: the coefficients.
* `ArithmeticFunction.isMultiplicative_eulerProduct_ofPowerSeries`: multiplicativity.
* `ArithmeticFunction.eulerProduct_ofPowerSeries_ite_apply`: the coefficients after replacing the
  local factors at a finite set of primes by `1`.
* `ArithmeticFunction.summable_norm_coeff_mul_cpow_pow_of_LSeriesSummable`: absolute convergence
  of the local series.
* `ArithmeticFunction.LSeries_eulerProduct_ofPowerSeries_hasProd`,
  `ArithmeticFunction.LSeries_eulerProduct_ofPowerSeries_tprod`: the analytic Euler product.
* `ArithmeticFunction.LSeries_eulerProduct_ofPowerSeries_eq_prod_mul`: removing the local factors
  at finitely many primes.

## References

* T. M. Apostol, *Introduction to Analytic Number Theory*, Chapter 11 (Euler products), and
  §2.16 (Bell series).
-/

public section

open PowerSeries Filter LSeries

/-- Only finitely many primes lie below any bound. -/
instance Nat.Primes.northcott_coe : Northcott fun p : Nat.Primes ↦ (p : ℕ) where
  finite_le b := (Set.finite_Iic b).preimage Nat.Primes.coe_nat_injective.injOn

namespace ArithmeticFunction

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- At a prime `p` not dividing `q`, the Bell series of `ofPowerSeries q F` is the constant
coefficient of `F`: the powers of `q` other than `1` are not powers of `p`. -/
theorem bellSeries_ofPowerSeries_of_not_dvd {p q : ℕ} (hp : p.Prime) (hpq : ¬p ∣ q)
    (F : PowerSeries R) : bellSeries p hp (ofPowerSeries q F) = C (constantCoeff F) := by
  ext k
  rcases k with _ | k
  · simp
  simp only [coeff_bellSeries, coeff_C, k.succ_ne_zero, ite_false]
  rcases le_or_gt q 1 with hq | hq
  · simp [ofPowerSeries_of_le_one hq, Algebra.algebraMap_eq_smul_one,
      one_apply_ne (Nat.one_lt_pow k.succ_ne_zero hp.one_lt).ne']
  · refine ofPowerSeries_apply_eq_zero_of_not_exists_pow_eq hq F ?_
    rintro ⟨j, hj⟩
    exact hpq (hp.dvd_of_dvd_pow (hj ▸ dvd_pow_self p k.succ_ne_zero))

variable {L : ℕ → PowerSeries R}

/-- **The Bell series of a formal Euler product.** If every local factor `L p` at a prime has
constant coefficient `1`, the Bell series at `p` of the formal Euler product of the
`ofPowerSeries p (L p)` is `L p`. -/
theorem bellSeries_eulerProduct_ofPowerSeries (hL : ∀ p : ℕ, p.Prime → constantCoeff (L p) = 1)
    {p : ℕ} (hp : p.Prime) :
    bellSeries p hp (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (L q)) = L p := by
  classical
  ext k
  obtain ⟨s, hs⟩ := eventually_atTop.mp <| tendsTo_eulerProduct_ofPowerSeries
    (fun q : Nat.Primes ↦ (q : ℕ)) (fun q ↦ L q) (fun q ↦ hL q q.property) (p ^ k)
  let p' : Nat.Primes := ⟨p, hp⟩
  have hp' : p' ∈ insert p' s := Finset.mem_insert_self _ _
  have hfactor (q : Nat.Primes) (hqp : q ≠ p') : bellSeries p hp (ofPowerSeries q (L q)) = 1 := by
    have hpq : ¬p ∣ q := fun h ↦ hqp (Nat.Primes.coe_nat_inj _ _ |>.mp
      ((Nat.prime_dvd_prime_iff_eq hp q.property).mp h).symm)
    rw [bellSeries_ofPowerSeries_of_not_dvd hp hpq, hL q q.property, map_one]
  rw [coeff_bellSeries, ← hs (insert p' s) (Finset.subset_insert _ _), ← coeff_bellSeries hp,
    map_prod, Finset.prod_eq_single_of_mem p' hp' fun q _ hqp ↦ hfactor q hqp]
  exact congrArg (coeff k) (bellSeries_ofPowerSeries hp _)

/-- The coefficient of a formal Euler product at a prime power `p ^ k` is the coefficient of
`T ^ k` in the local factor at `p`, provided every local factor has constant coefficient `1`. -/
theorem eulerProduct_ofPowerSeries_apply_prime_pow
    (hL : ∀ p : ℕ, p.Prime → constantCoeff (L p) = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    eulerProduct (fun q : Nat.Primes ↦ ofPowerSeries q (L q)) (p ^ k) = coeff k (L p) := by
  rw [← coeff_bellSeries hp, bellSeries_eulerProduct_ofPowerSeries hL hp]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {L : ℕ → PowerSeries R}

/-- The formal Euler product of local factors with constant coefficient `1` is multiplicative. -/
theorem isMultiplicative_eulerProduct_ofPowerSeries
    (hL : ∀ p : ℕ, p.Prime → constantCoeff (L p) = 1) :
    (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (L q)).IsMultiplicative :=
  isMultiplicative_eulerProduct _ fun q ↦
    isMultiplicative_ofPowerSeries_of_isPrimePow _ q.property.isPrimePow _ (hL q q.property)

/-- **The coefficients of a formal Euler product.** If every local factor has constant
coefficient `1`, the coefficient at `n ≠ 0` is `∏_{p ^ k ∥ n} [T ^ k] L(p; T)`. -/
theorem eulerProduct_ofPowerSeries_apply (hL : ∀ p : ℕ, p.Prime → constantCoeff (L p) = 1)
    {n : ℕ} (hn : n ≠ 0) :
    eulerProduct (fun q : Nat.Primes ↦ ofPowerSeries q (L q)) n =
      n.factorization.prod fun p k ↦ coeff k (L p) := by
  rw [(isMultiplicative_eulerProduct_ofPowerSeries hL).multiplicative_factorization _ hn]
  exact Finsupp.prod_congr fun p hp ↦ eulerProduct_ofPowerSeries_apply_prime_pow hL
    (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)) _

/-- **Removing finitely many local factors, coefficientwise.** Replacing the local factors at the
primes of a finite set `S` by `1` keeps the coefficients at the `n` with no prime factor in `S` and
replaces the others by `0`. -/
theorem eulerProduct_ofPowerSeries_ite_apply (hL : ∀ p : ℕ, p.Prime → constantCoeff (L p) = 1)
    (S : Finset ℕ) (n : ℕ) :
    eulerProduct (fun q : Nat.Primes ↦ ofPowerSeries q (if (q : ℕ) ∈ S then 1 else L q)) n =
      if Disjoint n.primeFactors S then
        eulerProduct (fun q : Nat.Primes ↦ ofPowerSeries q (L q)) n else 0 := by
  have hL' : ∀ p : ℕ, p.Prime → constantCoeff (if p ∈ S then 1 else L p) = 1 := fun p hp ↦ by
    split_ifs <;> simp [hL p hp]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [eulerProduct_ofPowerSeries_apply hL' hn, eulerProduct_ofPowerSeries_apply hL hn]
  split_ifs with hS
  · refine Finsupp.prod_congr fun p hp ↦ ?_
    simp [Finset.disjoint_left.mp hS (Nat.support_factorization n ▸ hp)]
  · obtain ⟨p, hpn, hpS⟩ := Finset.not_disjoint_iff.mp hS
    refine Finset.prod_eq_zero (Nat.support_factorization n ▸ hpn) ?_
    simp [hpS, coeff_one, Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hpn)]

end CommRing

section LSeries

variable {L : ℕ → PowerSeries ℂ} {s : ℂ}

/-- The `L`-series term of a formal Euler product at `p ^ k` is
`[T ^ k] L(p; T) · (p ^ (-s)) ^ k`. -/
private theorem term_eulerProduct_ofPowerSeries_prime_pow
    (hL : ∀ p : ℕ, p.Prime → constantCoeff (L p) = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    term (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (L q)) s (p ^ k) =
      coeff k (L p) * ((p : ℂ) ^ (-s)) ^ k := by
  rw [TauCeti.LSeries.term_pow p hp.ne_zero, eulerProduct_ofPowerSeries_apply_prime_pow hL hp]

/-- If the `L`-series of a formal Euler product converges absolutely at `s`, so does each local
series `∑_k [T ^ k] L(p; T) p^(-k s)`. -/
theorem summable_norm_coeff_mul_cpow_pow_of_LSeriesSummable
    (hL : ∀ p : ℕ, p.Prime → constantCoeff (L p) = 1)
    (hs : LSeriesSummable (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (L q)) s)
    {p : ℕ} (hp : p.Prime) :
    Summable fun k ↦ ‖coeff k (L p) * ((p : ℂ) ^ (-s)) ^ k‖ := by
  refine (hs.norm.comp_injective (Nat.pow_right_injective hp.two_le)).congr fun k ↦ ?_
  rw [Function.comp_apply, term_eulerProduct_ofPowerSeries_prime_pow hL hp]

/-- **The Euler product of power-series local factors.** If every local factor `L(p; T)` has
constant coefficient `1` and the `L`-series of the formal Euler product converges absolutely at
`s`, it is the product over all primes of the local series `∑_k [T ^ k] L(p; T) p^(-k s)`. -/
theorem LSeries_eulerProduct_ofPowerSeries_hasProd
    (hL : ∀ p : ℕ, p.Prime → constantCoeff (L p) = 1)
    (hs : LSeriesSummable (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (L q)) s) :
    HasProd (fun p : Nat.Primes ↦ ∑' k, coeff k (L p) * (((p : ℕ) : ℂ) ^ (-s)) ^ k)
      (LSeries (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (L q)) s) := by
  have hE := isMultiplicative_eulerProduct_ofPowerSeries hL
  have H := EulerProduct.eulerProduct_hasProd (by simp [hE.map_one])
    (TauCeti.LSeries.term_mul_of_coprime fun _ _ h ↦ hE.map_mul_of_coprime h) hs.norm
    (term_zero _ s)
  have hlocal : (fun p : Nat.Primes ↦ ∑' e, term (eulerProduct fun q : Nat.Primes ↦
      ofPowerSeries q (L q)) s ((p : ℕ) ^ e)) =
      fun p : Nat.Primes ↦ ∑' k, coeff k (L p) * (((p : ℕ) : ℂ) ^ (-s)) ^ k :=
    funext fun p ↦ tsum_congr (term_eulerProduct_ofPowerSeries_prime_pow hL p.property)
  rw [LSeries, ← hlocal]
  exact H

/-- **The Euler product of power-series local factors**, as an equality with `∏'`: under the
hypotheses of `ArithmeticFunction.LSeries_eulerProduct_ofPowerSeries_hasProd`, the `L`-series is
`∏' p, ∑_k [T ^ k] L(p; T) p^(-k s)`. -/
theorem LSeries_eulerProduct_ofPowerSeries_tprod
    (hL : ∀ p : ℕ, p.Prime → constantCoeff (L p) = 1)
    (hs : LSeriesSummable (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (L q)) s) :
    ∏' p : Nat.Primes, ∑' k, coeff k (L p) * (((p : ℕ) : ℂ) ^ (-s)) ^ k =
      LSeries (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (L q)) s :=
  (LSeries_eulerProduct_ofPowerSeries_hasProd hL hs).tprod_eq

/-- **Removing finitely many local factors.** Let `S` be a finite set of primes. If the `L`-series
of a formal Euler product converges absolutely at `s`, it is the product of the local series
`∑_k [T ^ k] L(p; T) p^(-k s)` at the primes of `S` and the `L`-series of the formal Euler product
with the local factors at `S` replaced by `1`. -/
theorem LSeries_eulerProduct_ofPowerSeries_eq_prod_mul
    (hL : ∀ p : ℕ, p.Prime → constantCoeff (L p) = 1) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hs : LSeriesSummable (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (L q)) s) :
    LSeries (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (L q)) s =
      (∏ p ∈ S, ∑' k, coeff k (L p) * ((p : ℂ) ^ (-s)) ^ k) *
        LSeries (eulerProduct fun q : Nat.Primes ↦
          ofPowerSeries q (if (q : ℕ) ∈ S then 1 else L q)) s := by
  classical
  have hL' : ∀ p : ℕ, p.Prime → constantCoeff (if p ∈ S then 1 else L p) = 1 := fun p hp ↦ by
    split_ifs <;> simp [hL p hp]
  have hs' : LSeriesSummable (eulerProduct fun q : Nat.Primes ↦
      ofPowerSeries q (if (q : ℕ) ∈ S then 1 else L q)) s := by
    refine .of_norm <| hs.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ norm_term_le s ?_
    rw [eulerProduct_ofPowerSeries_ite_apply hL]
    split_ifs <;> simp
  let F : ℕ → ℂ := fun p ↦ ∑' k, coeff k (L p) * ((p : ℂ) ^ (-s)) ^ k
  have hfin : HasProd (fun p : Nat.Primes ↦ if (p : ℕ) ∈ S then F p else 1) (∏ p ∈ S, F p) := by
    have h := hasProd_prod_of_ne_finset_one (s := S.subtype Nat.Prime) (L := .unconditional _)
      (f := fun p : Nat.Primes ↦ if (p : ℕ) ∈ S then F p else 1)
      fun p hp ↦ by simp [Finset.mem_subtype.not.mp hp]
    have hprod : ∏ p ∈ S.subtype Nat.Prime, (if (p : ℕ) ∈ S then F p else 1) =
        ∏ p ∈ S, F p := by
      rw [← Finset.prod_subtype_of_mem F hS]
      exact Finset.prod_congr rfl fun p hp ↦ by simp [Finset.mem_subtype.mp hp]
    convert h using 1
    exact hprod.symm
  refine (LSeries_eulerProduct_ofPowerSeries_hasProd hL hs).unique ?_
  convert hfin.mul (LSeries_eulerProduct_ofPowerSeries_hasProd hL' hs') using 1
  ext p
  by_cases hp : (p : ℕ) ∈ S
  · simp [hp, F, coeff_one]
  · simp [hp, F]

end LSeries

end ArithmeticFunction
