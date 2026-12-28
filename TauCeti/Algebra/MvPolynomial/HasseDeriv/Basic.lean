/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Data.Finsupp.Choose
public import TauCeti.Data.Finsupp.Interval

import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.Algebra.Order.AbsoluteValue.Basic

/-!
# Hasse derivatives of multivariate polynomials

For a multi-index `d : σ →₀ ℕ`, the `d`-th Hasse (divided) partial derivative `∂^d` of a
multivariate polynomial sends the monomial `X^m` to `(∏ⱼ (mⱼ choose dⱼ)) X^(m - d)`, which is
zero unless `d ≤ m`. It is defined over any commutative semiring, so it preserves integrality of
coefficients, and in a single variable `k! • ∂^(k eᵢ)` is the `k`-th partial derivative in `Xᵢ`
(`MvPolynomial.factorial_smul_hasseDeriv_single`).

Hasse derivatives are the Taylor coefficients of a polynomial: `P(X + Y) = ∑_d (∂^d P)(X) Y^d`
(see `TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor`). They are the jets used to measure the
vanishing of auxiliary polynomials at a point, as in the index of a polynomial in the proof of
Roth's theorem.

## Main definitions

* `MvPolynomial.hasseDeriv d`: the `d`-th Hasse derivative, as an `R`-linear endomorphism of
  `MvPolynomial σ R`.

## Main results

* `MvPolynomial.hasseDeriv_monomial`, `MvPolynomial.hasseDeriv_coeff`: the values on monomials
  and the coefficients `[X^m] ∂^d P = (∏ⱼ (mⱼ + dⱼ choose dⱼ)) [X^(m + d)] P`.
* `MvPolynomial.monomial_one_mul_hasseDeriv_monomial`,
  `MvPolynomial.X_pow_mul_hasseDeriv_single_monomial`: the Euler-type identities
  `X^d ∂^d (a X^m) = (∏ⱼ (mⱼ choose dⱼ)) a X^m` and `Xᵢ ^ k ∂ᵢ^(k) (a X^m) = (mᵢ choose k) a X^m`.
* `MvPolynomial.eval_const_hasseDeriv_monomial`: the jet `∂^d (a X^m)` at a diagonal point
  `(x, …, x)`.
* `MvPolynomial.abv_coeff_hasseDeriv_le`: for an absolute value `v`,
  `v([X^m] ∂^d P) ≤ 2 ^ |m + d| v([X^(m + d)] P)`; with partial degrees `≤ rᵢ` the factor is
  at most `2 ^ ∑ᵢ rᵢ` (`MvPolynomial.abv_coeff_hasseDeriv_le_of_degreeOf_le`), with coefficients
  also bounded by `B` this is `MvPolynomial.abv_coeff_hasseDeriv_le_two_pow_mul`, and at a
  nonarchimedean `v` the factor `2 ^ |m + d|` disappears
  (`MvPolynomial.abv_coeff_hasseDeriv_le_of_isNonarchimedean`).
* `MvPolynomial.hasseDeriv_zero`, `MvPolynomial.hasseDeriv_C`, `MvPolynomial.hasseDeriv_one`:
  `∂^0` is the identity and every other Hasse derivative kills constants.
* `MvPolynomial.hasseDeriv_map`, `MvPolynomial.hasseDeriv_rename`: Hasse derivatives commute with
  coefficient ring maps and with injective variable renamings.
* `MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt`, `MvPolynomial.degreeOf_hasseDeriv_le`: the
  derivative lowers the degree in `Xᵢ` by `dᵢ`; in particular
  `MvPolynomial.degreeOf_hasseDeriv_le_of_le` keeps any bound `degreeOf i P ≤ L i`; and
  `MvPolynomial.totalDegree_hasseDeriv_le` lowers the total degree by `|d|`, so that
  `MvPolynomial.hasseDeriv_eq_zero_of_totalDegree_lt` kills `P` when `|d|` exceeds its total
  degree.
* `MvPolynomial.factorial_smul_hasseDeriv_single`: `k! • ∂^(k eᵢ) P = (∂/∂Xᵢ)^k P`; so evaluating
  `(∂/∂Xᵢ)^k P` multiplies `(∂^(k eᵢ) P)(x)` by `k!`
  (`MvPolynomial.eval_iterate_pderiv_eq_factorial_mul`), and when `k!` is a unit (for instance
  `k < p` in characteristic `p`), an ordinary jet vanishes exactly when the corresponding Hasse jet
  does (`MvPolynomial.eval_iterate_pderiv_eq_zero_iff_eval_hasseDeriv_eq_zero`).
* `MvPolynomial.hasseDeriv_single_toMvPolynomial`,
  `MvPolynomial.hasseDeriv_toMvPolynomial_eq_zero`: on a polynomial in the single variable `Xᵢ`,
  `∂^(k eᵢ)` is the univariate `k`-th Hasse derivative, and `∂^d` vanishes whenever `d`
  differentiates in another variable `Xⱼ`.
* `MvPolynomial.hasseDeriv_comp`: `∂^a ∘ ∂^b = (∏ⱼ (aⱼ + bⱼ choose aⱼ)) • ∂^(a + b)`.
* `MvPolynomial.hasseDeriv_X`, `MvPolynomial.hasseDeriv_mul_X`: the value on a variable and the
  Leibniz rule `∂^d (P Xᵢ) = ∂^(d - eᵢ) P + (∂^d P) Xᵢ` (the first term only when
  `dᵢ ≠ 0`).

## References

* L. Pottmeyer, *Diophantine Approximation*, lecture notes (2022), §2.6, Lemma 2.6.1 and
  §3.5.3.
* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), ch. 6, p. 117.
* Mathlib's univariate Hasse derivative `Polynomial.hasseDeriv`
  (`Mathlib/Algebra/Polynomial/HasseDeriv.lean`, Johan Commelin), whose definition by `lsum` over
  monomials and whose statements of `hasseDeriv_map` and `hasseDeriv_comp` this file follows.
-/

public section

namespace MvPolynomial

open Finsupp

variable {R σ : Type*} [CommSemiring R]

/-- The `d`-th Hasse derivative `∂^d` of a multivariate polynomial, the linear map sending the
monomial `a X^m` to `(∏ⱼ (mⱼ choose dⱼ)) a X^(m - d)`. The coefficient vanishes unless `d ≤ m`. -/
noncomputable def hasseDeriv (d : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  Finsupp.lsum ℕ (fun m ↦ monomial (m - d) ∘ₗ
      DistribSMul.toLinearMap R R ((d.prod fun j k ↦ (m j).choose k : ℕ) : R)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The Hasse derivative of a monomial: `∂^d (a X^m) = (∏ⱼ (mⱼ choose dⱼ)) a X^(m - d)`. -/
@[simp]
theorem hasseDeriv_monomial (d m : σ →₀ ℕ) (a : R) :
    hasseDeriv d (monomial m a) =
      monomial (m - d) (((d.prod fun j k ↦ (m j).choose k : ℕ) : R) * a) := by
  simp [hasseDeriv]

/-- **An Euler-type identity for Hasse derivatives**:
`X^d ∂^d (a X^m) = (∏ⱼ (mⱼ choose dⱼ)) a X^m`. -/
theorem monomial_one_mul_hasseDeriv_monomial (d m : σ →₀ ℕ) (a : R) :
    monomial d 1 * hasseDeriv d (monomial m a) =
      (d.prod fun j k ↦ (m j).choose k) • monomial m a := by
  rw [hasseDeriv_monomial, smul_monomial, nsmul_eq_mul]
  by_cases hd : d ≤ m
  · rw [monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hd]
  · simp [prod_choose_eq_zero_iff.2 hd]

/-- **An Euler-type identity for Hasse derivatives**: `Xᵢ ^ k ∂ᵢ^(k) (a X^m) = (mᵢ choose k) a X^m`,
where `∂ᵢ^(k)` is the Hasse derivative of order `k` in `Xᵢ`. -/
theorem X_pow_mul_hasseDeriv_single_monomial (i : σ) (k : ℕ) (m : σ →₀ ℕ) (a : R) :
    X i ^ k * hasseDeriv (single i k) (monomial m a) = (m i).choose k • monomial m a := by
  rw [X_pow_eq_monomial, monomial_one_mul_hasseDeriv_monomial, prod_single_index (by simp)]

/-- The jet `∂^d (a X^m)` at the diagonal point `(x, …, x)` is
`(∏ⱼ (mⱼ choose dⱼ)) a x ^ (∑ⱼ (mⱼ - dⱼ))`. -/
theorem eval_const_hasseDeriv_monomial [Fintype σ] (x : R) (d m : σ →₀ ℕ) (a : R) :
    eval (fun _ ↦ x) (hasseDeriv d (monomial m a)) =
      ((∏ j, (m j).choose (d j) : ℕ) : R) * (a * x ^ ∑ j, (m j - d j)) := by
  simp only [hasseDeriv_monomial, eval_monomial, prod_fintype _ _ (fun _ ↦ pow_zero x),
    prod_fintype _ _ (fun j ↦ Nat.choose_zero_right (m j)), Finset.prod_pow_eq_pow_sum,
    tsub_apply]
  ring

/-- The coefficients of a Hasse derivative:
`[X^m] ∂^d P = (∏ⱼ (mⱼ + dⱼ choose dⱼ)) [X^(m + d)] P`. -/
@[simp]
theorem hasseDeriv_coeff (d m : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (hasseDeriv d P).coeff m =
      ((d.prod fun j k ↦ (m j + k).choose k : ℕ) : R) * P.coeff (m + d) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [hasseDeriv_monomial, coeff_monomial, coeff_monomial]
    by_cases h : n = m + d
    · subst h
      simp only [add_tsub_cancel_right, ↓reduceIte]
      exact congrArg (fun c : ℕ ↦ (c : R) * a)
        (Finsupp.prod_congr fun j _ ↦ by rw [add_apply])
    · rw [ite_eq_right (Ne.symm h), mul_zero, ite_eq_right_iff]
      intro h'
      by_cases hdn : d ≤ n
      · exact absurd ((tsub_eq_iff_eq_add_of_le hdn).1 h'.symm) h
      · simp [prod_choose_eq_zero_iff.2 hdn]
  | add p q hp hq => simp [hp, hq, mul_add]

/-- An absolute value of a coefficient of a Hasse derivative is at most `2 ^ |m + d|` times that
of the coefficient it comes from: `v([X^m] ∂^d P) ≤ 2 ^ |m + d| v([X^(m + d)] P)`. -/
theorem abv_coeff_hasseDeriv_le {S : Type*} [Semiring S] [PartialOrder S] [IsOrderedRing S]
    (abv : AbsoluteValue R S) (d m : σ →₀ ℕ) (P : MvPolynomial σ R) :
    abv ((hasseDeriv d P).coeff m) ≤ 2 ^ (m + d).degree * abv (P.coeff (m + d)) := by
  rw [hasseDeriv_coeff]
  refine (abv.apply_natCast_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (abv.nonneg _))
  have h : (d.prod fun j k ↦ (m j + k).choose k) = d.prod fun j k ↦ ((m + d) j).choose k :=
    Finsupp.prod_congr fun j _ ↦ by rw [add_apply]
  rw [h, ← Nat.cast_ofNat, ← Nat.cast_pow]
  exact Nat.mono_cast (Finsupp.prod_choose_le_two_pow_degree d (m + d))

/-- If `P` has partial degrees `degreeOf i P ≤ r i`, then
`v([X^m] ∂^d P) ≤ 2 ^ ∑ᵢ rᵢ * v([X^(m + d)] P)`. -/
theorem abv_coeff_hasseDeriv_le_of_degreeOf_le {S : Type*} [Semiring S] [PartialOrder S]
    [IsOrderedRing S] [Fintype σ] (abv : AbsoluteValue R S) {P : MvPolynomial σ R}
    {r : σ → ℕ} (hdeg : ∀ i, P.degreeOf i ≤ r i) (d m : σ →₀ ℕ) :
    abv ((hasseDeriv d P).coeff m) ≤ 2 ^ (∑ i, r i) * abv (P.coeff (m + d)) := by
  by_cases hm : P.coeff (m + d) = 0
  · simp [hasseDeriv_coeff, hm]
  refine (abv_coeff_hasseDeriv_le abv d m P).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two ?_) (abv.nonneg _))
  rw [Finsupp.degree_eq_sum]
  exact Finset.sum_le_sum fun j _ ↦ (monomial_le_degreeOf j (mem_support_iff.2 hm)).trans (hdeg j)

/-- If `P` has partial degrees `degreeOf i P ≤ r i` and coefficients of absolute value at most
`B`, then every coefficient of every Hasse derivative of `P` has absolute value at most
`2 ^ ∑ᵢ rᵢ * B`. -/
theorem abv_coeff_hasseDeriv_le_two_pow_mul {S : Type*} [Semiring S] [PartialOrder S]
    [IsOrderedRing S] [Fintype σ] (abv : AbsoluteValue R S) {P : MvPolynomial σ R}
    {r : σ → ℕ} (hdeg : ∀ i, P.degreeOf i ≤ r i) {B : S} (hB : ∀ μ, abv (P.coeff μ) ≤ B)
    (d m : σ →₀ ℕ) : abv ((hasseDeriv d P).coeff m) ≤ 2 ^ (∑ i, r i) * B :=
  (abv_coeff_hasseDeriv_le_of_degreeOf_le abv hdeg d m).trans
    (mul_le_mul_of_nonneg_left (hB _) (pow_nonneg zero_le_two _))

/-- At a nonarchimedean absolute value the binomial coefficients of a Hasse derivative are at
most `1`, so `v([X^m] ∂^d P) ≤ v([X^(m + d)] P)`. -/
theorem abv_coeff_hasseDeriv_le_of_isNonarchimedean {S : Type*} [Semiring S] [LinearOrder S]
    {abv : AbsoluteValue R S} (hv : IsNonarchimedean abv) (d m : σ →₀ ℕ) (P : MvPolynomial σ R) :
    abv ((hasseDeriv d P).coeff m) ≤ abv (P.coeff (m + d)) := by
  rw [hasseDeriv_coeff]
  exact hv.nmul_le (by simp)

/-- The `0`-th Hasse derivative is the identity. -/
@[simp]
theorem hasseDeriv_zero :
    hasseDeriv (0 : σ →₀ ℕ) = (LinearMap.id : MvPolynomial σ R →ₗ[R] _) := by
  refine LinearMap.ext fun P ↦ ?_
  ext m
  simp [hasseDeriv_coeff]

/-- Every Hasse derivative of positive order kills constants. -/
@[simp]
theorem hasseDeriv_C {d : σ →₀ ℕ} (hd : d ≠ 0) (a : R) : hasseDeriv d (C a) = 0 := by
  rw [← monomial_zero', hasseDeriv_monomial,
    prod_choose_eq_zero_iff.2 (by simpa [nonpos_iff_eq_zero] using hd)]
  simp

/-- Every Hasse derivative of positive order kills the constant polynomial `1`. -/
@[simp]
theorem hasseDeriv_one {d : σ →₀ ℕ} (hd : d ≠ 0) : hasseDeriv d (1 : MvPolynomial σ R) = 0 := by
  simpa only [map_one] using (hasseDeriv_C (R := R) hd 1)

/-- Hasse derivatives commute with coefficient ring maps. -/
@[simp]
theorem hasseDeriv_map {S : Type*} [CommSemiring S] (f : R →+* S) (d : σ →₀ ℕ)
    (P : MvPolynomial σ R) : hasseDeriv d (map f P) = map f (hasseDeriv d P) := by
  ext m
  simp [hasseDeriv_coeff, coeff_map, map_finsuppProd]

/-- Hasse derivatives commute with injective variable renamings, with the derivative multi-index
pushed forward along the renaming. -/
theorem hasseDeriv_rename {τ : Type*} {f : σ → τ} (hf : Function.Injective f) (d : σ →₀ ℕ)
    (P : MvPolynomial σ R) :
    hasseDeriv (d.mapDomain f) (rename f P) = rename f (hasseDeriv d P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [rename_monomial, hasseDeriv_monomial, hasseDeriv_monomial, rename_monomial,
      ← Finsupp.mapDomain_tsub hf, Finsupp.prod_mapDomain_index_inj hf]
    congr 3
    exact Finsupp.prod_congr fun i _ ↦ by rw [Finsupp.mapDomain_apply_of_injective hf]
  | add p q hp hq => simp [hp, hq]

/-- If the degree of `P` in `Xᵢ` is less than `dᵢ`, then `∂^d P = 0`. -/
theorem hasseDeriv_eq_zero_of_degreeOf_lt {d : σ →₀ ℕ} {P : MvPolynomial σ R} {i : σ}
    (h : P.degreeOf i < d i) : hasseDeriv d P = 0 := by
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  have : P.coeff (m + d) = 0 := notMem_support_iff.1 fun hm ↦ by
    have := monomial_le_degreeOf i hm
    simp only [add_apply] at this
    omega
  simp [hasseDeriv_coeff, this]

/-- The Hasse derivative `∂^d` lowers the degree in `Xᵢ` by at least `dᵢ`. -/
theorem degreeOf_hasseDeriv_le (d : σ →₀ ℕ) (P : MvPolynomial σ R) (i : σ) :
    (hasseDeriv d P).degreeOf i ≤ P.degreeOf i - d i := by
  refine degreeOf_le_iff.2 fun m hm ↦ ?_
  rw [mem_support_iff, hasseDeriv_coeff] at hm
  have := monomial_le_degreeOf i (mem_support_iff.2 (right_ne_zero_of_mul hm))
  simp only [add_apply] at this
  omega

/-- If `P` has partial degrees `degreeOf i P ≤ L i`, then so does every Hasse derivative of `P`. -/
theorem degreeOf_hasseDeriv_le_of_le {P : MvPolynomial σ R} {L : σ → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) (d : σ →₀ ℕ) (i : σ) : (hasseDeriv d P).degreeOf i ≤ L i :=
  (degreeOf_hasseDeriv_le d P i).trans ((Nat.sub_le _ _).trans (hL i))

/-- A Hasse derivative `∂^d` of order `|d|` greater than the total degree of `P` kills `P`. -/
theorem hasseDeriv_eq_zero_of_totalDegree_lt {d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (h : P.totalDegree < d.degree) : hasseDeriv d P = 0 := by
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  have hm : P.totalDegree < ∑ i ∈ (m + d).support, (m + d) i := by
    rw [← Finsupp.degree_apply, map_add]
    omega
  simp [coeff_eq_zero_of_totalDegree_lt hm]

/-- The Hasse derivative `∂^d` lowers the total degree by at least `|d|`. -/
theorem totalDegree_hasseDeriv_le (d : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (hasseDeriv d P).totalDegree ≤ P.totalDegree - d.degree := by
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, hasseDeriv_coeff] at hm
  -- `le_totalDegree` bounds `m.sum fun _ e ↦ e`, which is `Finsupp.degree m` by definition.
  have h : (m + d).degree ≤ P.totalDegree :=
    le_totalDegree (mem_support_iff.2 (right_ne_zero_of_mul hm))
  rw [map_add] at h
  exact (Nat.le_sub_of_add_le h : m.degree ≤ P.totalDegree - d.degree)

/-- Differentiating `∂^(k eᵢ)` with respect to `Xᵢ` gives `(k + 1) ∂^((k + 1) eᵢ)`. -/
@[simp]
theorem pderiv_hasseDeriv_single (i : σ) (k : ℕ) (P : MvPolynomial σ R) :
    pderiv i (hasseDeriv (single i k) P) = (k + 1) • hasseDeriv (single i (k + 1)) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    simp only [hasseDeriv_monomial, pderiv_monomial, prod_single_index, Nat.choose_zero_right,
      tsub_tsub, ← single_add, smul_monomial, tsub_apply, single_eq_same]
    congr 1
    rw [nsmul_eq_mul, mul_right_comm, ← Nat.cast_mul, ← Nat.choose_succ_right_eq]
    push_cast
    ring
  | add p q hp hq => simp [hp, hq]

/-- The Hasse derivative `∂^(k eᵢ)` is the `k`-th partial derivative in `Xᵢ` divided by `k!`:
`k! • ∂^(k eᵢ) P = (∂/∂Xᵢ)^k P`. -/
theorem factorial_smul_hasseDeriv_single (i : σ) (k : ℕ) (P : MvPolynomial σ R) :
    k.factorial • hasseDeriv (single i k) P = (pderiv i)^[k] P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, map_nsmul, pderiv_hasseDeriv_single, smul_smul,
      Nat.factorial_succ, mul_comm]

/-- Evaluating `(∂/∂Xᵢ)^k P` at a tuple `x` in an `R`-algebra `S` gives `k!` times the evaluated
Hasse derivative `∂^(k eᵢ) P`. -/
theorem aeval_iterate_pderiv_eq_factorial_mul {S : Type*} [CommSemiring S] [Algebra R S]
    (i : σ) (k : ℕ) (x : σ → S) (P : MvPolynomial σ R) :
    aeval x ((pderiv i)^[k] P) = (k.factorial : S) * aeval x (hasseDeriv (single i k) P) := by
  rw [← factorial_smul_hasseDeriv_single, map_nsmul, nsmul_eq_mul]

/-- Evaluating `(∂/∂Xᵢ)^k P` at `x` gives `k!` times `(∂^(k eᵢ) P)(x)`. -/
theorem eval_iterate_pderiv_eq_factorial_mul (i : σ) (k : ℕ) (x : σ → R) (P : MvPolynomial σ R) :
    eval x ((pderiv i)^[k] P) = (k.factorial : R) * eval x (hasseDeriv (single i k) P) := by
  rw [← factorial_smul_hasseDeriv_single, map_nsmul, nsmul_eq_mul]

/-- If `k!` is a unit, the `k`-th partial derivative in `Xᵢ` vanishes exactly when the Hasse
derivative along `k • eᵢ` does. -/
theorem iterate_pderiv_eq_zero_iff_hasseDeriv_eq_zero {k : ℕ} (hk : IsUnit (k.factorial : R))
    (i : σ) (P : MvPolynomial σ R) :
    (pderiv i)^[k] P = 0 ↔ hasseDeriv (single i k) P = 0 := by
  rw [← factorial_smul_hasseDeriv_single, ← Nat.cast_smul_eq_nsmul R, hk.smul_eq_zero]

/-- If `k!` is a unit, the ordinary jet `(∂ᵢ^k P)(a)` vanishes exactly when the Hasse jet
`(∂^(k eᵢ) P)(a)` does. -/
theorem eval_iterate_pderiv_eq_zero_iff_eval_hasseDeriv_eq_zero {k : ℕ}
    (hk : IsUnit (k.factorial : R)) (i : σ) (P : MvPolynomial σ R) (a : σ → R) :
    eval a ((pderiv i)^[k] P) = 0 ↔ eval a (hasseDeriv (single i k) P) = 0 := by
  rw [eval_iterate_pderiv_eq_factorial_mul, hk.mul_right_eq_zero]

/-- In characteristic `p`, for `k < p` the ordinary jet `(∂ᵢ^k P)(a)` vanishes exactly when the
Hasse jet `(∂^(k eᵢ) P)(a)` does. -/
theorem eval_iterate_pderiv_eq_zero_iff_eval_hasseDeriv_eq_zero_of_lt {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] {k : ℕ} (hk : k < p) (i : σ) (P : MvPolynomial σ R)
    (a : σ → R) : eval a ((pderiv i)^[k] P) = 0 ↔ eval a (hasseDeriv (single i k) P) = 0 :=
  eval_iterate_pderiv_eq_zero_iff_eval_hasseDeriv_eq_zero
    ((IsUnit.natCast_factorial_iff_of_charP p).2 hk) i P a

/-- On a polynomial in the single variable `Xᵢ`, the Hasse derivative `∂^(k eᵢ)` is the
univariate `k`-th Hasse derivative. -/
@[simp]
theorem hasseDeriv_single_toMvPolynomial (i : σ) (k : ℕ) (p : Polynomial R) :
    hasseDeriv (single i k) (p.toMvPolynomial i) =
      (Polynomial.hasseDeriv k p).toMvPolynomial i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [single_tsub]

/-- On a polynomial in the single variable `Xᵢ`, every Hasse derivative `∂^d` that differentiates
in another variable `Xⱼ` (that is, `dⱼ ≠ 0` for some `j ≠ i`) vanishes. -/
theorem hasseDeriv_toMvPolynomial_eq_zero {d : σ →₀ ℕ} {i j : σ} (hij : i ≠ j) (hd : d j ≠ 0)
    (p : Polynomial R) : hasseDeriv d (p.toMvPolynomial i) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [Polynomial.toMvPolynomial_monomial, hasseDeriv_monomial,
      prod_choose_eq_zero_iff.2 fun h ↦ hd ?_]
    · simp
    · simpa [hij, hij.symm] using Finsupp.le_def.1 h j

/-- The composition rule `∂^a ∘ ∂^b = (∏ⱼ (aⱼ + bⱼ choose aⱼ)) • ∂^(a + b)`. -/
theorem hasseDeriv_comp (a b : σ →₀ ℕ) :
    (hasseDeriv a).comp (hasseDeriv b) =
      (a.prod fun j k ↦ (k + b j).choose k) •
        (hasseDeriv (a + b) : MvPolynomial σ R →ₗ[R] _) := by
  classical
  refine linearMap_ext fun m ↦ LinearMap.ext_ring ?_
  have ha : a.support ⊆ a.support ∪ b.support := Finset.subset_union_left
  have hb : b.support ⊆ a.support ∪ b.support := Finset.subset_union_right
  have hab : (a + b).support ⊆ a.support ∪ b.support := Finsupp.support_add
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hasseDeriv_monomial, smul_monomial,
    tsub_tsub, add_comm b a,
    Finsupp.prod_of_support_subset a ha (fun j k ↦ ((m - b) j).choose k)
      (fun _ _ ↦ Nat.choose_zero_right _),
    Finsupp.prod_of_support_subset b hb (fun j k ↦ (m j).choose k)
      (fun _ _ ↦ Nat.choose_zero_right _),
    Finsupp.prod_of_support_subset (a + b) hab (fun j k ↦ (m j).choose k)
      (fun _ _ ↦ Nat.choose_zero_right _),
    Finsupp.prod_of_support_subset _ ha (fun j k ↦ (k + b j).choose k) fun _ _ ↦
      Nat.choose_zero_right _]
  congr 1
  rw [nsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  -- In each coordinate:
  -- `(m - b).choose a * m.choose b = (a + b).choose a * m.choose (a + b)`.
  have h := Nat.choose_mul (n := m j) (Nat.le_add_left (b j) (a j))
  rw [Nat.add_sub_cancel] at h
  rw [tsub_apply, add_apply, Nat.choose_symm_add]
  linarith

/-- The Leibniz rule for multiplication by a variable:
`∂^d (P Xᵢ) = ∂^(d - eᵢ) P + (∂^d P) Xᵢ`, where the first term is present only when `dᵢ ≠ 0`. -/
theorem hasseDeriv_mul_X (d : σ →₀ ℕ) (P : MvPolynomial σ R) (i : σ) :
    hasseDeriv d (P * X i) =
      (if d i = 0 then 0 else hasseDeriv (d - single i 1) P) + hasseDeriv d P * X i := by
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    -- A monomial whose coefficient carries the binomial factor of `d'` only depends on its
    -- exponent when `d' ≤ n`.
    have key {e e' d' : σ →₀ ℕ} (h : d' ≤ n → e = e') :
        monomial e (((d'.prod fun j k ↦ (n j).choose k : ℕ) : R) * a) =
          monomial e' (((d'.prod fun j k ↦ (n j).choose k : ℕ) : R) * a) := by
      by_cases hd : d' ≤ n
      · rw [h hd]
      · rw [prod_choose_eq_zero_iff.2 hd, Nat.cast_zero, zero_mul, monomial_zero, monomial_zero]
    rw [← pow_one (X i), ← monomial_add_single, hasseDeriv_monomial, hasseDeriv_monomial,
      hasseDeriv_monomial, ← monomial_add_single, prod_choose_add_single]
    split_ifs with hi
    · rw [add_zero, zero_add]
      exact key fun h ↦ (tsub_add_eq_add_tsub h).symm
    · rw [Nat.cast_add, add_mul, map_add, add_comm]
      congr 1
      · refine key fun h ↦ ?_
        ext j
        have hj := Finsupp.le_def.1 h j
        rcases eq_or_ne i j with rfl | hij
        · simp only [tsub_apply, add_apply, single_eq_same] at hj ⊢
          omega
        · simp [hij] at hj ⊢
      · exact key fun h ↦ (tsub_add_eq_add_tsub h).symm
  | add p q hp hq =>
    simp only [add_mul, map_add, hp, hq]
    split_ifs <;> abel

/-- The Hasse derivative of a variable is the variable in order zero, `1` in its corresponding
first order, and `0` in every other order. -/
@[simp]
theorem hasseDeriv_X [DecidableEq σ] (d : σ →₀ ℕ) (i : σ) :
    hasseDeriv d (X i : MvPolynomial σ R) =
      if d = 0 then X i else if d = single i 1 then 1 else 0 := by
  rw [← one_mul (X i), hasseDeriv_mul_X]
  by_cases hd : d = 0
  · subst d
    simp
  · by_cases hdi : d i = 0
    · have hds : d ≠ single i 1 := by
        intro h
        subst d
        simp at hdi
      simp [hd, hdi, hds]
    · by_cases hds : d = single i 1
      · subst d
        simp
      · have hsub : d - single i 1 ≠ 0 := by
          intro h
          apply hds
          rw [tsub_eq_zero_iff_le] at h
          exact le_antisymm h (single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hdi))
        simp [hd, hdi, hds, hsub]

/-- `∂^(2, 0) (X₀³ X₁) = 3 X₀ X₁` over `ℤ`. -/
example : hasseDeriv (single 0 2) (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℤ) = 3 * (X 0 * X 1) := by
  have h1 : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℤ) = monomial (single 0 3 + single 1 1) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul]
  have h2 : (3 * (X 0 * X 1) : MvPolynomial (Fin 2) ℤ) = monomial (single 0 1 + single 1 1) 3 := by
    rw [X, X, monomial_mul_monomial, one_mul, ← map_ofNat C 3, C_mul_monomial, mul_one]
  have h3 : (single 0 3 + single 1 1 - single 0 2 : Fin 2 →₀ ℕ) = single 0 1 + single 1 1 := by
    ext j
    fin_cases j <;> simp
  rw [h1, h2, hasseDeriv_monomial, prod_single_index (by simp), h3]
  simp

/-- The divided derivative is not the ordinary one: `∂^(2) X₀² = 1`, while differentiating
`X₀²` twice gives `2`. -/
example : hasseDeriv (single 0 2) (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) = 1 ∧
    (pderiv 0)^[2] (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) = 2 := by
  refine ⟨by simp [X_pow_eq_monomial], ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, X_pow_eq_monomial,
    pderiv_monomial, ← single_tsub]
  norm_num [monomial_zero', map_ofNat]

end MvPolynomial
