/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.HasseDeriv

import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Data.ZMod.Basic

/-!
# Support and Hasse derivatives of expanded polynomials

`Polynomial.support_expand` identifies the support of a positive expansion by reindexing
the support of the original polynomial, using Mathlib's coefficient formulas.
`Polynomial.contractLinearMap` records Mathlib's `Polynomial.contract p`, the left inverse of
`Polynomial.expand`, as a linear map for `p ≠ 0`, and `Polynomial.natDegree_contract_le` bounds
its degree. It is also a right inverse on the polynomials whose coefficients vanish in the degrees
not divisible by `p` (`Polynomial.expand_contract_of_coeff_eq_zero`).

In exponential characteristic `p`, the Hasse derivatives of `g(X^(p^e))` vanish
at every order not divisible by `p^e`. Consequently Hasse differentiation of order below
`p^e` commutes with
multiplication by an expanded polynomial. This is the linearity over polynomials in
`X^(p^e)` used when differentiating restrictions to Frobenius graphs.

The statements hold over commutative semirings, including rings with zero divisors, and
include `e = 0`, when the only permitted order in the multiplication identity is zero.
Unlike ordinary differentiation, these identities also control orders between `p` and `p^e`.

The power `f ^ p^e` is the expansion of the polynomial whose coefficients are the
`p^e`-th powers of the coefficients of `f` (Mathlib's `Polynomial.map_iterateFrobenius_expand`).
So its Hasse derivatives also vanish at every order not divisible by `p^e`
(`Polynomial.hasseDeriv_pow_expChar_pow_eq_zero`, and `Polynomial.hasseDeriv_pow_expChar_eq_zero`
for `e = 1`).

In the other direction, over a commutative semiring of characteristic `p`, a polynomial with
zero derivative is an expansion, so it is a `p`-th power as soon as its coefficients are
(`Polynomial.exists_pow_eq_of_derivative_eq_zero`). The coefficient ring need not be perfect.

The binomial-coefficient argument is the one underlying Iwaniec–Kowalski,
*Analytic Number Theory*, §11.6, Lemma 11.17. We use Mathlib's `Polynomial.expand`
and `Polynomial.hasseDeriv` throughout.
-/

public section

namespace Polynomial

/-- Substituting `X ^ m` for `X` with `0 < m` multiplies the support indices by `m`. -/
theorem support_expand {R : Type*} [CommSemiring R] (P : R[X]) {m : ℕ} (hm : 0 < m) :
    (expand R m P).support = P.support.map ⟨fun i ↦ m * i, mul_right_injective₀ hm.ne'⟩ := by
  ext k
  rcases em (m ∣ k) with ⟨i, rfl⟩ | hk
  · rw [mem_support_iff, coeff_expand_mul' hm, ← mem_support_iff]
    exact (Finset.mem_map' _).symm
  · refine iff_of_false ?_ ?_
    · rw [mem_support_iff, coeff_expand hm, ite_eq_right hk]
      exact fun hne ↦ hne rfl
    · intro hk'
      obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hk'
      exact hk ⟨i, hi.symm⟩

/-- For `p ≠ 0`, the degree of `Polynomial.contract p f` is at most the degree of `f` divided by
`p`, rounded down. -/
theorem natDegree_contract_le {R : Type*} [CommSemiring R] {p : ℕ} (hp : p ≠ 0) (f : R[X]) :
    (contract p f).natDegree ≤ f.natDegree / p :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ by
    rw [coeff_contract hp, coeff_eq_zero_of_natDegree_lt ((Nat.div_lt_iff_lt_mul hp.pos).1 hn)]

/-- For `p ≠ 0`, `Polynomial.contract p`, which sends `∑ aₙ X^(n * p)` to `∑ aₙ X^n`, as a
linear map. -/
noncomputable def contractLinearMap {R : Type*} [CommSemiring R] {p : ℕ} (hp : p ≠ 0) :
    R[X] →ₗ[R] R[X] where
  toFun := contract p
  map_add' := contract_add hp
  map_smul' c f := by ext n; simp [coeff_contract hp]

/-- `Polynomial.contractLinearMap hp` applies `Polynomial.contract p`. -/
@[simp]
theorem contractLinearMap_apply {R : Type*} [CommSemiring R] {p : ℕ} (hp : p ≠ 0) (f : R[X]) :
    contractLinearMap hp f = contract p f :=
  (rfl)

/-- `Polynomial.contractLinearMap hp` is a left inverse of `Polynomial.expand R p`. -/
theorem contractLinearMap_comp_expand {R : Type*} [CommSemiring R] {p : ℕ} (hp : p ≠ 0) :
    contractLinearMap hp ∘ₗ (expand R p).toLinearMap = LinearMap.id :=
  LinearMap.ext fun _ ↦ contract_expand _ hp

/-- A polynomial whose coefficients vanish in every degree not divisible by `p` is the expansion
of its contraction: `Polynomial.contract p` is then a right inverse of `Polynomial.expand R p`.
For `p = 0` such a polynomial is a constant. -/
theorem expand_contract_of_coeff_eq_zero {R : Type*} [CommSemiring R] {p : ℕ} {f : R[X]}
    (hf : ∀ n, ¬p ∣ n → f.coeff n = 0) : expand R p (contract p f) = f := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- Every coefficient of positive degree vanishes, so `f` is the constant `f.coeff 0`.
    have hC : f = C (f.coeff 0) := by
      ext (_ | n)
      · simp
      · simp [hf (n + 1) (by simp)]
    rw [hC, contract_C, expand_C]
  ext n
  rw [coeff_expand (Nat.pos_of_ne_zero hp)]
  split_ifs with h
  · rw [coeff_contract hp, Nat.div_mul_cancel h]
  · exact (hf n h).symm

variable {R : Type*} [CommSemiring R] {p : ℕ} [ExpChar R p]

/-- A Hasse derivative of order not divisible by `p^e` annihilates every polynomial in
`X^(p^e)`, over any commutative semiring of exponential characteristic `p`. -/
theorem hasseDeriv_expand_eq_zero {e k : ℕ} (hk : ¬p ^ e ∣ k)
    (g : R[X]) : hasseDeriv k (expand R (p ^ e) g) = 0 := by
  have hq : 0 < p ^ e := expChar_pow_pos R p e
  induction g using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg, add_zero]
  | monomial n r =>
    have hpoly : (X + 1 : R[X]) ^ (n * p ^ e) =
        expand R (p ^ e) ((X + 1) ^ n) := by
      rw [Nat.mul_comm n, pow_mul, add_pow_expChar_pow, one_pow]
      simp
    have hchoose : (Nat.choose (n * p ^ e) k : R) = 0 := by
      rw [← coeff_X_add_one_pow R, hpoly, coeff_expand hq, ite_eq_right hk]
    simp only [expand_monomial, hasseDeriv_monomial, hchoose, zero_mul,
      monomial_zero_right]

/-- A Hasse derivative of order not divisible by `p^e` annihilates every `p^e`-th power, over any
commutative semiring of exponential characteristic `p`. -/
@[simp]
theorem hasseDeriv_pow_expChar_pow_eq_zero {e k : ℕ} (hk : ¬p ^ e ∣ k) (f : R[X]) :
    hasseDeriv k (f ^ p ^ e) = 0 := by
  rw [← map_iterateFrobenius_expand p f e, map_expand, hasseDeriv_expand_eq_zero hk]

/-- A Hasse derivative of order not divisible by `p` annihilates every `p`-th power, over any
commutative semiring of exponential characteristic `p`. -/
@[simp]
theorem hasseDeriv_pow_expChar_eq_zero {k : ℕ} (hk : ¬p ∣ k) (f : R[X]) :
    hasseDeriv k (f ^ p) = 0 := by
  simpa using hasseDeriv_pow_expChar_pow_eq_zero (e := 1) (by simpa using hk) f

/-- Hasse differentiation of order below `p^e` is linear over polynomials in `X^(p^e)`:
an expanded factor can be pulled outside the derivative. No factorial is inverted. -/
theorem hasseDeriv_expand_mul {e k : ℕ} (hk : k < p ^ e) (g f : R[X]) :
    hasseDeriv k (expand R (p ^ e) g * f) =
      expand R (p ^ e) g * hasseDeriv k f := by
  classical
  rw [hasseDeriv_mul, Finset.sum_eq_single (0, k)]
  · simp
  · intro ij hij hne
    have hij' := Finset.mem_antidiagonal.mp hij
    have hi : 0 < ij.1 := by
      by_contra! h
      have : ij = (0, k) := by ext <;> omega
      exact hne this
    rw [hasseDeriv_expand_eq_zero (Nat.not_dvd_of_pos_of_lt hi (by omega)), zero_mul]
  · simp

/-- At exponent zero the multiplication identity is the identity for the zeroth derivative. -/
example (g f : R[X]) :
    hasseDeriv 0 (expand R (p ^ 0) g * f) = g * f := by
  simp

/-- The identity includes orders at least the characteristic: here `p = 2`, `p^e = 4`,
and the order is `2`. -/
example : hasseDeriv 2 (expand (ZMod 2) (2 ^ 2) X * X ^ 2) =
    (X ^ 4 : (ZMod 2)[X]) := by
  rw [hasseDeriv_expand_mul (p := 2) (e := 2) (by decide)]
  simp [← monomial_one_one_eq_X, monomial_pow]

/-- The strict order bound is necessary: at order `p^e` an expanded `X` has derivative `1`,
whereas differentiating its cofactor `1` gives zero. -/
example : hasseDeriv 2 (expand (ZMod 2) (2 ^ 1) X * 1) = 1 ∧
    expand (ZMod 2) (2 ^ 1) X * hasseDeriv 2 1 = 0 := by
  norm_num [← monomial_one_one_eq_X, monomial_pow, hasseDeriv_apply_one]

/-- In prime characteristic `p`, a polynomial with zero derivative whose coefficients are all `p`-th
powers is itself a `p`-th power. The coefficient semiring may have zero divisors. -/
theorem exists_pow_eq_of_derivative_eq_zero (p : ℕ) [Fact p.Prime] [CharP R p] {f : R[X]}
    (hf : derivative f = 0) (hcoeff : ∀ n, ∃ a, a ^ p = f.coeff n) : ∃ g, g ^ p = f := by
  have hp : p.Prime := Fact.out
  have hf' : expand R p (contract p f) = f := by
    refine expand_contract_of_coeff_eq_zero fun n hn ↦ ?_
    -- For `p ∤ n` the coefficient `n a` of the derivative is zero, and `n` is invertible.
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n)
      (by rintro rfl; exact hn (dvd_zero p))
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn).symm hp.one_lt
    have h1 : (((n + 1) * m : ℕ) : R) = 1 := by
      rw [CharP.cast_eq_mod R p, hm, Nat.cast_one]
    have h0 : f.coeff (n + 1) * ((n : R) + 1) = 0 := by rw [← coeff_derivative, hf, coeff_zero]
    calc f.coeff (n + 1) = f.coeff (n + 1) * ((n + 1) * m : ℕ) := by rw [h1, mul_one]
      _ = f.coeff (n + 1) * ((n : R) + 1) * m := by push_cast; ring
      _ = 0 := by rw [h0, zero_mul]
  obtain ⟨g, hg⟩ : contract p f ∈ lifts (frobenius R p) := by
    refine (lifts_iff_coeff_lifts _).mpr fun n ↦ ?_
    rw [coeff_contract hp.ne_zero]
    exact hcoeff _
  refine ⟨g, ?_⟩
  rw [← map_frobenius_expand, map_expand, ← coe_mapRingHom, hg, hf']

end Polynomial
