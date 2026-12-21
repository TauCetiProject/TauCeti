/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

/-!
# Iterated division by `X`

`Polynomial.divX p` drops the constant coefficient of `p` and lowers the remaining degrees by
one. Its `m`-th iterate `divX^[m] p` drops the `m` lowest coefficients and lowers the remaining
degrees by `m`, so that `(divX^[m] p).coeff n = p.coeff (n + m)`. This file records how the
iterate interacts with sums, scalars, multiplication by powers of `X` and reflection, and the
Horner recursion `divX^[m] p = divX^[m + 1] p * X + C (p.coeff m)`, whose values at a point are
the partial Horner sums of `p`. It also records that the iterates commute with coefficient maps,
that the derivative is the sum of the Horner tails weighted by powers of `X`,
and that `y * (divX p)(y) = p(y) - p(0)`, in particular for powers `p ^ a`, for which also
`X * divX (p ^ a) = p ^ a - p(0) ^ a`. Since `p = X * divX p + C (p.coeff 0)`, every polynomial `p`
acts on an element `y` of an `R[X]`-module killed by `X` as its constant term `C (p.coeff 0)`,
and in particular `p` and `C (p.coeff 0)` agree in `R[X] ⧸ (X)`.

In terms of Laurent polynomials, `divX^[m] (Xᵐ * p)` is `p`, while the reflection
`reflect m q = Xᵐ q(X⁻¹)` of a polynomial `q` of degree at most `m` keeps only its constant
term `q(0)` under `divX^[m]`. These identities split a Laurent polynomial, written with
denominator `Xᵐ`, into its parts of positive and of nonpositive degree.
-/

public section

namespace Polynomial

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- If `p` has natural degree at most `k`, dropping its constant term and dividing by `X`
gives a polynomial of degree strictly less than `k`, even when `k = 0`. -/
theorem degree_divX_lt_of_natDegree_le {p : R[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    p.divX.degree < k := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_divX]
  exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt (Nat.lt_succ_of_le hm))

/-- The `m`-th iterate of `divX` lowers the indices of the coefficients by `m`. -/
@[simp]
theorem coeff_iterate_divX (m : ℕ) (p : R[X]) (n : ℕ) :
    (divX^[m] p).coeff n = p.coeff (n + m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', coeff_divX, ih, add_right_comm, add_assoc]

/-- The `m`-th iterate of `divX` lowers the natural degree by at least `m`, with
truncated subtraction for polynomials of degree less than `m`. -/
theorem natDegree_iterate_divX_le (m : ℕ) (p : R[X]) :
    (divX^[m] p).natDegree ≤ p.natDegree - m := by
  apply natDegree_le_iff_coeff_eq_zero.2
  intro n hn
  rw [coeff_iterate_divX]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The iterates of `divX` are additive. -/
@[simp]
theorem iterate_divX_add (m : ℕ) (p q : R[X]) :
    divX^[m] (p + q) = divX^[m] p + divX^[m] q := by
  ext n
  simp

/-- The iterates of `divX` commute with scalar multiplication. -/
@[simp]
theorem iterate_divX_smul {S : Type*} [SMulZeroClass S R] (m : ℕ) (s : S) (p : R[X]) :
    divX^[m] (s • p) = s • divX^[m] p := by
  ext n
  simp

/-- After multiplication by `Xⁿ`, the `m`-th iterate of `divX` lowers the degrees by `m - n`, or
raises them by `n - m`. -/
theorem iterate_divX_X_pow_mul (m n : ℕ) (p : R[X]) :
    divX^[m] (X ^ n * p) = if m ≤ n then X ^ (n - m) * p else divX^[m - n] p := by
  ext k
  split_ifs with h
  · rw [coeff_iterate_divX, coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs <;> grind
  · rw [coeff_iterate_divX, coeff_iterate_divX, coeff_X_pow_mul']
    split_ifs <;> grind

/-- The `m`-th iterate of `divX` kills exactly the polynomials of degree less than `m`. -/
theorem iterate_divX_eq_zero_iff {m : ℕ} {p : R[X]} : divX^[m] p = 0 ↔ p.degree < m := by
  rw [degree_lt_iff_coeff_zero]
  refine ⟨fun h N hN ↦ ?_, fun h ↦ ?_⟩
  · rw [← Nat.sub_add_cancel hN, ← coeff_iterate_divX, h, coeff_zero]
  · ext n
    rw [coeff_iterate_divX, coeff_zero, h _ (by omega)]

/-- The `m`-th iterate of `divX` of `p` is the constant polynomial with value the coefficient
of `Xᵐ` exactly when `p` has degree at most `m`. -/
theorem iterate_divX_eq_C_iff {m : ℕ} {p : R[X]} :
    divX^[m] p = C (p.coeff m) ↔ p.natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  refine ⟨fun h N hN ↦ ?_, fun h ↦ ?_⟩
  · rw [← Nat.sub_add_cancel hN.le, ← coeff_iterate_divX, h, coeff_C_of_ne_zero (by omega)]
  · ext n
    rw [coeff_iterate_divX, coeff_C]
    split_ifs with hn
    · rw [hn, zero_add]
    · exact h _ (by omega)

/-- One Horner step for the iterates of `divX`: the `m`-th iterate is recovered from the next
one and the coefficient of `Xᵐ`. -/
theorem iterate_divX_succ_mul_X_add_C (m : ℕ) (p : R[X]) :
    divX^[m + 1] p * X + C (p.coeff m) = divX^[m] p := by
  have h := divX_mul_X_add (divX^[m] p)
  rwa [coeff_iterate_divX, zero_add, ← Function.iterate_succ_apply' divX] at h

/-- The `m`-th iterate of `divX` keeps only the constant coefficient of a polynomial of degree at
most `m` from its reflection `Xᵐ q(X⁻¹)`. -/
theorem iterate_divX_reflect {m : ℕ} {q : R[X]} (hq : q.natDegree ≤ m) :
    divX^[m] (reflect m q) = C (q.coeff 0) := by
  rw [iterate_divX_eq_C_iff.2 (natDegree_reflect_le.trans (max_le le_rfl hq)), coeff_reflect,
    revAt_le le_rfl, tsub_self]

/-- The iterates of `divX` commute with coefficient maps. -/
@[simp]
theorem iterate_divX_map {S : Type*} [Semiring S] (m : ℕ) (p : R[X]) (f : R →+* S) :
    divX^[m] (p.map f) = (divX^[m] p).map f := by
  ext n
  simp

/-- `divX` commutes with coefficient maps. -/
@[simp]
theorem divX_map {S : Type*} [Semiring S] (p : R[X]) (f : R →+* S) :
    divX (p.map f) = (divX p).map f :=
  iterate_divX_map 1 p f

/-- The formal derivative is the sum of all Horner tails, weighted by the
corresponding powers of `X`. The bound may exceed the degree, since later tails vanish. -/
theorem derivative_eq_sum_X_pow_mul_iterate_divX (p : R[X]) (n : ℕ)
    (hn : p.natDegree ≤ n) :
    derivative p = ∑ i ∈ Finset.range n, X ^ i * divX^[i + 1] p := by
  induction n generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)]
    simp
  | succ n ih =>
    have hd : p.divX.natDegree ≤ n := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    have hp : derivative p = p.divX + X * derivative p.divX := by
      conv_lhs => rw [← X_mul_divX_add p]
      rw [derivative_add, derivative_mul, derivative_X, derivative_C, one_mul, add_zero]
    rw [hp, ih p.divX hd, Finset.mul_sum, Finset.sum_range_succ']
    simp only [pow_zero, one_mul]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [← mul_assoc, ← pow_succ', Function.iterate_succ_apply]

/-- On an element `y` of an `R[X]`-module killed by `X`, every polynomial `p` acts through its
constant term: `p • y = C (p.coeff 0) • y`. -/
theorem smul_eq_C_coeff_zero_smul {M : Type*} [AddCommMonoid M] [Module R[X] M] {y : M}
    (hy : (X : R[X]) • y = 0) (p : R[X]) : p • y = C (p.coeff 0) • y := by
  conv_lhs => rw [← X_mul_divX_add p]
  rw [add_smul, X_mul, mul_smul, hy, smul_zero, zero_add]

end Semiring

/-- For a polynomial normalized by `p(0) = 1`, the correction `-p.divX` satisfies
`1 - (-p.divX) * X = p`. -/
theorem one_sub_neg_divX_mul_X [Ring R] {p : R[X]} (hp : p.eval 0 = 1) :
    1 - (-p.divX) * X = p := by
  simpa [coeff_zero_eq_eval_zero, hp, add_comm] using p.divX_mul_X_add

/-- Dropping the constant coefficient of `p * (X - C r)` commutes with multiplication by
`X - C r` up to the constant term of `p`. -/
theorem divX_mul_X_sub_C [Ring R] (p : R[X]) (r : R) :
    (p * (X - C r)).divX = p.divX * (X - C r) + C (p.coeff 0) := by
  ext k
  simp only [coeff_divX, coeff_mul_X_sub_C, coeff_add]
  cases k with
  | zero =>
    simp only [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, coeff_divX,
      coeff_C_zero, zero_sub]
    exact sub_eq_neg_add _ _
  | succ k => simp only [coeff_mul_X_sub_C, coeff_divX, coeff_C_succ, add_zero]

/-- The iterates of `divX` commute with subtraction. -/
@[simp]
theorem iterate_divX_sub [Ring R] (m : ℕ) (p q : R[X]) :
    divX^[m] (p - q) = divX^[m] p - divX^[m] q := by
  ext n
  simp

/-- Modulo `X`, a polynomial agrees with its constant term. -/
theorem mk_span_X_C_coeff_zero [CommRing R] (p : R[X]) :
    Ideal.Quotient.mk (Ideal.span {(X : R[X])}) (C (p.coeff 0)) =
      Ideal.Quotient.mk (Ideal.span {(X : R[X])}) p :=
  (Ideal.Quotient.eq.2 <|
    Ideal.mem_span_singleton'.2 ⟨divX p, eq_sub_of_add_eq (divX_mul_X_add p)⟩).symm

/-- Multiplying `divX (p ^ a)` by `X` gives `p ^ a - p(0) ^ a`. -/
theorem X_mul_divX_pow [Ring R] (p : R[X]) (a : ℕ) :
    X * divX (p ^ a) = p ^ a - C (p.coeff 0 ^ a) := by
  rw [eq_sub_iff_add_eq, ← constantCoeff_apply, ← map_pow, constantCoeff_apply, X_mul_divX_add]

section Eval₂

variable [Semiring R] {S : Type*} [CommRing S]

/-- Multiplying the value of `divX p` at `y` by `y` recovers the value of `p` at `y` without its
constant term. -/
theorem mul_eval₂_divX (f : R →+* S) (p : R[X]) (y : S) :
    y * (divX p).eval₂ f y = p.eval₂ f y - f (p.coeff 0) := by
  rw [eq_sub_iff_add_eq, mul_comm, ← eval₂_mul_X, ← eval₂_C f y, ← eval₂_add, divX_mul_X_add]

/-- Multiplying the value of `divX (p ^ a)` at `y` by `y` gives `p(y) ^ a - p(0) ^ a`. -/
theorem mul_eval₂_divX_pow (f : R →+* S) (p : R[X]) (a : ℕ) (y : S) :
    y * (divX (p ^ a)).eval₂ f y = p.eval₂ f y ^ a - f (p.coeff 0) ^ a := by
  rw [mul_eval₂_divX, eval₂_pow, ← map_pow, ← constantCoeff_apply, map_pow, constantCoeff_apply]

end Eval₂

end Polynomial
