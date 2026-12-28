/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Eval.Degree
-- Proof-only: the monic polynomials `X ^ n`, and the Chaundy–Bullard identity.
import Mathlib.Algebra.Polynomial.Monic
import TauCeti.Data.Nat.Choose.Sum

/-!
# The Daubechies polynomial

The polynomial `P_N = ∑_{k < N} C(N - 1 + k, k) Xᵏ` is the truncation at degree `N` of the series
of `(1 - X)⁻ᴺ`. It is the solution of least degree of Bezout's equation
`(1 - X)ᴺ P + Xᴺ P(1 - X) = 1`, and the only one of degree less than `N`.

This is the polynomial behind Daubechies' compactly supported wavelets: with `y = sin² (ω / 2)`, the
squared modulus of the symbol of a Daubechies mask of order `N` is a multiple of
`(1 - y)ᴺ P_N(y)`, and Bezout's equation is the orthogonality of the mask.

## Main definitions

* `TauCeti.daubechiesPolynomial R N`: the polynomial `P_N` over the semiring `R`.

## Main statements

* `TauCeti.one_sub_X_pow_mul_daubechiesPolynomial_add`: Bezout's equation for `P_N`, `N ≥ 1`.
* `TauCeti.eq_daubechiesPolynomial_of_one_sub_X_pow_mul_add_eq_one`: a solution of degree less
  than `N` is `P_N`.
* `TauCeti.one_le_eval_daubechiesPolynomial`: `1 ≤ P_N(x)` for `x ≥ 0` and `N ≥ 1`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, §2.10.
* I. Daubechies, *Orthonormal bases of compactly supported wavelets*, Comm. Pure Appl. Math. 41
  (1988), 909–996.
-/

public section

open Polynomial

namespace TauCeti

section Semiring

variable (R : Type*) [Semiring R] (N : ℕ)

/-- The Daubechies polynomial `P_N = ∑_{k < N} C(N + k - 1, k) Xᵏ`. -/
noncomputable def daubechiesPolynomial : R[X] :=
  ∑ k ∈ Finset.range N, C ((N + k - 1).choose k : R) * X ^ k

theorem daubechiesPolynomial_def :
    daubechiesPolynomial R N = ∑ k ∈ Finset.range N, C ((N + k - 1).choose k : R) * X ^ k := (rfl)

@[simp]
theorem daubechiesPolynomial_zero : daubechiesPolynomial R 0 = 0 := by
  simp [daubechiesPolynomial_def]

@[simp]
theorem daubechiesPolynomial_one : daubechiesPolynomial R 1 = 1 := by
  simp [daubechiesPolynomial_def]

@[simp]
theorem coeff_daubechiesPolynomial (k : ℕ) :
    (daubechiesPolynomial R N).coeff k = if k < N then ((N + k - 1).choose k : R) else 0 := by
  simp [daubechiesPolynomial_def, coeff_X_pow]

/-- The Daubechies polynomial is compatible with base change. -/
@[simp]
theorem map_daubechiesPolynomial {S : Type*} [Semiring S] (f : R →+* S) (N : ℕ) :
    (daubechiesPolynomial R N).map f = daubechiesPolynomial S N := by
  ext k
  simp [apply_ite f]

/-- The Daubechies polynomial `P_N` has degree less than `N`. -/
theorem degree_daubechiesPolynomial_lt : (daubechiesPolynomial R N).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_daubechiesPolynomial, ite_eq_right (by omega)]

variable {R N}

/-- The value of the Daubechies polynomial. -/
theorem eval_daubechiesPolynomial (x : R) :
    (daubechiesPolynomial R N).eval x =
      ∑ k ∈ Finset.range N, ((N + k - 1).choose k : R) * x ^ k := by
  simp [daubechiesPolynomial_def, eval_finsetSum]

/-- `P_N(0) = 1` for `N ≥ 1`. -/
theorem eval_zero_daubechiesPolynomial (hN : 0 < N) : (daubechiesPolynomial R N).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_daubechiesPolynomial, ite_eq_left hN]
  simp

/-- The Daubechies polynomial of order `N ≥ 1` is at least `1` at nonnegative points. -/
theorem one_le_eval_daubechiesPolynomial [PartialOrder R] [IsOrderedRing R] (hN : 0 < N) {x : R}
    (hx : 0 ≤ x) : 1 ≤ (daubechiesPolynomial R N).eval x := by
  rw [eval_daubechiesPolynomial]
  refine le_of_eq_of_le (by simp) (Finset.single_le_sum
    (f := fun k ↦ ((N + k - 1).choose k : R) * x ^ k)
    (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx k)) (Finset.mem_range.2 hN))

end Semiring

variable {R : Type*} [Ring R] {N : ℕ}

/-- **Bezout's equation** `(1 - X)ᴺ P_N + Xᴺ P_N(1 - X) = 1` for the Daubechies polynomial of
order `N ≥ 1`. -/
theorem one_sub_X_pow_mul_daubechiesPolynomial_add (hN : 0 < N) :
    (1 - X) ^ N * daubechiesPolynomial R N + X ^ N * (daubechiesPolynomial R N).comp (1 - X) =
      1 := by
  have h := Finset.pow_mul_sum_range_choose_mul_pow_add_pow_mul_sum_range_choose_mul_pow
    (sub_add_cancel (1 : R[X]) X) (Or.inl hN : 0 < N ∨ 0 < N)
  simpa [daubechiesPolynomial_def, sum_comp] using h

/-- The Daubechies polynomial `P_N` is the only polynomial `P` of degree less than `N` with
`(1 - X)ᴺ P + Xᴺ P(1 - X) = 1`. -/
theorem eq_daubechiesPolynomial_of_one_sub_X_pow_mul_add_eq_one {P : R[X]} (hP : P.degree < N)
    (h : (1 - X) ^ N * P + X ^ N * P.comp (1 - X) = 1) : P = daubechiesPolynomial R N := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using hP
  -- `Xᴺ` divides `(1 - X)ᴺ (P - P_N)`, hence `P - P_N`, which has degree less than `N`
  set D := P - daubechiesPolynomial R N with hD
  obtain ⟨E, hE⟩ : X ^ N ∣ (1 - X) ^ N * D :=
    ⟨(daubechiesPolynomial R N).comp (1 - X) - P.comp (1 - X), by
      rw [hD, mul_sub, mul_sub, sub_eq_sub_iff_add_eq_add, h,
        add_comm, one_sub_X_pow_mul_daubechiesPolynomial_add hN]⟩
  have hdvd : X ^ N ∣ D := by
    set Q := daubechiesPolynomial R N
    have hcomm : Commute ((1 - X) ^ N) Q :=
      ((Commute.one_left Q).sub_left (commute_X Q)).pow_left N
    refine ⟨Q * E + Q.comp (1 - X) * D, ?_⟩
    calc D = ((1 - X) ^ N * Q + X ^ N * Q.comp (1 - X)) * D := by
          rw [one_sub_X_pow_mul_daubechiesPolynomial_add hN, one_mul]
      _ = X ^ N * (Q * E + Q.comp (1 - X) * D) := by
          rw [add_mul, hcomm.eq, mul_assoc, hE, mul_add, ← mul_assoc Q, ← X_pow_mul, mul_assoc,
            mul_assoc]
  nontriviality R
  refine sub_eq_zero.1 (by_contra fun h0 ↦ ?_)
  refine (monic_X_pow N).not_dvd_of_degree_lt h0 ?_ hdvd
  rw [degree_X_pow]
  exact (degree_sub_le _ _).trans_lt (max_lt hP (degree_daubechiesPolynomial_lt R N))

end TauCeti
