/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Idempotent polynomials and Laurent polynomials

An idempotent of `R[X]` that vanishes at a point of `R` is zero, and so is an idempotent of
`R[T;T⁻¹]` that vanishes at a unit of `R`. The coefficient ring is an arbitrary commutative ring.
Geometrically, an open and closed subset of the affine line, or of the multiplicative group, over
`R` is the preimage of a subset of `Spec R`, so it is empty if it does not meet a given section.

## Main results

* `Polynomial.eq_zero_of_forall_X_pow_dvd`: a polynomial divisible by each power of `X` is zero.
* `Polynomial.eq_zero_of_isIdempotentElem_of_eval_eq_zero`: the case of polynomials.
* `LaurentPolynomial.eq_zero_of_isIdempotentElem_of_laurentEval_eq_zero`: the case of Laurent
  polynomials.
-/

public section

open TauCeti
open scoped Polynomial LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- A polynomial that is divisible by each power of `X` is zero. -/
theorem Polynomial.eq_zero_of_forall_X_pow_dvd {p : R[X]} (h : ∀ n : ℕ, X ^ (n + 1) ∣ p) :
    p = 0 := by
  ext n
  exact X_pow_dvd_iff.mp (h n) n n.lt_succ_self

/-- An idempotent polynomial with a zero in `R` is zero. -/
theorem Polynomial.eq_zero_of_isIdempotentElem_of_eval_eq_zero {p : R[X]} (hp : IsIdempotentElem p)
    {r : R} (h : p.eval r = 0) : p = 0 := by
  refine taylor_injective r ((eq_zero_of_forall_X_pow_dvd fun n ↦ ?_).trans (map_zero _).symm)
  rw [← hp.pow_succ_eq n, taylor_pow]
  exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by rw [taylor_coeff_zero, h])) _

/-- An idempotent Laurent polynomial that vanishes at a unit of `R` is zero. -/
theorem LaurentPolynomial.eq_zero_of_isIdempotentElem_of_laurentEval_eq_zero {e : R[T;T⁻¹]}
    (he : IsIdempotentElem e) {u : Rˣ} (h : laurentEval (R := R) u e = 0) : e = 0 := by
  obtain ⟨m, p, hp⟩ := e.exists_T_pow
  have hpow (n : ℕ) : p ^ (n + 1) = p * Polynomial.X ^ (m * n) := by
    apply Polynomial.toLaurent_injective
    rw [map_pow, map_mul, hp, mul_pow, he.pow_succ_eq, Polynomial.toLaurent_X_pow, T_pow, mul_assoc,
      ← T_add]
    congr 2
    push_cast
    ring
  have h0 : p.eval (u : R) = 0 := by
    have := laurentEval_toLaurent (R := R) u p
    rw [hp, map_mul, h, zero_mul] at this
    simpa using this.symm
  have hcop : IsCoprime (Polynomial.X : R[X]) (Polynomial.X + Polynomial.C (u : R)) :=
    ⟨-Polynomial.C (↑u⁻¹ : R), Polynomial.C (↑u⁻¹ : R), by
      rw [mul_add, ← Polynomial.C_mul, Units.inv_mul, Polynomial.C_1]
      ring⟩
  have hq : Polynomial.taylor (u : R) p = 0 := Polynomial.eq_zero_of_forall_X_pow_dvd fun n ↦ by
    refine (hcop.pow (m := n + 1) (n := m * n)).dvd_of_dvd_mul_right ?_
    have := congrArg (Polynomial.taylor (u : R)) (hpow n)
    rw [Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_pow, Polynomial.taylor_X]
      at this
    rw [← this]
    exact pow_dvd_pow_of_dvd
      (Polynomial.X_dvd_iff.mpr (by rw [Polynomial.taylor_coeff_zero, h0])) _
  have hp0 : p = 0 := Polynomial.taylor_injective _ (hq.trans (map_zero _).symm)
  rw [hp0, map_zero] at hp
  exact (isUnit_T (R := R) m).mul_left_eq_zero.mp hp.symm
