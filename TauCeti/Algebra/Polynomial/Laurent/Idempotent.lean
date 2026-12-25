/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Idempotent Laurent polynomials

An idempotent of `R[T;T⁻¹]` that vanishes at a unit of `R` is zero. The coefficient ring is an
arbitrary commutative ring. Geometrically, an open and closed subset of the multiplicative group
over `R` is the preimage of a subset of `Spec R`, so it is empty if it does not meet a given
section.

## Main results

* `LaurentPolynomial.eq_zero_of_isIdempotentElem_of_laurentEval_eq_zero`: an idempotent Laurent
  polynomial with a zero in `Rˣ` is zero.

## See also

* `TauCeti.Algebra.Polynomial.Idempotent`: the same for polynomials.
-/

public section

open TauCeti Polynomial

namespace LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- An idempotent Laurent polynomial that vanishes at a unit of `R` is zero. -/
theorem eq_zero_of_isIdempotentElem_of_laurentEval_eq_zero {e : R[T;T⁻¹]}
    (he : IsIdempotentElem e) {u : Rˣ} (h : laurentEval (R := R) u e = 0) : e = 0 := by
  obtain ⟨m, p, hp⟩ := e.exists_T_pow
  have hpow (n : ℕ) : p ^ (n + 1) = p * X ^ (m * n) := by
    apply toLaurent_injective
    rw [map_pow, map_mul, hp, mul_pow, he.pow_succ_eq, toLaurent_X_pow, T_pow, mul_assoc, ← T_add]
    congr 2
    push_cast
    ring
  have hroot : p.IsRoot (u : R) := by
    have := laurentEval_toLaurent (R := R) u p
    rw [hp, map_mul, h, zero_mul] at this
    simpa using this.symm
  have hcop : IsCoprime (X - Polynomial.C (u : R)) X := by
    simpa using isCoprime_X_sub_C_of_isUnit_sub (a := (u : R)) (b := 0) (by simp)
  have hp0 : p = 0 := by
    by_contra h0
    obtain ⟨n, hn⟩ := finiteMultiplicity_X_sub_C (u : R) h0
    refine hn ((hcop.pow (n := m * n)).dvd_of_dvd_mul_right ?_)
    rw [← hpow]
    exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hroot) _
  rw [hp0, map_zero] at hp
  exact (isUnit_T (R := R) m).mul_left_eq_zero.mp hp.symm

end LaurentPolynomial
