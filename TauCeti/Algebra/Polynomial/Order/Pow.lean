/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import TauCeti.Algebra.Polynomial.Order
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Order of a polynomial power in prime characteristic

If `f` is a radical nonunit polynomial in characteristic `p`, raising it to a positive power
`b` multiplies its order by the least power of `p` at least `b`. This includes irreducibles
over fields and allows zero order.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., 1997, Theorem 3.8, p. 86.
-/

public section

namespace Polynomial

/-- Raising a radical nonunit polynomial to the power `b > 0` multiplies its order by the
smallest power of the prime characteristic at least `b`. For an irreducible polynomial over a
field, the two polynomial hypotheses follow from `hf.prime.isRadical` and `hf.not_isUnit`. -/
theorem order_pow {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]
    {f : R[X]} (hf : IsRadical f) (hu : ¬IsUnit f) {b : ℕ} (hb : b ≠ 0) :
    (f ^ b).order = f.order * p ^ Nat.clog p b := by
  have hpow (m t : ℕ) : (X ^ (m * p ^ t) - 1 : R[X]) = (X ^ m - 1) ^ p ^ t := by
    rw [sub_pow_char_pow, one_pow, pow_mul]
  apply Nat.dvd_antisymm
  · rw [← dvd_X_pow_sub_one_iff_order_dvd, hpow]
    exact pow_dvd_pow_of_dvd_of_le f.dvd_X_pow_order_sub_one (Nat.le_pow_clog hp.out.one_lt _)
  by_cases ho : (f ^ b).order = 0
  · rw [ho]
    exact dvd_zero _
  -- Separate the prime-to-p part of the exponent.
  obtain ⟨t, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho p hp.out.ne_one
  have hd := (f ^ b).dvd_X_pow_order_sub_one
  rw [he, Nat.mul_comm, hpow] at hd
  have hfm := hf _ _ ((dvd_pow_self f hb).trans hd)
  rw [he, Nat.mul_comm (p ^ t)]
  refine mul_dvd_mul ((dvd_X_pow_sub_one_iff_order_dvd _ _).mp hfm)
    (pow_dvd_pow _ (Nat.clog_le_of_le_pow ?_))
  -- A further copy of f would give a square factor of the separable polynomial X^m - 1.
  by_contra! h
  have hm' : IsUnit (m : R) := by
    have hc := (hp.out.coprime_iff_not_dvd.mpr hm).cast (R := R)
    rwa [CharP.cast_eq_zero R p, isCoprime_zero_left] at hc
  have hs : Squarefree (X ^ m - 1 : R[X]) := by
    simpa using (separable_X_pow_sub_C_unit (1 : Rˣ) hm').squarefree
  have hr : IsRegular (X ^ m - 1 : R[X]) := by
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    simpa using (monic_X_pow_sub_C (1 : R) hm0).isRegular
  obtain ⟨g, hg⟩ := hfm
  rw [hg] at hr
  have hmore := (pow_dvd_pow f (Nat.succ_le_of_lt h)).trans hd
  rw [hg, mul_pow, pow_succ, (hr.of_mul_left.left.pow _).dvd_cancel_left] at hmore
  exact hu (hs f (by rw [hg]; exact mul_dvd_mul_left _ (hf _ _ hmore)))

end Polynomial
