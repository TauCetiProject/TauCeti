/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Div

import Mathlib.Algebra.Polynomial.Monic

/-!
# Monic polynomials of given degree

A ring homomorphism into a nontrivial semiring sends a monic polynomial of degree `n` to a
monic polynomial of degree `n`. If `p ∘ q` is monic of degree `m * n` and `q` is monic of degree
`n ≠ 0`, then `p` is monic of degree `m`. Over a nontrivial ring, `X ^ n - a` is monic of degree
`n` if `n ≠ 0`. Two monic polynomials of degree `n` differ by a polynomial of degree less than
`n`, and so does the remainder of any polynomial on division by a monic polynomial of degree `n`.
Multiplying a monic polynomial by `(X - r) ^ n` raises its degree by `n`.
-/

public section

namespace Polynomial

variable {R S : Type*} [Semiring R] [Semiring S] [Nontrivial S]

/-- Mapping the coefficients into a nontrivial semiring preserves being monic of degree `n`. -/
theorem IsMonicOfDegree.map {p : R[X]} {n : ℕ} (hp : p.IsMonicOfDegree n) (f : R →+* S) :
    (p.map f).IsMonicOfDegree n :=
  ⟨(hp.monic.natDegree_map f).trans hp.natDegree_eq, hp.monic.map f⟩

/-- If `p ∘ q` is monic of degree `m * n` and `q` is monic of degree `n ≠ 0`, then `p` is monic
of degree `m`: the converse of `Polynomial.IsMonicOfDegree.comp`. -/
theorem IsMonicOfDegree.of_comp {p q : R[X]} {m n : ℕ} (hn : n ≠ 0)
    (hpq : (p.comp q).IsMonicOfDegree (m * n)) (hq : q.IsMonicOfDegree n) :
    p.IsMonicOfDegree m := by
  rcases subsingleton_or_nontrivial R with h | h
  · simpa [hn] using hpq
  have hp : p ≠ 0 := by
    rintro rfl
    exact hpq.ne_zero zero_comp
  have hdeg : (p.comp q).natDegree = p.natDegree * n := by
    rw [← hq.natDegree_eq]
    exact natDegree_comp_eq_of_mul_ne_zero (by simpa [hq.leadingCoeff_eq] using hp)
  refine ⟨Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) (hdeg.symm.trans hpq.natDegree_eq), ?_⟩
  have hlc := hpq.leadingCoeff_eq
  rwa [leadingCoeff, hdeg, ← hq.natDegree_eq, coeff_comp_degree_mul_degree
    (hq.natDegree_eq.trans_ne hn), hq.leadingCoeff_eq, one_pow, mul_one] at hlc

/-- `X ^ n - a` is monic of degree `n` over a nontrivial ring, for every `n ≠ 0`. -/
theorem isMonicOfDegree_X_pow_sub_C {R : Type*} [Ring R] [Nontrivial R] {n : ℕ} (hn : n ≠ 0)
    (a : R) : (X ^ n - C a : R[X]).IsMonicOfDegree n :=
  (isMonicOfDegree_X_pow R n).sub (by rwa [natDegree_C, Nat.pos_iff_ne_zero])

/-- Two monic polynomials of degree `n` differ by a polynomial of degree less than `n`. Unlike
`Polynomial.IsMonicOfDegree.natDegree_sub_lt`, this also holds for `n = 0`. -/
theorem IsMonicOfDegree.degree_sub_lt {R : Type*} [Ring R] {p q : R[X]} {n : ℕ}
    (hp : p.IsMonicOfDegree n) (hq : q.IsMonicOfDegree n) : (p - q).degree < n :=
  (degree_lt_iff_coeff_zero _ _).mpr fun _ hm ↦ by rw [coeff_sub, hp.coeff_eq hq hm, sub_self]

/-- The remainder on division by a monic polynomial of degree `n` has degree less than `n`. -/
theorem IsMonicOfDegree.degree_modByMonic_lt {R : Type*} [Ring R] {q : R[X]} {n : ℕ}
    (hq : q.IsMonicOfDegree n) (p : R[X]) : (p %ₘ q).degree < n := by
  nontriviality R
  simpa [degree_eq_natDegree hq.ne_zero, hq.natDegree_eq] using
    Polynomial.degree_modByMonic_lt p hq.monic

/-- Multiplying a monic polynomial `g` by `(X - r) ^ n` raises its degree by `n`. -/
theorem Monic.natDegree_X_sub_C_pow_mul {R : Type*} [Ring R] [Nontrivial R] {g : R[X]}
    (hg : g.Monic) (r : R) (n : ℕ) : ((X - C r) ^ n * g).natDegree = g.natDegree + n := by
  rw [((monic_X_sub_C r).pow n).natDegree_mul hg, (monic_X_sub_C r).natDegree_pow,
    natDegree_X_sub_C, mul_one, add_comm]

end Polynomial
