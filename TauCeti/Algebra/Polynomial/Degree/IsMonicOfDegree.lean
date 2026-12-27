/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Div

import Mathlib.Algebra.Polynomial.Monic
import TauCeti.Algebra.Polynomial.Degree.Comp

/-!
# Monic polynomials of given degree

A ring homomorphism into a nontrivial semiring sends a monic polynomial of degree `n` to a
monic polynomial of degree `n`. If `p ∘ q` is monic of degree `m * n` and `q` is monic of degree
`n ≠ 0`, then `p` is monic of degree `m`. Over a nontrivial ring, `X ^ n - a` is monic of degree
`n` if `n ≠ 0`. Two monic polynomials of degree `n` differ by a polynomial of degree less than
`n`, and so does the remainder of any polynomial on division by a monic polynomial of degree `n`.
If `p` and `q` have degree at most `m` and `deg (p - q) ≤ d`, then `p ^ r - q ^ r` has degree at
most `m * (r - 1) + d`. If both are monic of degree `m`, the coefficient there is `r` times
the coefficient of `p - q` in degree `d`.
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
    p.IsMonicOfDegree m :=
  ⟨Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) (by
    rw [← hpq.natDegree_eq, hq.monic.natDegree_comp, hq.natDegree_eq]),
    (hq.monic.leadingCoeff_comp (hq.natDegree_eq.trans_ne hn) p).symm.trans hpq.leadingCoeff_eq⟩

/-- `X ^ n - a` is monic of degree `n` over a nontrivial ring, for every `n ≠ 0`. -/
theorem isMonicOfDegree_X_pow_sub_C {R : Type*} [Ring R] [Nontrivial R] {n : ℕ} (hn : n ≠ 0)
    (a : R) : (X ^ n - C a : R[X]).IsMonicOfDegree n :=
  (isMonicOfDegree_X_pow R n).sub (by rwa [natDegree_C, Nat.pos_iff_ne_zero])

/-- Two monic polynomials of degree `n` differ by a polynomial of degree less than `n`. Unlike
`Polynomial.IsMonicOfDegree.natDegree_sub_lt`, this also holds for `n = 0`. -/
theorem IsMonicOfDegree.degree_sub_lt {R : Type*} [Ring R] {p q : R[X]} {n : ℕ}
    (hp : p.IsMonicOfDegree n) (hq : q.IsMonicOfDegree n) : (p - q).degree < n :=
  (degree_lt_iff_coeff_zero _ _).mpr fun _ hm ↦ by rw [coeff_sub, hp.coeff_eq hq hm, sub_self]

private theorem pow_succ_sub_pow_succ {R : Type*} [Ring R] (p q : R[X]) (s : ℕ) :
    p ^ (s + 1) - q ^ (s + 1) = p ^ s * (p - q) + (p ^ s - q ^ s) * q := by
  rw [mul_sub, sub_mul, pow_succ, pow_succ q, sub_add_sub_cancel]

/-- If `p` and `q` have degree at most `m` and `deg (p - q) ≤ d`, then `p ^ r - q ^ r` has
degree at most `m * (r - 1) + d`. -/
theorem natDegree_pow_sub_pow_le {R : Type*} [Ring R] {p q : R[X]} {m d : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m) (hd : (p - q).natDegree ≤ d) (r : ℕ) :
    (p ^ r - q ^ r).natDegree ≤ m * (r - 1) + d := by
  rcases r with _ | s
  · simp
  rw [Nat.add_sub_cancel]
  induction s with
  | zero => simpa using hd
  | succ s ih =>
    rw [pow_succ_sub_pow_succ]
    apply natDegree_add_le_of_degree_le
    · rw [mul_comm m]
      exact natDegree_mul_le_of_le (natDegree_pow_le_of_le _ hp) hd
    · rw [mul_add, mul_one, add_right_comm]
      exact natDegree_mul_le_of_le ih hq

/-- Let `p` and `q` be monic of degree `m` with `deg (p - q) ≤ d`. Then the coefficient of
`p ^ r - q ^ r` in degree `m * (r - 1) + d` is `r` times the coefficient of `p - q` in degree
`d`. -/
theorem IsMonicOfDegree.coeff_pow_sub_pow {R : Type*} [Ring R] {p q : R[X]} {m d : ℕ}
    (hp : p.IsMonicOfDegree m) (hq : q.IsMonicOfDegree m) (hd : (p - q).natDegree ≤ d) (r : ℕ) :
    (p ^ r - q ^ r).coeff (m * (r - 1) + d) = r * (p - q).coeff d := by
  rcases r with _ | s
  · simp
  rw [Nat.add_sub_cancel, Nat.cast_add_one]
  induction s with
  | zero => simp
  | succ s ih =>
    have hdeg := natDegree_pow_sub_pow_le hp.natDegree_eq.le hq.natDegree_eq.le hd (s + 1)
    rw [Nat.add_sub_cancel] at hdeg
    have h1 := (hp.pow (s + 1)).natDegree_eq.le
    have hc1 : (p ^ (s + 1)).coeff (m * (s + 1)) = 1 := by
      rw [← (hp.pow (s + 1)).natDegree_eq]
      exact (hp.pow (s + 1)).monic.coeff_natDegree
    have hc2 : q.coeff m = 1 := by
      rw [← hq.natDegree_eq]
      exact hq.monic.coeff_natDegree
    have he : m * (s + 1) + d = m * s + d + m := by ring
    rw [pow_succ_sub_pow_succ, coeff_add, coeff_mul_add_eq_of_natDegree_le h1 hd, hc1, he,
      coeff_mul_add_eq_of_natDegree_le hdeg hq.natDegree_eq.le, ih, hc2]
    rw [one_mul, mul_one, Nat.cast_add_one, add_one_mul (↑s + 1 : R), add_comm]

/-- Two monic polynomials of degree `m` coincide if their `r`-th powers agree in all degrees
at least `m * (r - 1)` and `r` is not a zero divisor. -/
theorem IsMonicOfDegree.eq_of_degree_pow_sub_pow_lt {R : Type*} [Ring R] {p q : R[X]} {r m : ℕ}
    (hp : p.IsMonicOfDegree m) (hq : q.IsMonicOfDegree m) (hr : (r : R) ∈ nonZeroDivisors R)
    (hlt : (p ^ r - q ^ r).degree < ↑(m * (r - 1))) : p = q := by
  have hcoeff := hp.coeff_pow_sub_pow hq le_rfl r
  rw [(degree_lt_iff_coeff_zero _ _).1 hlt _ (Nat.le_add_right _ _), coeff_natDegree,
    (Nat.cast_commute r _).eq] at hcoeff
  exact sub_eq_zero.1 (leadingCoeff_eq_zero.1
    ((mul_right_mem_nonZeroDivisors_eq_zero_iff hr).1 hcoeff.symm))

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
