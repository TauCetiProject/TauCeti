/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.Monic

/-!
# Monic polynomials of given degree

A ring homomorphism into a nontrivial semiring sends a monic polynomial of degree `n` to a
monic polynomial of degree `n`. Over a nontrivial ring, `X ^ n - a` is monic of degree `n` for
every `n ≠ 0`. Two monic polynomials of degree `n` differ by a polynomial of degree less than
`n`, and so does the remainder of any polynomial on division by a monic polynomial of degree `n`.
Multiplying a monic polynomial by `(X - r) ^ n` raises its degree by `n`. The rising factorial of
length `n` of a monic polynomial of degree `m ≠ 0` is monic of degree `m n`. Along a three-term
recurrence `p (j + 2) = q p (j + 1) - p j` with `q` monic of degree `a ≠ 0`, as for the Chebyshev
polynomials, the degree grows by `a` at each step.
-/

public section

namespace Polynomial

variable {R S : Type*} [Semiring R] [Semiring S] [Nontrivial S]

/-- Mapping the coefficients into a nontrivial semiring preserves being monic of degree `n`. -/
theorem IsMonicOfDegree.map {p : R[X]} {n : ℕ} (hp : p.IsMonicOfDegree n) (f : R →+* S) :
    (p.map f).IsMonicOfDegree n :=
  ⟨(hp.monic.natDegree_map f).trans hp.natDegree_eq, hp.monic.map f⟩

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

/-- If `p` is monic of degree `m ≠ 0`, then its rising factorial `p (p + 1) ⋯ (p + n - 1)` is monic
of degree `m n`. -/
theorem IsMonicOfDegree.ascPochhammer_eval {p : R[X]} {m : ℕ} (hp : p.IsMonicOfDegree m)
    (hm : m ≠ 0) (n : ℕ) : ((ascPochhammer R[X] n).eval p).IsMonicOfDegree (m * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, mul_add_one]
    exact ih.mul (hp.add_right (by simpa using Nat.pos_of_ne_zero hm))

/-- Along a three-term recurrence `p (j + 2) = q p (j + 1) - p j` with `q` monic of degree `a ≠ 0`,
the degree grows by `a` at each step: if `p 1` is monic of degree `n` and `p 0` has degree less
than `n + a`, then `p (j + 1)` is monic of degree `n + j a`. -/
theorem isMonicOfDegree_add_one_of_eq_mul_sub {R : Type*} [Ring R] {q : R[X]} {p : ℕ → R[X]}
    {a n : ℕ} (ha : a ≠ 0) (hq : q.IsMonicOfDegree a) (hp : ∀ j, p (j + 2) = q * p (j + 1) - p j)
    (h₁ : (p 1).IsMonicOfDegree n) (h₀ : (p 0).natDegree < n + a) (j : ℕ) :
    (p (j + 1)).IsMonicOfDegree (n + j * a) := by
  suffices ∀ j, (p (j + 1)).IsMonicOfDegree (n + j * a) ∧ (p j).natDegree < n + (j + 1) * a from
    (this j).1
  intro j
  induction j with
  | zero => simpa using ⟨h₁, h₀⟩
  | succ j ih =>
    refine ⟨?_, by rw [ih.1.natDegree_eq]; nlinarith [Nat.pos_of_ne_zero ha]⟩
    rw [hp, show n + (j + 1) * a = a + (n + j * a) by ring]
    exact (hq.mul ih.1).sub (by linarith [ih.2])

end Polynomial
