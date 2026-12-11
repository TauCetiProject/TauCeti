/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Central polynomials

A polynomial over a possibly noncommutative algebra is central precisely when all its
coefficients are central. This lets coefficientwise centrality control multiplication
on polynomial modules.
-/

public section

namespace Polynomial

/-- A polynomial is central if and only if each of its coefficients is central. -/
theorem mem_center_iff_coeff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (p : Polynomial A) :
    p ∈ Subalgebra.center R (Polynomial A) ↔
      ∀ m, p.coeff m ∈ Subalgebra.center R A := by
  simp only [Subalgebra.mem_center_iff]
  constructor
  · intro h m a
    simpa only [coeff_C_mul, coeff_mul_C] using
      congrArg (fun q : Polynomial A => q.coeff m) (h (C a))
  · intro h q
    ext m
    rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap, coeff_mul]
    apply Finset.sum_congr rfl
    intro ij _
    exact h ij.1 (q.coeff ij.2)

end Polynomial
