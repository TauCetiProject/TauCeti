/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordered products of monomials

Products of additive monoid algebra monomials add their exponents and multiply their
coefficients in list order, without requiring the coefficients to commute.
-/

public section

namespace AddMonoidAlgebra

/-- An ordered product of monomials adds exponents and multiplies coefficients in order. -/
theorem list_prod_ofFn_single {B M : Type*} [Semiring B] [AddCommMonoid M] {n : ℕ}
    (g : Fin n → M) (c : Fin n → B) :
    (List.ofFn fun t ↦ single (g t) (c t)).prod =
      single (∑ t, g t) (List.ofFn c).prod := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, single_mul_single,
      Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons]

end AddMonoidAlgebra

