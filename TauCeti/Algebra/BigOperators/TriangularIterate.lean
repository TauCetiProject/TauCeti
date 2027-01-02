/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Iterating a triangular map

For `T (x, y) = (K x, L y + J x)`, the iterates of `T` have first component
`K^[n + 1] x` and second component `L^[n + 1] y` plus the sum of contributions
`L^[i] (J (K^[j] x))` over `i + j = n`. Only `L` is assumed additive.
-/

public section

/-- The `(n + 1)`-st iterate of `(x, y) ↦ (K x, L y + J x)` has first component
`K^[n + 1] x` and second component `L^[n + 1] y + ∑ L^[i] (J (K^[j] x))` over
`i + j = n`. Only `L` is assumed additive. -/
theorem Function.iterate_triangular {A B : Type*} [AddCommMonoid B]
    (K : A → A) (L : B →+ B) (J : A → B) (n : ℕ) (x : A) (y : B) :
    let T := fun z : A × B ↦ (K z.1, L z.2 + J z.1)
    T^[n + 1] (x, y) = (K^[n + 1] x, L^[n + 1] y +
      ∑ p ∈ Finset.antidiagonal n, L^[p.1] (J (K^[p.2] x))) := by
  intro T
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [Function.iterate_succ_apply' T, ih, Finset.Nat.sum_antidiagonal_succ]
    simp only [T, Function.iterate_succ_apply', Function.iterate_zero_apply, map_add, map_sum]
    rw [add_assoc, add_comm _ (J _)]
