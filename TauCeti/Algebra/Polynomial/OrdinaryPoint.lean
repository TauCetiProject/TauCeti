/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

/-!
# Roots of a polynomial solution of a second-order differential equation

Let `f` be a nonzero polynomial with `a f'' + b f' + c f = 0` for polynomials `a`, `b`, `c`. A
point `x` with `a(x) ≠ 0` is an ordinary point of the equation, and there a solution is
determined by `f(x)` and `f'(x)`. So `f` and `f'` have no common root at an ordinary point.

In positive characteristic `p` this needs a bound on the degree: `f = X ^ p` satisfies `f'' = 0`,
and has a multiple root at the ordinary point `0`. It is enough that `(deg f)!` is nonzero.

* `TauCeti.eval_derivative_ne_zero_of_secondOrder`: the roots of `f` at ordinary points are simple.
-/

public section

open Polynomial
open scoped Nat

namespace TauCeti

/-- **Roots at ordinary points are simple.** Let `f` be a nonzero polynomial solution of
`a f'' + b f' + c f = 0`, with `(deg f)! ≠ 0` in the coefficient ring. At a root `x` of `f` where
the leading coefficient `a` of the equation does not vanish, the derivative of `f` does not vanish.
-/
theorem eval_derivative_ne_zero_of_secondOrder {R : Type*} [CommRing R] [IsDomain R]
    {a b c f : R[X]} (hode : a * derivative (derivative f) + b * derivative f + c * f = 0)
    (hf : f ≠ 0) (hdeg : (f.natDegree ! : R) ≠ 0) {x : R} (ha : a.eval x ≠ 0)
    (hx : f.eval x = 0) : (derivative f).eval x ≠ 0 := by
  intro hx'
  -- Write `f = (X - x) ^ (k + 2) * g` with `g(x) ≠ 0`.
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le'
    ((one_lt_rootMultiplicity_iff_isRoot hf).mpr ⟨hx, hx'⟩)
  obtain ⟨g, hg, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf x
  rw [Nat.succ_eq_add_one, one_add_one_eq_two] at hk
  rw [hk] at hg
  rw [dvd_iff_isRoot, IsRoot.def] at hndvd
  -- The lowest-order term of the equation at `x` is `(k + 2) (k + 1) a(x) g(x)`.
  have hlow : a * ((k + 2 : R[X]) * (k + 1 : R[X]) * g +
        2 * (k + 2 : R[X]) * (X - C x) * derivative g +
        (X - C x) ^ 2 * derivative (derivative g)) +
      b * ((k + 2 : R[X]) * (X - C x) * g + (X - C x) ^ 2 * derivative g) +
      c * (X - C x) ^ 2 * g = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero k (X_sub_C_ne_zero x))
    rw [hg] at hode
    simp only [derivative_mul, derivative_X_sub_C_pow, derivative_add, derivative_natCast,
      map_natCast, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl] at hode
    push_cast at hode
    linear_combination hode
  have heval : (k : R) + 2 = 0 ∨ (k : R) + 1 = 0 := by
    simpa [ha, hndvd] using congrArg (eval x) hlow
  -- Both integer factors divide `(deg f)!`.
  have hle : k + 2 ≤ f.natDegree := by
    simpa using natDegree_le_of_dvd (Dvd.intro g hg.symm) hf
  have hne (n : ℕ) (hn : 0 < n) (hn' : n ≤ k + 2) : (n : R) ≠ 0 := fun h ↦
    hdeg (zero_dvd_iff.mp (h ▸ Nat.cast_dvd_cast (Nat.dvd_factorial hn (hn'.trans hle))))
  rcases heval with h | h
  · exact hne (k + 2) (by omega) le_rfl (by exact_mod_cast h)
  · exact hne (k + 1) (by omega) (by omega) (by exact_mod_cast h)

end TauCeti
