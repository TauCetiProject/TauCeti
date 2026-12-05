/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The Christoffel–Darboux formula for the Legendre polynomials

Bonnet's recurrence `(n + 2) Pₙ₊₂ = (2n + 3) x Pₙ₊₁ − (n + 1) Pₙ` telescopes the weighted sum
`∑_{k ≤ n} (2k + 1) Pₖ(x) Pₖ(y)`: multiplied by `x − y` it is
`(n + 1)(Pₙ₊₁(x) Pₙ(y) − Pₙ(x) Pₙ₊₁(y))` (DLMF 14.18.6 at integer degree). The same induction,
applied to the derivative of the recurrence, gives the confluent form `y = x`,
`∑_{k ≤ n} (2k + 1) Pₖ(x)² = (n + 1)(Pₙ₊₁′(x) Pₙ(x) − Pₙ′(x) Pₙ₊₁(x))`.

As in `TauCeti.Analysis.SpecialFunctions.Legendre.GeneratingFunction`, `Pₙ(z)` is Mathlib's
shifted Legendre polynomial `P*ₙ = Polynomial.shiftedLegendre n` at `(1 − z)/2`, written out in
the statements; the theorem names use `legP` for it. Both identities are first proved for `P*ₙ`,
the first one evaluated in an arbitrary commutative ring and the confluent one in `ℤ[X]`. For
integer degree the Legendre function `P_n` on `ℂ \ (−∞, 1]` and the Ferrers function on
`(−1, 1)` are both this polynomial, so the complex form covers both.

## Main results

* `Polynomial.shiftedLegendre_christoffelDarboux`: the Christoffel–Darboux formula for `P*ₖ` at
  points `u`, `v` of any commutative ring.
* `Polynomial.shiftedLegendre_christoffelDarboux_confluent`: its confluent form, in `ℤ[X]`.
* `Complex.hasDerivAt_legP`: the derivative of `z ↦ Pₙ(z)` is `−P*ₙ′((1 − z)/2) / 2`.
* `Complex.legP_christoffelDarboux`: DLMF 14.18.6 for `Pₖ` at all complex `x`, `y`.
* `Complex.legP_christoffelDarboux_confluent`: the confluent form for `Pₖ` at every complex `x`.

## References

* NIST Digital Library of Mathematical Functions, 14.18.6, <https://dlmf.nist.gov/14.18>.

The induction is adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Legendre/Sums.lean` (`legendre_christoffel_6`), rewritten for Mathlib's
`Polynomial.shiftedLegendre`.
-/

public section

open Polynomial

namespace Polynomial

/-- **The Christoffel–Darboux formula** for the shifted Legendre polynomials, evaluated in any
commutative ring: with `P*ₖ` Mathlib's `shiftedLegendre k`,
`2 (v − u) ∑_{k ≤ n} (2k + 1) P*ₖ(u) P*ₖ(v) = (n + 1)(P*ₙ₊₁(u) P*ₙ(v) − P*ₙ(u) P*ₙ₊₁(v))`. -/
theorem shiftedLegendre_christoffelDarboux {R : Type*} [CommRing R] (n : ℕ) (u v : R) :
    2 * (v - u) * ∑ k ∈ Finset.range (n + 1),
        (2 * k + 1 : R) * ((shiftedLegendre k).map (Int.castRingHom R)).eval u *
          ((shiftedLegendre k).map (Int.castRingHom R)).eval v =
      (n + 1 : R) * (((shiftedLegendre (n + 1)).map (Int.castRingHom R)).eval u *
          ((shiftedLegendre n).map (Int.castRingHom R)).eval v -
        ((shiftedLegendre n).map (Int.castRingHom R)).eval u *
          ((shiftedLegendre (n + 1)).map (Int.castRingHom R)).eval v) := by
  have bonnet (k : ℕ) (w : R) :
      ((k : R) + 2) * ((shiftedLegendre (k + 2)).map (Int.castRingHom R)).eval w =
        (2 * k + 3) * (1 - 2 * w) * ((shiftedLegendre (k + 1)).map (Int.castRingHom R)).eval w -
          ((k : R) + 1) * ((shiftedLegendre k).map (Int.castRingHom R)).eval w := by
    have h := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom R)).eval w)
      (shiftedLegendre_succ_succ k)
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_natCast,
      Polynomial.map_ofNat, Polynomial.map_one, Polynomial.map_X, eval_sub, eval_mul, eval_add,
      eval_natCast, eval_ofNat, eval_one, eval_X] at h
    exact h
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero,
      shiftedLegendre_zero, Polynomial.map_one, eval_one, mul_one, shiftedLegendre_one,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, map_X, eval_sub, eval_mul,
      eval_ofNat, eval_X, one_mul]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show n + 1 + 1 = n + 2 from rfl]
    push_cast
    linear_combination ((shiftedLegendre (n + 1)).map (Int.castRingHom R)).eval u * bonnet n v -
      ((shiftedLegendre (n + 1)).map (Int.castRingHom R)).eval v * bonnet n u

/-- **The confluent Christoffel–Darboux formula** for the shifted Legendre polynomials, as an
identity in `ℤ[X]`: `2 ∑_{k ≤ n} (2k + 1) P*ₖ² = (n + 1)(P*ₙ′ P*ₙ₊₁ − P*ₙ₊₁′ P*ₙ)`. -/
theorem shiftedLegendre_christoffelDarboux_confluent (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1), (2 * k + 1 : ℤ[X]) * shiftedLegendre k ^ 2 =
      (n + 1 : ℤ[X]) * (derivative (shiftedLegendre n) * shiftedLegendre (n + 1) -
        derivative (shiftedLegendre (n + 1)) * shiftedLegendre n) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero,
      shiftedLegendre_zero, shiftedLegendre_one, derivative_one, derivative_sub,
      derivative_mul, derivative_X, derivative_ofNat]
    ring
  | succ n ih =>
    have h := shiftedLegendre_succ_succ n
    have hd := congrArg derivative h
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_natCast,
      derivative_ofNat, derivative_one, derivative_X] at hd
    rw [Finset.sum_range_succ, mul_add, ih, show n + 1 + 1 = n + 2 from rfl]
    push_cast
    linear_combination shiftedLegendre (n + 1) * hd - derivative (shiftedLegendre (n + 1)) * h

end Polynomial

namespace Complex

/-- The derivative of the Legendre polynomial `Pₙ(z) = P*ₙ((1 − z)/2)` at the complex argument
`z` is `−P*ₙ′((1 − z)/2) / 2`. -/
theorem hasDerivAt_legP (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - w) / 2))
      (-((derivative (shiftedLegendre n)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) / 2) z := by
  have h := HasDerivAt.comp z (((shiftedLegendre n).map (Int.castRingHom ℂ)).hasDerivAt _)
    (((hasDerivAt_id z).const_sub 1).div_const 2)
  rw [← derivative_map]
  exact h.congr_deriv (by simp only [id]; ring)

/-- **The Christoffel–Darboux formula** for the Legendre polynomials (DLMF 14.18.6 at integer
degree): for every `n` and all complex `x`, `y`,
`(x − y) ∑_{k ≤ n} (2k + 1) Pₖ(x) Pₖ(y) = (n + 1)(Pₙ₊₁(x) Pₙ(y) − Pₙ(x) Pₙ₊₁(y))`, with
`Pₖ(z) = P*ₖ((1 − z)/2)`. -/
theorem legP_christoffelDarboux (n : ℕ) (x y : ℂ) :
    (x - y) * ∑ k ∈ Finset.range (n + 1),
        (2 * k + 1 : ℂ) * ((shiftedLegendre k).map (Int.castRingHom ℂ)).eval ((1 - x) / 2) *
          ((shiftedLegendre k).map (Int.castRingHom ℂ)).eval ((1 - y) / 2) =
      (n + 1 : ℂ) *
        (((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ)).eval ((1 - x) / 2) *
            ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - y) / 2) -
          ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - x) / 2) *
            ((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ)).eval ((1 - y) / 2)) := by
  have h := shiftedLegendre_christoffelDarboux n ((1 - x) / 2) ((1 - y) / 2)
  rwa [show 2 * ((1 - y) / 2 - (1 - x) / 2) = x - y by ring] at h

/-- **The confluent Christoffel–Darboux formula** for the Legendre polynomials (the limit
`y → x` of DLMF 14.18.6): `∑_{k ≤ n} (2k + 1) Pₖ(x)² = (n + 1)(Pₙ₊₁′(x) Pₙ(x) − Pₙ′(x) Pₙ₊₁(x))`
for every complex `x`, with `Pₖ(z) = P*ₖ((1 − z)/2)`. -/
theorem legP_christoffelDarboux_confluent (n : ℕ) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1),
        (2 * k + 1 : ℂ) * ((shiftedLegendre k).map (Int.castRingHom ℂ)).eval ((1 - x) / 2) ^ 2 =
      (n + 1 : ℂ) *
        (deriv (fun z => ((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2))
            x * ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - x) / 2) -
          deriv (fun z => ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)) x *
            ((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ)).eval ((1 - x) / 2)) := by
  have h := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℂ)).eval ((1 - x) / 2))
    (shiftedLegendre_christoffelDarboux_confluent n)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_sum, Polynomial.map_natCast, Polynomial.map_ofNat, Polynomial.map_one,
    eval_mul, eval_sub, eval_add, eval_pow, eval_finsetSum, eval_natCast, eval_ofNat,
    eval_one] at h
  rw [(hasDerivAt_legP (n + 1) x).deriv, (hasDerivAt_legP n x).deriv]
  linear_combination h / 2

end Complex
