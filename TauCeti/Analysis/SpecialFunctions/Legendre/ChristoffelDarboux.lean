/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.Derivative
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre

/-!
# The Christoffel–Darboux formula for the Legendre polynomials

Bonnet's recurrence `(n + 2) Pₙ₊₂ = (2n + 3) x Pₙ₊₁ − (n + 1) Pₙ` telescopes the weighted sum
`∑_{k ≤ n} (2k + 1) Pₖ(x) Pₖ(y)`: multiplied by `x − y` it is
`(n + 1)(Pₙ₊₁(x) Pₙ(y) − Pₙ(x) Pₙ₊₁(y))` (DLMF 14.18.6 at integer degree).
Evaluation at dual numbers gives the confluent form `y = x`,
`∑_{k ≤ n} (2k + 1) Pₖ(x)² = (n + 1)(Pₙ₊₁′(x) Pₙ(x) − Pₙ′(x) Pₙ₊₁(x))`.

As in `TauCeti.Analysis.SpecialFunctions.Legendre.GeneratingFunction`, `Pₙ(z)` is Mathlib's
shifted Legendre polynomial `P*ₙ = Polynomial.shiftedLegendre n` at `(1 − z)/2`, written out in
the statements; the theorem names use `legP` for it. Both identities are first proved for `P*ₙ`,
the first one evaluated in an arbitrary commutative ring and the confluent one in `ℤ[X]`. For
integer degree the Legendre function `P_n` on `ℂ \ (−∞, 1]` and the Ferrers function on
`(−1, 1)` are both this polynomial, so the complex form covers both.

## Main results

* `TauCeti.shiftedLegendre_christoffelDarboux`: the Christoffel–Darboux formula for `P*ₖ` at
  points `u`, `v` of any commutative ring.
* `TauCeti.shiftedLegendre_christoffelDarboux_confluent`: its confluent form, in `ℤ[X]`.
* `TauCeti.legP_christoffelDarboux`: DLMF 14.18.6 for `Pₖ` over fields where `2 ≠ 0`.
* `TauCeti.legP_christoffelDarboux_confluent`: the confluent form for `Pₖ` over
  nontrivially normed fields where `2 ≠ 0`.

## References

* NIST Digital Library of Mathematical Functions, 14.18.6, <https://dlmf.nist.gov/14.18>.

The induction is adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Legendre/Sums.lean` (`legendre_christoffel_6`), rewritten for Mathlib's
`Polynomial.shiftedLegendre`.
-/

public section

open Polynomial

namespace TauCeti

/-- **The Christoffel–Darboux formula** for the Legendre polynomials (DLMF 14.18.6 at integer
degree): over any field where `2 ≠ 0`,
`(x − y) ∑_{k ≤ n} (2k + 1) Pₖ(x) Pₖ(y) = (n + 1)(Pₙ₊₁(x) Pₙ(y) − Pₙ(x) Pₙ₊₁(y))`, with
`Pₖ(z) = P*ₖ((1 − z)/2)`. -/
theorem legP_christoffelDarboux {K : Type*} [Field K] [NeZero (2 : K)]
    (n : ℕ) (x y : K) :
    (x - y) * ∑ k ∈ Finset.range (n + 1),
        (2 * k + 1 : K) * ((shiftedLegendre k).map (Int.castRingHom K)).eval ((1 - x) / 2) *
          ((shiftedLegendre k).map (Int.castRingHom K)).eval ((1 - y) / 2) =
      (n + 1 : K) *
        (((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - x) / 2) *
            ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - y) / 2) -
          ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - x) / 2) *
            ((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - y) / 2)) := by
  have h := shiftedLegendre_christoffelDarboux n ((1 - x) / 2) ((1 - y) / 2)
  have hprefactor : 2 * ((1 - y) / 2 - (1 - x) / 2) = x - y := by
    field_simp
    ring
  rwa [hprefactor] at h

/-- **The confluent Christoffel–Darboux formula** for the Legendre polynomials (divide DLMF
14.18.6 by `x − y` for `x ≠ y`, then take `y → x`):
`∑_{k ≤ n} (2k + 1) Pₖ(x)² = (n + 1)(Pₙ₊₁′(x) Pₙ(x) − Pₙ′(x) Pₙ₊₁(x))`
over any nontrivially normed field where `2 ≠ 0`, with `Pₖ(z) = P*ₖ((1 − z)/2)`. -/
theorem legP_christoffelDarboux_confluent {K : Type*} [NontriviallyNormedField K] [NeZero (2 : K)]
    (n : ℕ) (x : K) :
    ∑ k ∈ Finset.range (n + 1),
        (2 * k + 1 : K) * ((shiftedLegendre k).map (Int.castRingHom K)).eval ((1 - x) / 2) ^ 2 =
      (n + 1 : K) *
        (deriv (fun z => ((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - z) / 2))
            x * ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - x) / 2) -
          deriv (fun z => ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - z) / 2)) x *
            ((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - x) / 2)) := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom K) ((1 - x) / 2))
    (shiftedLegendre_christoffelDarboux_confluent n)
  simp [Polynomial.wronskian, eval₂_finsetSum, eval₂_pow] at h
  simp only [eval₂_eq_eval_map] at h
  simp only [deriv_legP]
  apply (mul_left_injective₀ (NeZero.ne (2 : K)))
  field_simp
  linear_combination h

end TauCeti
