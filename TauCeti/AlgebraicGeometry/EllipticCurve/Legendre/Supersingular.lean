/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
-- Proof-only: the coefficient criterion for supersingularity in normal form.
import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular.HasseCoefficient

/-!
# Supersingular Legendre curves over finite fields

Over a finite field `F` of odd characteristic `p`, the Legendre curve `y² = x (x - 1) (x - λ)` is
supersingular exactly when the coefficient of `X ^ (p - 1)` in
`(X (X - 1) (X - λ)) ^ ((p - 1) / 2)` vanishes. This is the normal-form criterion of Silverman
V.4.1(a) for the cubic `X (X - 1) (X - λ)`; the coefficient is the polynomial in `λ` whose roots
are the supersingular Legendre parameters (Silverman V.4.1(b)).

## Main results

* `TauCeti.isSupersingular_legendre_iff`: the Legendre curve `y² = x (x - 1) (x - λ)` is
  supersingular exactly when the coefficient of `X ^ (p - 1)` in
  `(X (X - 1) (X - λ)) ^ ((p - 1) / 2)` vanishes.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.4.1.
-/

public section

open Polynomial WeierstrassCurve

namespace TauCeti

variable {F : Type*} [Field F] [Finite F] {p : ℕ} [CharP F p]

/-- **Supersingular Legendre curves** (the coefficient form of Silverman V.4.1(b), over a finite
field): over a finite field of odd characteristic `p`, the elliptic curve `y² = x (x - 1) (x - λ)`
is supersingular exactly when the coefficient of `X ^ (p - 1)` in
`(X (X - 1) (X - λ)) ^ ((p - 1) / 2)` vanishes. -/
theorem isSupersingular_legendre_iff (l : F) [(legendre l).IsElliptic] (hp : p ≠ 2) :
    (legendre l).IsSupersingular p ↔
      ((X * (X - 1) * (X - C l)) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  -- the cubic of `legendre l` is `X³ - (1 + l) X² + l X = X (X - 1) (X - l)`
  have hf : X ^ 3 + C (legendre l).a₂ * X ^ 2 + C (legendre l).a₄ * X + C (legendre l).a₆ =
      X * (X - 1) * (X - C l) := by
    simp only [legendre_a₂, legendre_a₄, legendre_a₆, map_neg, map_add, map_one, map_zero]
    ring
  rw [isSupersingular_iff_coeff_pow_eq_zero_of_isCharNeTwoNF _ hp, hf]

end TauCeti
