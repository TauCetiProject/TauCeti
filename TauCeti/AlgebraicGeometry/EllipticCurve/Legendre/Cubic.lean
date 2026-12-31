/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT

/-!
# The cubic of a scaled Legendre equation

The roots of `y² = x (x - d) (x - d l)` are indexed in the order `0, d, d l`.
The indexed factorization fixes the same order for coordinate changes and for evaluation
in the split cubic algebra.
-/

public section

namespace TauCeti

open Polynomial WeierstrassCurve

variable {R : Type*} [CommRing R]

/-- The cubic of a scaled Legendre equation factors over the coefficient ring. -/
theorem f_scaledLegendre (d l : R) :
    (scaledLegendre d l).toAffine.f = X * (X - C d) * (X - C (d * l)) := by
  simp only [Affine.f, scaledLegendre_a₂, scaledLegendre_a₄, scaledLegendre_a₆, map_neg,
    map_mul, map_add, map_one, map_pow, map_zero, add_zero]
  ring

/-- The cubic factored in the order of the three labelled roots. -/
theorem f_scaledLegendre_eq_prod (d l : R) :
    (scaledLegendre d l).toAffine.f = ∏ j : Fin 3, (X - C (![0, d, d * l] j)) := by
  simp [f_scaledLegendre, Fin.prod_univ_three]

/-- The roots `0, d, d l` are distinct when `d ≠ 0` and `l` is neither `0` nor `1`. -/
theorem scaledLegendre_roots_injective [IsDomain R] {d l : R}
    (hd : d ≠ 0) (hl₀ : l ≠ 0) (hl₁ : l ≠ 1) :
    Function.Injective (![0, d, d * l] : Fin 3 → R) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [mul_ne_zero hd hl₀]

end TauCeti
