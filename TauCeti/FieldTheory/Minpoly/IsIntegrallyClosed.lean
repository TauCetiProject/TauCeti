/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Minpoly.TorsionFree
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Simple roots and the derivative of the minimal polynomial

Over an integrally closed domain, a simple root of a polynomial is a simple root of its minimal
polynomial, in the sense that the value of the derivative is a unit.

## Main results

* `minpoly.isUnit_aeval_derivative_of_aeval_eq_zero`: if an integral element is a
  root of a polynomial whose derivative is a unit there, the derivative of its minimal polynomial
  is a unit there as well.
-/

public section

open Polynomial

namespace minpoly

/-- Over an integrally closed domain, if an integral element `η` in a torsion-free algebra is a
root of a polynomial `f` and `f′(η)` is a unit, then the derivative of the minimal polynomial of
`η` is a unit at `η`. -/
theorem isUnit_aeval_derivative_of_aeval_eq_zero {R S : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [Algebra R S] [Module.IsTorsionFree R S]
    {η : S} (hη : IsIntegral R η) {f : R[X]} (h0 : Polynomial.aeval η f = 0)
    (hd : IsUnit (Polynomial.aeval η (derivative f))) :
    IsUnit (Polynomial.aeval η (derivative (minpoly R η))) := by
  obtain ⟨q, hq⟩ := (TauCeti.minpoly.isIntegrallyClosed_dvd_iff_of_isTorsionFree hη).mpr h0
  rw [hq, derivative_mul] at hd
  simp only [map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at hd
  exact isUnit_of_mul_isUnit_left hd

end minpoly
