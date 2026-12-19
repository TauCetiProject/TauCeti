/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Separable

/-!
# Minimal polynomial derivatives over fraction fields

For an integral element over an integrally closed domain, evaluation of the minimal polynomial
derivative commutes with passage to a fraction field. Separability then gives nonvanishing.
-/

public section

open Polynomial

namespace minpoly

variable {R B : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Algebra R B] [IsIntegrallyClosed R]
  (K L : Type*) [Field K] [CommRing L] [Nontrivial L]
  [Algebra R K] [IsFractionRing R K] [Algebra R L] [Algebra B L] [Algebra K L]
  [IsScalarTower R K L] [IsScalarTower R B L] {a : B}

/-- Evaluation of the minimal polynomial derivative agrees with evaluation after extending
scalars to the fraction field. -/
theorem aeval_derivative_eq_fractionRing (ha : IsIntegral R a) :
    Polynomial.aeval (algebraMap B L a) (minpoly K (algebraMap B L a)).derivative =
      algebraMap B L (Polynomial.aeval a (minpoly R a).derivative) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions K L ha,
    derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply]

/-- The derivative of the minimal polynomial of an integral element over an integrally closed
domain does not vanish at the element if its image over the fraction field is separable. -/
theorem aeval_derivative_ne_zero_of_isSeparable (ha : IsIntegral R a)
    (hs : IsSeparable K (algebraMap B L a)) : Polynomial.aeval a (minpoly R a).derivative ≠ 0 := by
  have h := hs.aeval_derivative_ne_zero (minpoly.aeval K (algebraMap B L a))
  rw [aeval_derivative_eq_fractionRing K L ha] at h
  exact fun hzero ↦ h (by rw [hzero, map_zero])

end minpoly

end
