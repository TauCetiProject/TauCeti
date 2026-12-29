/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.RingTheory.DeRham.Differential

/-!
# Non-`B`-linearity of the de Rham differential on `R[X]`

For any nontrivial commutative ring `R`, the Kähler differential `D : R[X] → Ω¹_{R[X]/R}` and the
degree-`0` algebraic de Rham differential `d⁰ : Ω⁰_{R[X]/R} → Ω¹_{R[X]/R}` are `R`-linear, but
**not** `R[X]`-linear: `D (X * 1) = D X ≠ 0 = X • D 1`.

## Main results

* `TauCeti.Examples.kaehlerD_X_ne_zero`: `KaehlerDifferential.D R R[X] X ≠ 0` when `R` is
  nontrivial.
* `TauCeti.Examples.not_smul_kaehlerD_polynomial`: `D (X • 1) ≠ X • D 1` in `Ω¹_{R[X]/R}`.
* `TauCeti.Examples.not_smul_deRham_d_zero_polynomial`: `d⁰ (X • 1) ≠ X • d⁰ 1` in `Ω¹_{R[X]/R}`.
-/

public section

open Polynomial
open scoped KaehlerDifferential

namespace TauCeti.Examples

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- On `R[X]` over a nontrivial commutative ring `R`, `dX ≠ 0` in `Ω¹_{R[X]/R}`. -/
theorem kaehlerD_X_ne_zero :
    KaehlerDifferential.D R R[X] (X : R[X]) ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.derivative' (R := R)).liftKaehlerDifferential h
  simp only [Derivation.liftKaehlerDifferential_comp_D, map_zero,
    Polynomial.derivative'_apply, Polynomial.derivative_X] at h1
  exact one_ne_zero h1

/-- The Kähler differential `D : R[X] → Ω¹_{R[X]/R}` is not `R[X]`-linear:
`D (X • 1) ≠ X • D 1`. -/
theorem not_smul_kaehlerD_polynomial :
    KaehlerDifferential.D R R[X] ((X : R[X]) • (1 : R[X])) ≠
      (X : R[X]) • KaehlerDifferential.D R R[X] (1 : R[X]) := by
  rw [smul_eq_mul, mul_one, Derivation.map_one_eq_zero, smul_zero]
  exact kaehlerD_X_ne_zero R

/-- The degree-`0` algebraic de Rham differential `d R R[X] 0` is not `R[X]`-linear:
`d⁰ (X • 1) ≠ X • d⁰ 1`. -/
theorem not_smul_deRham_d_zero_polynomial :
    TauCeti.DeRham.d R R[X] 0
        ((X : R[X]) • ((exteriorPower.zeroEquiv R[X] Ω[R[X]⁄R]).symm 1)) ≠
      (X : R[X]) •
        TauCeti.DeRham.d R R[X] 0 ((exteriorPower.zeroEquiv R[X] Ω[R[X]⁄R]).symm 1) := by
  intro h
  have h1 := congrArg (exteriorPower.oneEquiv R[X] Ω[R[X]⁄R]) h
  rw [← map_smul (exteriorPower.zeroEquiv R[X] Ω[R[X]⁄R]).symm,
    map_smul (exteriorPower.oneEquiv R[X] Ω[R[X]⁄R]),
    TauCeti.DeRham.oneEquiv_d_zeroEquiv_symm, TauCeti.DeRham.oneEquiv_d_zeroEquiv_symm] at h1
  exact not_smul_kaehlerD_polynomial R h1

end TauCeti.Examples
