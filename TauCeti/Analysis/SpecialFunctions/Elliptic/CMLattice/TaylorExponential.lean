/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm.FormalExponential
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel

/-!
# The Taylor series of a normalised pointed lattice and the formal exponential

Let `(Λ, t, a₁)` be a normalised pointed lattice (`PeriodPair.IsNormalizedPointed`), with
coordinates `x(z) = ℘(z + t) - ℘(t)` and `y(z) = (℘'(z + t) - a₁ x(z)) / 2`
(`PeriodPair.translatedX`, `PeriodPair.translatedY`), and let `W` be the curve
`y² + a₁xy = x³ + x` (`WeierstrassCurve.orderTwoForm a₁`), with formal group law `Ê` in the
parameter `ξ = -x / y` at the point at infinity and `Ê^y` the same law written in the parameter
`y` at the point `(0, 0)`. Read the Taylor series at `0` through a ring homomorphism
`ι : ℂ →+* R` into a `ℚ`-algebra (for instance `ι = RingHom.id ℂ`). Then:

* the Taylor series of `y` is the formal exponential of `Ê^y`, and so
  `y(z₀ + z₁) = Ê^y(y(z₀), y(z₁))`. This identity determines `Ê^y` uniquely among all bivariate
  formal power series over `R`.
* the formal exponential `ξ̂` of `Ê` satisfies `ξ̂ · (y + a₁ x) = x`: it is the Taylor series of
  `x / (y + a₁ x)`.

## Main results

* `PeriodPair.IsNormalizedPointed.map_taylorSeries_translatedY_eq_exp`: the Taylor series of `y`
  is the exponential of `Ê^y`.
* `PeriodPair.IsNormalizedPointed.subst_X_add_X_map_taylorSeries_translatedY`: the addition law
  `y(z₀ + z₁) = Ê^y(y(z₀), y(z₁))`.
* `PeriodPair.IsNormalizedPointed.subst_X_add_X_map_taylorSeries_translatedY_eq_subst_iff`:
  the addition identity determines its bivariate series uniquely.
* `PeriodPair.IsNormalizedPointed.exp_formalGroup_mul_map_taylorSeries`: `ξ̂ · (y + a₁ x) = x` for
  the exponential `ξ̂` of `Ê`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.1, IV.5 and VI.3.
-/

public section

open PowerSeries TauCeti WeierstrassCurve

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The Taylor series of `y` is the formal exponential of the formal group law in `y`**: for a
normalised pointed lattice `(Λ, t, a₁)` and a ring homomorphism `ι : ℂ →+* R` into a `ℚ`-algebra,
the Taylor series at `0` of `y = L.translatedY t a₁`, with `ι` applied to its coefficients, is the
formal exponential of the formal group law of `y² + ι(a₁)xy = x³ + x` written in the parameter `y`
at `(0, 0)`. -/
theorem map_taylorSeries_translatedY_eq_exp (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* R) :
    (taylorSeries (L.translatedY t a₁) 0).map ι =
      ((orderTwoForm (ι a₁)).formalTranslate (isUnit_orderTwoForm_a₄ _) •
        (orderTwoForm (ι a₁)).formalGroup).exp :=
  (h.isNormalizedCubicParametrization_taylorSeries.map ι).eq_exp

/-- **The addition law of `y`**: for a normalised pointed lattice `(Λ, t, a₁)` and a ring
homomorphism `ι : ℂ →+* R` into a `ℚ`-algebra, the Taylor series `y(z)` at `0` of
`L.translatedY t a₁`, with `ι` applied to its coefficients, satisfies
`y(z₀ + z₁) = Ê^y(y(z₀), y(z₁))`, where `Ê^y` is the formal group law of
`y² + ι(a₁)xy = x³ + x` written in the parameter `y` at `(0, 0)`. -/
theorem subst_X_add_X_map_taylorSeries_translatedY (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* R) :
    ((taylorSeries (L.translatedY t a₁) 0).map ι).subst
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
      MvPowerSeries.subst (fun i ↦ ((taylorSeries (L.translatedY t a₁) 0).map ι).toMvPowerSeries i)
        ((orderTwoForm (ι a₁)).formalTranslate (isUnit_orderTwoForm_a₄ _) •
          (orderTwoForm (ι a₁)).formalGroup).toPowerSeries :=
  (h.isNormalizedCubicParametrization_taylorSeries.map ι).subst_X_add_X

omit [Algebra ℚ R] in
/-- For a normalised pointed lattice and a coefficient map, a bivariate series `G` satisfies the
addition identity for the mapped Taylor series of the translated coordinate `y` exactly when
`G` is the curve's formal group law in the coordinate `y`. -/
theorem subst_X_add_X_map_taylorSeries_translatedY_eq_subst_iff
    (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* R) (G : MvPowerSeries (Fin 2) R) :
    ((taylorSeries (L.translatedY t a₁) 0).map ι).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) =
        MvPowerSeries.subst
          (fun i ↦ ((taylorSeries (L.translatedY t a₁) 0).map ι).toMvPowerSeries i) G ↔
      G = ((orderTwoForm (ι a₁)).formalTranslate (isUnit_orderTwoForm_a₄ _) •
        (orderTwoForm (ι a₁)).formalGroup).toPowerSeries := by
  let : Algebra ℚ R := (ι.comp (algebraMap ℚ ℂ)).toAlgebra
  exact (h.isNormalizedCubicParametrization_taylorSeries.map ι).subst_X_add_X_eq_subst_iff G

/-- **The exponential of `Ê` is the Taylor series of `x / (y + a₁ x)`**: for a normalised pointed
lattice `(Λ, t, a₁)` and a ring homomorphism `ι : ℂ →+* R` into a `ℚ`-algebra, the formal
exponential `ξ̂` of the formal group law of `y² + ι(a₁)xy = x³ + x` (in the parameter `-x / y` at
the point at infinity) satisfies `ξ̂ · (y + ι(a₁) x) = x`, where `x` and `y` are the Taylor series
at `0` of `L.translatedX t` and `L.translatedY t a₁` with `ι` applied to their coefficients. -/
theorem exp_formalGroup_mul_map_taylorSeries (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* R) :
    (orderTwoForm (ι a₁)).formalGroup.exp *
        ((taylorSeries (L.translatedY t a₁) 0).map ι +
          C (ι a₁) * (taylorSeries (L.translatedX t) 0).map ι) =
      (taylorSeries (L.translatedX t) 0).map ι :=
  (h.isNormalizedCubicParametrization_taylorSeries.map ι).exp_formalGroup_mul_add

end PeriodPair.IsNormalizedPointed
