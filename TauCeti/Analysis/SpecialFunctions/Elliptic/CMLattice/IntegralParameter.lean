/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Discriminant
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel

/-!
# The coordinate `x` of a CM lattice is an integral series in `y`

Let `C` be a CM lattice with `d ≡ 7 mod 8` squarefree, and read the Taylor series at `0` of its
translated coordinates `x(z)` and `y(z)` in a ring `R` through `ι : ℂ →+* R`, where `R` is an
ultrametric ring with multiplicative norm such as `ℂ_[p]`. The coefficient `a₁` is integral at
every prime (`PeriodPair.IsCMLattice.norm_map_le_one`), so with `𝒪` the closed unit ball of `R`,
`x(z)` lies in the ring `𝒪⟦y⟧` of series in `y(z)` with coefficients in `𝒪`
(`PowerSeries.substSubring`), `d/dz` maps `𝒪⟦y⟧` into itself, and `x` has reduced order `2`
in `y` (`PowerSeries.reducedOrder`). These are the CM instances of
`PeriodPair.IsNormalizedPointed.taylorSeries_translatedX_mem_substSubring` and
`PeriodPair.IsNormalizedPointed.derivative_mem_substSubring_taylorSeries_translatedY`.

## Main results

* `PeriodPair.IsCMLattice.taylorSeries_translatedX_mem_substSubring_unitClosedBall`: `x` is a
  series in `y` with coefficients of norm at most `1`.
* `PeriodPair.IsCMLattice.derivative_mem_substSubring_unitClosedBall`: so is the derivative of
  every such series.
* `PeriodPair.IsCMLattice.reducedOrder_taylorSeries_translatedX`: reduced along any ring map
  from `𝒪` to a nontrivial ring, `x` has order `2` in `y`.

## References

* The statements follow `New.CMLattice.taylorVia_translatedX_mem_integralSeriesRing` and
  `New.CMLattice.derivative_mem_integralSeriesRing` in
  `grh/src/Lib/CM/FormalGroup/IntegralParameter.lean` of https://github.com/lsernau/grh-lean at
  `72fead1` (Apache 2.0); `PeriodPair.IsCMLattice.reducedOrder_taylorSeries_translatedX` follows
  `New.CMLattice.reducedOrder_translatedX` in `grh/src/Lib/CM/FormalGroup/InseparableDegree.lean`
  there.
-/

public section

open TauCeti

namespace PeriodPair

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ}

/-- **The coordinate `x` of a CM lattice is an integral series in `y`.** Let `C` be a CM lattice
with `d ≡ 7 mod 8` squarefree, and `ι : ℂ →+* R` a ring map to an ultrametric ring with
multiplicative norm. Then the Taylor series at `0` of `L.translatedX t`, with coefficients mapped
by `ι`, is a series in the mapped Taylor series of `L.translatedY t a₁` with coefficients of norm
at most `1`. -/
theorem IsCMLattice.taylorSeries_translatedX_mem_substSubring_unitClosedBall (hd : d % 8 = 7)
    (hsq : Squarefree d) (h : L.IsCMLattice d t a₁) {R : Type*} [SeminormedCommRing R]
    [NormOneClass R] [NormMulClass R] [IsUltrametricDist R] (ι : ℂ →+* R) :
    (taylorSeries (L.translatedX t) 0).map ι ∈
      PowerSeries.substSubring (Subring.unitClosedBall R)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y :=
  h.isNormalizedPointed.taylorSeries_translatedX_mem_substSubring ι
    (Subring.mem_unitClosedBall.2 (h.norm_map_le_one hd hsq ι))

/-- **`d/dz` preserves the integral series in `y` of a CM lattice.** In the setting of
`IsCMLattice.taylorSeries_translatedX_mem_substSubring_unitClosedBall`, the derivative of a series
in the mapped Taylor series of `L.translatedY t a₁` with coefficients of norm at most `1` is again
such a series. -/
theorem IsCMLattice.derivative_mem_substSubring_unitClosedBall (hd : d % 8 = 7)
    (hsq : Squarefree d) (h : L.IsCMLattice d t a₁) {R : Type*} [SeminormedCommRing R]
    [NormOneClass R] [NormMulClass R] [IsUltrametricDist R] (ι : ℂ →+* R) {f : PowerSeries R}
    (hf : f ∈ PowerSeries.substSubring (Subring.unitClosedBall R)
      ((taylorSeries (L.translatedY t a₁) 0).map ι)
      (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
        ι).constantCoeff_y) :
    PowerSeries.derivative f ∈ PowerSeries.substSubring (Subring.unitClosedBall R)
      ((taylorSeries (L.translatedY t a₁) 0).map ι)
      (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
        ι).constantCoeff_y :=
  h.isNormalizedPointed.derivative_mem_substSubring_taylorSeries_translatedY ι
    (Subring.mem_unitClosedBall.2 (h.norm_map_le_one hd hsq ι)) hf

/-- **`x` has reduced order `2` in `y`.** In the setting of
`IsCMLattice.taylorSeries_translatedX_mem_substSubring_unitClosedBall`, reduced along any ring map
`φ` from the closed unit ball of `R` to a nontrivial ring, the mapped Taylor series of
`L.translatedX t` has order `2` as a series in the mapped Taylor series of `L.translatedY t a₁`. -/
theorem IsCMLattice.reducedOrder_taylorSeries_translatedX (hd : d % 8 = 7)
    (hsq : Squarefree d) (h : L.IsCMLattice d t a₁) {R : Type*} [SeminormedCommRing R]
    [NormOneClass R] [NormMulClass R] [IsUltrametricDist R] (ι : ℂ →+* R) {k : Type*}
    [CommRing k] [Nontrivial k] (φ : Subring.unitClosedBall R →+* k) :
    PowerSeries.reducedOrder φ ((taylorSeries (L.translatedY t a₁) 0).map ι)
      ((taylorSeries (L.translatedX t) 0).map ι) = 2 :=
  (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).reducedOrder_x
    (Subring.mem_unitClosedBall.2 (h.norm_map_le_one hd hsq ι)) φ

end PeriodPair
