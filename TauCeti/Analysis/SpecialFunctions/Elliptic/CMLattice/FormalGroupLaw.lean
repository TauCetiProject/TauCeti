/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Discriminant
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel
public import TauCeti.RingTheory.PowerSeries.Cubic.Addition

/-!
# The coordinates and group law of a CM lattice are integral in `y`

Let `(L, t, a₁)` be a normalised pointed lattice and `y(z)` the Taylor series at `0` of the
translated coordinate `L.translatedY t a₁`, read in a ring `R` through `ι : ℂ →+* R`. If `ι a₁`
lies in a subring `𝒪` of `R`, then `y(z₀ + z₁)` lies in `𝒪⟦y(z₀), y(z₁)⟧`
(`MvPowerSeries.substSubring`): the group law of the curve `y² + a₁xy = x³ + x` is a series in the
parameter `y` with coefficients in `𝒪`. For a CM lattice with `d ≡ 7 mod 8` squarefree, `a₁` is
integral at every prime, so this holds with `𝒪` the closed unit ball of any ultrametric ring with
multiplicative norm, such as `ℂ_[p]`.

In the same setting the coordinate `x(z)` lies in the ring `𝒪⟦y⟧` of series in `y(z)` with
coefficients in `𝒪` (`PowerSeries.substSubring`), and `d/dz` maps `𝒪⟦y⟧` into itself. The
expansions `y = z + O(z²)` and `x = z² + O(z³)` hold for every normalized parametrization
(`TauCeti.IsNormalizedCubicParametrization.coeff_one_y`, `coeff_two_x`).

## Main results

* `PeriodPair.IsNormalizedPointed.subst_add_mem_substSubring_taylorSeries_translatedY`: the
  membership for a subring containing `ι a₁`.
* `PeriodPair.IsCMLattice.subst_add_mem_substSubring_unitClosedBall`: the membership over the
  closed unit ball, for a CM lattice.
* `PeriodPair.IsNormalizedPointed.taylorSeries_translatedX_mem_substSubring` and
  `PeriodPair.IsNormalizedPointed.derivative_mem_substSubring_taylorSeries_translatedY`: `x` is a
  series in `y` over a subring containing `ι a₁`, and so is the derivative of every such series.
* `PeriodPair.IsCMLattice.taylorSeries_translatedX_mem_substSubring_unitClosedBall` and
  `PeriodPair.IsCMLattice.derivative_mem_substSubring_unitClosedBall`: for a CM lattice, `x` is a
  series in `y` with coefficients of norm at most `1`, and so is the derivative of every such
  series.

## References

* Ported from `New.CMLattice.translatedY_add_mem_multiSeriesRing` in
  `src/Lib/CM/Integrality/LogTheta.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), through
  `TauCeti.subst_add_mem_substSubring_of_cubic_series` and
  `PeriodPair.IsNormalizedPointed.isNormalizedCubicParametrization_taylorSeries`.
* The statements for `x` and `d/dz` follow
  `New.CMLattice.taylorVia_translatedX_mem_integralSeriesRing` and
  `New.CMLattice.derivative_mem_integralSeriesRing` in
  `grh/src/Lib/CM/FormalGroup/IntegralParameter.lean` of https://github.com/lsernau/grh-lean at
  `72fead1`, and the expansion of `x` follows `New.CMLattice.coeff_two_taylorVia_translatedX` in
  `grh/src/Lib/CM/Integrality/LogTheta.lean` there (Apache 2.0).
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, IV.1 and IV.2.
-/

public section

open TauCeti

namespace PeriodPair

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ}

/-- **The group law of a normalised pointed lattice is integral in `y`.** Let `y(z)` be the Taylor
series at `0` of `L.translatedY t a₁`, with coefficients mapped to a ring `R` by
`ι : ℂ →+* R`. If `ι a₁` lies in a subring `𝒪` of `R`, then `y(z₀ + z₁)` lies in the
subring `𝒪⟦y(z₀), y(z₁)⟧` of series in `y(z₀)` and `y(z₁)` with coefficients in `𝒪`. -/
theorem IsNormalizedPointed.subst_add_mem_substSubring_taylorSeries_translatedY
    (h : L.IsNormalizedPointed t a₁) {R : Type*} [CommRing R]
    (ι : ℂ →+* R) {𝒪 : Subring R} (ha : ι a₁ ∈ 𝒪) :
    ((taylorSeries (L.translatedY t a₁) 0).map ι).subst
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ∈
      MvPowerSeries.substSubring 𝒪
        (fun i : Fin 2 ↦ ((taylorSeries (L.translatedY t a₁) 0).map ι).subst (MvPowerSeries.X i))
        (PowerSeries.hasSubst_subst_X
          (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y) :=
  -- `R` is a `ℚ`-algebra through `ι`, so it has no additive torsion
  letI : Module ℚ R := (ι.comp (algebraMap ℚ ℂ)).toModule
  have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  let hp := h.isNormalizedCubicParametrization_taylorSeries.map ι
  subst_add_mem_substSubring_of_cubic_series ha hp.constantCoeff_x hp.constantCoeff_y hp.equation
    hp.derivative_y

/-- **The group law of a CM lattice is integral in `y`.** For `d ≡ 7 mod 8` squarefree, a CM
lattice `(L, t, a₁)` and a ring homomorphism `ι` from `ℂ` into an ultrametric ring `R` with
multiplicative norm and `‖1‖ = 1` (such as `ℂ_[p]`), let `y(z)` be the
Taylor series at `0` of `L.translatedY t a₁` with coefficients mapped by `ι`. Then `y(z₀ + z₁)`
is a series in `y(z₀)` and `y(z₁)` with coefficients of norm at most `1`. -/
theorem IsCMLattice.subst_add_mem_substSubring_unitClosedBall (hd : d % 8 = 7)
    (hsq : Squarefree d) (h : L.IsCMLattice d t a₁) {R : Type*} [SeminormedCommRing R]
    [NormOneClass R] [NormMulClass R] [IsUltrametricDist R] (ι : ℂ →+* R) :
    ((taylorSeries (L.translatedY t a₁) 0).map ι).subst
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ∈
      MvPowerSeries.substSubring (Subring.unitClosedBall R)
        (fun i : Fin 2 ↦ ((taylorSeries (L.translatedY t a₁) 0).map ι).subst (MvPowerSeries.X i))
        (PowerSeries.hasSubst_subst_X
          (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
            ι).constantCoeff_y) :=
  h.isNormalizedPointed.subst_add_mem_substSubring_taylorSeries_translatedY ι
    (Subring.mem_unitClosedBall.2 (h.norm_map_le_one hd hsq ι))

/-- **The coordinate `x` is a series in `y` over a subring containing `ι a₁`.** For a normalised
pointed lattice, the Taylor series at `0` of `L.translatedX t`, with coefficients mapped by `ι`,
is a series in the mapped Taylor series of `L.translatedY t a₁` with coefficients in `𝒪`. -/
theorem IsNormalizedPointed.taylorSeries_translatedX_mem_substSubring
    (h : L.IsNormalizedPointed t a₁) {R : Type*} [CommRing R] (ι : ℂ →+* R) {𝒪 : Subring R}
    (ha : ι a₁ ∈ 𝒪) :
    (taylorSeries (L.translatedX t) 0).map ι ∈
      PowerSeries.substSubring 𝒪 ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y :=
  (h.isNormalizedCubicParametrization_taylorSeries.map ι).mem_substSubring ha

/-- **`d/dz` preserves the series in `y` over a subring containing `ι a₁`.** For a normalised
pointed lattice, the derivative of a series in the mapped Taylor series of `L.translatedY t a₁`
with coefficients in `𝒪` is again such a series. -/
theorem IsNormalizedPointed.derivative_mem_substSubring_taylorSeries_translatedY
    (h : L.IsNormalizedPointed t a₁) {R : Type*} [CommRing R] (ι : ℂ →+* R) {𝒪 : Subring R}
    (ha : ι a₁ ∈ 𝒪) {f : PowerSeries R}
    (hf : f ∈ PowerSeries.substSubring 𝒪 ((taylorSeries (L.translatedY t a₁) 0).map ι)
      (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y) :
    PowerSeries.derivative f ∈ PowerSeries.substSubring 𝒪
      ((taylorSeries (L.translatedY t a₁) 0).map ι)
      (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y :=
  (h.isNormalizedCubicParametrization_taylorSeries.map ι).derivative_mem_substSubring ha hf

/-- **The coordinate `x` of a CM lattice is an integral series in `y`.** In the setting of
`IsCMLattice.subst_add_mem_substSubring_unitClosedBall`, the Taylor series at `0` of
`L.translatedX t`, with coefficients mapped by `ι`, is a series in the mapped Taylor series of
`L.translatedY t a₁` with coefficients of norm at most `1`. -/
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
`IsCMLattice.subst_add_mem_substSubring_unitClosedBall`, the derivative of a series in the mapped
Taylor series of `L.translatedY t a₁` with coefficients of norm at most `1` is again such a
series. -/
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

end PeriodPair
