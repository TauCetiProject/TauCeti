/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm.BaseChange
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.IntegralParameter

/-!
# The formal group law of a CM lattice over the integers

Let `C = (Λ, t, a₁)` be a CM lattice with `d ≡ 7 mod 8` squarefree, and read the Taylor series at
`0` of its translated coordinates `x(z)`, `y(z)` in a `ℚ`-algebra `R` through `ι : ℂ →+* R`, where
`R` is an ultrametric ring with multiplicative norm such as `ℂ_[p]`. Let `𝒪` be the closed unit
ball of `R`. As `‖ι a₁‖ ≤ 1` (`PeriodPair.IsCMLattice.norm_map_le_one`), `ι a₁` is an element `b`
of `𝒪`, and the Taylor series of `x` and `y` are a normalized parametrization of
`y² + bxy = x³ + x` with coefficient read through `𝒪 →+* R`. So the base-change lemmas of
`TauCeti.IsNormalizedCubicParametrization` apply with `f` the inclusion of `𝒪`; for the formal
group law `Ê^y_b = 𝔶_b • Ê_b` over `𝒪` of `y² + bxy = x³ + x` in the parameter `y`:

* `Ê^y_C`, read through `ι`, is the base change of `Ê^y_b`, and `y` is its exponential
  (`eq_exp_map`);
* `η = 𝔶_b⁻¹(y)` and `x = 𝔵_b(y)`, with `𝔶_b⁻¹` and `𝔵_b` series with coefficients in `𝒪`, where
  `η` is the exponential of the law `Ê_C` in the standard parameter (`exp_formalGroup_eq_subst`,
  `eq_subst_map`);
* `d/dz` is carried by `G ↦ G(y)` from the invariant derivation of `Ê^y_b` over `𝒪`
  (`derivative_subst_map`);
* `𝒪⟦η⟧ = 𝒪⟦y⟧`.

So the ring `𝒪⟦y⟧` of
`PeriodPair.IsCMLattice.taylorSeries_translatedX_mem_substSubring_unitClosedBall` is the ring of
functions over `𝒪` of the formal group law of `y² + bxy = x³ + x`, written in the logarithm
coordinate `z`.

## Main results

* `PeriodPair.IsCMLattice.isNormalizedCubicParametrization_unitClosedBall`: the Taylor series of
  `x` and `y` parametrize `y² + bxy = x³ + x` with `b = ι a₁ ∈ 𝒪`.
* `PeriodPair.IsCMLattice.substSubring_exp_formalGroup_unitClosedBall`: `𝒪⟦η⟧ = 𝒪⟦y⟧`.
-/

public section

open PowerSeries TauCeti WeierstrassCurve

namespace PeriodPair

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} {R : Type*} [SeminormedCommRing R] [NormOneClass R]
  [NormMulClass R] [IsUltrametricDist R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- **The parametrization of a CM lattice is defined over the integers.** For a CM lattice with
`d ≡ 7 mod 8` squarefree and `ι : ℂ →+* R` into an ultrametric `ℚ`-algebra with multiplicative
norm, `ι a₁` is an element `b` of the closed unit ball `𝒪` of `R`, and the Taylor series of the
translated coordinates, read through `ι`, are a normalized parametrization of
`y² + bxy = x³ + x` with `b` read through the inclusion `𝒪 →+* R`. -/
theorem IsCMLattice.isNormalizedCubicParametrization_unitClosedBall (hd : d % 8 = 7)
    (hsq : Squarefree d) (h : L.IsCMLattice d t a₁) (ι : ℂ →+* R) :
    IsNormalizedCubicParametrization ((Subring.unitClosedBall R).subtype
        ⟨ι a₁, Subring.mem_unitClosedBall.2 (h.norm_map_le_one hd hsq ι)⟩)
      ((taylorSeries (L.translatedX t) 0).map ι) ((taylorSeries (L.translatedY t a₁) 0).map ι) :=
  h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι

/-- **`𝒪⟦η⟧ = 𝒪⟦y⟧` for a CM lattice.** In the setting of
`PeriodPair.IsCMLattice.isNormalizedCubicParametrization_unitClosedBall`, the series in the
exponential `η` of `Ê_C` with coefficients of norm at most `1` are the series in the Taylor series
of `y` with coefficients of norm at most `1`. -/
theorem IsCMLattice.substSubring_exp_formalGroup_unitClosedBall (hd : d % 8 = 7)
    (hsq : Squarefree d) (h : L.IsCMLattice d t a₁) (ι : ℂ →+* R) :
    substSubring (Subring.unitClosedBall R) (orderTwoForm (ι a₁)).formalGroup.exp
        (orderTwoForm (ι a₁)).formalGroup.constantCoeff_exp =
      substSubring (Subring.unitClosedBall R) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y :=
  IsNormalizedCubicParametrization.substSubring_exp_formalGroup
    (b := ⟨ι a₁, Subring.mem_unitClosedBall.2 (h.norm_map_le_one hd hsq ι)⟩)
    (h.isNormalizedCubicParametrization_unitClosedBall hd hsq ι)

end PeriodPair
