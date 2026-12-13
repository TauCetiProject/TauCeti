/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm.FormalExponential
public import TauCeti.RingTheory.PowerSeries.Subst.Subring

/-!
# The parametrization of `y² + bxy = x³ + x` over a ring of coefficients

Let `f : S →+* R` be a ring map, `b ∈ S`, and `(x, y)` the normalized parametrization of
`y² + f(b)xy = x³ + x` over `R` (`TauCeti.IsNormalizedCubicParametrization`). Write
`𝔶_b = (orderTwoForm b).formalTranslate _` for the formal coordinate over `S` given by the
translate of `y` by `(0, 0)`, and `Ê^y_b = 𝔶_b • Ê_b` for the formal group law over `S` of the
curve `y² + bxy = x³ + x` in the parameter `y`. Then everything that the parametrization
describes over `R` comes from `S`:

* the formal group law `Ê^y` of `y² + f(b)xy = x³ + x` is the base change of `Ê^y_b`, and `y` is
  its exponential;
* the exponential `η` of the formal group law `Ê` in the standard parameter is `𝔶_b⁻¹(y)`, and
  `x = 𝔵_b(y)` for `𝔵_b = (λ_b / ξ) ∘ 𝔶_b⁻¹` (the translate of `x` composed with `𝔶_b⁻¹`), both
  series with coefficients in `S`;
* `(G(y))' = (D_b G)(y)` for every `G` over `S`, where `D_b` is the invariant derivation of `Ê^y_b`.

For a subring `𝒪` of `R` containing the coefficient `b`, so that `f` is the inclusion, the ring
`𝒪⟦η⟧` of series in `η` with coefficients in `𝒪` is `𝒪⟦y⟧`.

## Main results

* `WeierstrassCurve.map_formalTranslate_smul_formalGroup_orderTwoForm`: `Ê^y_b` base changes to
  `Ê^y_{f(b)}`.
* `TauCeti.IsNormalizedCubicParametrization.eq_exp_map`: `y = exp(Ê^y_b ⊗ R)`.
* `TauCeti.IsNormalizedCubicParametrization.exp_formalGroup_eq_subst`: `η = 𝔶_b⁻¹(y)`.
* `TauCeti.IsNormalizedCubicParametrization.eq_subst_map`: `x = 𝔵_b(y)`.
* `TauCeti.IsNormalizedCubicParametrization.derivative_subst_map`: `(G(y))' = (D_b G)(y)`.
* `TauCeti.IsNormalizedCubicParametrization.substSubring_exp_formalGroup`: `𝒪⟦η⟧ = 𝒪⟦y⟧`.
-/

public section

open PowerSeries

namespace WeierstrassCurve

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **Base change of the formal group law of `y² + bxy = x³ + x` in the parameter `y`**: along
`f : S →+* R`, the law `𝔶_b • Ê_b` over `S` becomes the law `𝔶_{f(b)} • Ê_{f(b)}` over `R`. -/
theorem map_formalTranslate_smul_formalGroup_orderTwoForm (f : S →+* R) (b : S) :
    ((orderTwoForm b).formalTranslate (isUnit_orderTwoForm_a₄ b) •
        (orderTwoForm b).formalGroup).map f =
      (orderTwoForm (f b)).formalTranslate (isUnit_orderTwoForm_a₄ (f b)) •
        (orderTwoForm (f b)).formalGroup := by
  rw [map_formalTranslate_smul_formalGroup]
  congr 2 <;> exact map_orderTwoForm b f

end WeierstrassCurve

namespace TauCeti.IsNormalizedCubicParametrization

open WeierstrassCurve

variable {R S : Type*} [CommRing R] [CommRing S] {f : S →+* R} {b : S} {x y : R⟦X⟧}

/-- The formal coordinate `𝔶_b` over `S`: the translate of `y` by `(0, 0)` on
`y² + bxy = x³ + x`. -/
local notation "𝔶" b:max => WeierstrassCurve.formalTranslate (WeierstrassCurve.orderTwoForm b)
  (WeierstrassCurve.isUnit_orderTwoForm_a₄ b)

/-- **`d/dz` comes from the invariant derivation over `S`**: if `(x, y)` is the normalized
parametrization of `y² + f(b)xy = x³ + x`, then `(G(y))' = (D_b G)(y)` for every series `G` with
coefficients in `S`, where `D_b` is the invariant derivation of `Ê^y_b` over `S`. -/
theorem derivative_subst_map (h : IsNormalizedCubicParametrization (f b) x y) (g : S⟦X⟧) :
    derivative ((g.map f).subst y) =
      ((((𝔶 b) • (orderTwoForm b).formalGroup).invariantDerivation g).map f).subst y := by
  rw [h.derivative_subst, FormalGroup.map_invariantDerivation,
    map_formalTranslate_smul_formalGroup_orderTwoForm]

variable [Algebra ℚ R]

/-- **`y` is the exponential of the base change of `Ê^y_b`**: over a `ℚ`-algebra `R`, the
normalized parametrization `y` of `y² + f(b)xy = x³ + x` is the exponential of the formal group law
`(𝔶_b • Ê_b) ⊗ R`. -/
theorem eq_exp_map (h : IsNormalizedCubicParametrization (f b) x y) :
    y = (((𝔶 b) • (orderTwoForm b).formalGroup).map f).exp := by
  rw [map_formalTranslate_smul_formalGroup_orderTwoForm]
  exact h.eq_exp

/-- **`η = 𝔶_b⁻¹(y)`**: over a `ℚ`-algebra `R`, the exponential `η` of the formal group law of
`y² + f(b)xy = x³ + x` in the standard parameter is the series `𝔶_b⁻¹` over `S`, mapped to `R`,
evaluated at the normalized parametrization `y`. -/
theorem exp_formalGroup_eq_subst (h : IsNormalizedCubicParametrization (f b) x y) :
    (orderTwoForm (f b)).formalGroup.exp = (((𝔶 b)⁻¹).toPowerSeries.map f).subst y := by
  have hξ := HasSubst.of_constantCoeff_zero' (orderTwoForm (f b)).formalGroup.constantCoeff_exp
  have hy : y = (FormalCoordinate.map f (𝔶 b)).toPowerSeries.subst
      (orderTwoForm (f b)).formalGroup.exp := by
    rw [FormalCoordinate.toPowerSeries_map, toPowerSeries_formalTranslate,
      ← map_formalTranslateY, map_orderTwoForm b f]
    exact (Prod.mk.inj h.eq_subst_exp_formalGroup).2
  rw [hy, ← FormalCoordinate.toPowerSeries_map, map_inv, FormalCoordinate.subst_inv_subst _ hξ]

/-- **`x = 𝔵_b(y)`**: over a `ℚ`-algebra `R`, the normalized parametrization `x` of
`y² + f(b)xy = x³ + x` is the series `𝔵_b = (λ_b / ξ) ∘ 𝔶_b⁻¹` over `S` (the translate of `x` by
`(0, 0)` composed with `𝔶_b⁻¹`), mapped to `R`, evaluated at `y`. -/
theorem eq_subst_map (h : IsNormalizedCubicParametrization (f b) x y) :
    x = (PowerSeries.map f
      ((orderTwoForm b).formalTranslateX.subst ((𝔶 b)⁻¹).toPowerSeries)).subst y := by
  have hy := HasSubst.of_constantCoeff_zero' h.constantCoeff_y
  have hinv := ((𝔶 b)⁻¹).hasSubst
  rw [(Prod.mk.inj h.eq_subst_exp_formalGroup).1, h.exp_formalGroup_eq_subst,
    ← subst_comp_subst_apply (hinv.map f) hy, ← map_orderTwoForm b f, map_formalTranslateX]
  exact congrArg (subst y) (map_subst hinv _).symm

/-- **`𝒪⟦η⟧ = 𝒪⟦y⟧`**: over a `ℚ`-algebra `R`, if the coefficient `b` lies in a subring `𝒪`,
the series in `η = (orderTwoForm b).formalGroup.exp` with coefficients in `𝒪` are the series in
`y` with coefficients in `𝒪`. -/
theorem substSubring_exp_formalGroup {𝒪 : Subring R} {b : 𝒪}
    (h : IsNormalizedCubicParametrization (b : R) x y) :
    substSubring 𝒪 (orderTwoForm (b : R)).formalGroup.exp
        (orderTwoForm (b : R)).formalGroup.constantCoeff_exp =
      substSubring 𝒪 y h.constantCoeff_y := by
  have e : (orderTwoForm (b : R)).formalGroup.exp =
      (((𝔶 b)⁻¹).toPowerSeries.map 𝒪.subtype).subst y :=
    h.exp_formalGroup_eq_subst (f := 𝒪.subtype)
  simp only [e]
  exact substSubring_map_subtype_subst_eq ((𝔶 b)⁻¹).isUnit_coeff_one _

end TauCeti.IsNormalizedCubicParametrization
