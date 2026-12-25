/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Homomorphism
public import TauCeti.RingTheory.LaurentSeries.Norm
public import TauCeti.RingTheory.LaurentSeries.PeriodQuotient
import TauCeti.RingTheory.LaurentSeries.Convergence

/-!
# The points of the Tate curve over `K⸨q⸩` with constant parameter

For a field `K`, the Tate curve `Tate(q)` over the Laurent series field `K⸨q⸩`
(`TauCeti.tateCurveLaurent`) is uniformized by `𝔾_m / q^ℤ`. This file restricts the uniformization
to the constant units, giving the injective homomorphism

`TauCeti.tateCurveLaurentUnitsHom K : Kˣ → Tate(q)(K⸨q⸩)`,

which sends `1` to the origin and `u ≠ 1` to the affine point with parameter `u`. To construct it,
`K⸨q⸩` is given its `X`-adic norm (`TauCeti.LaurentSeries.xAdicNormedField`), for which `q` has
norm `1 / 2`, and the specialized curve `tateCurveAt q` of the analytic theory is identified with
`Tate(q)` (`TauCeti.tateCurveAt_unitX`); then `TauCeti.tateUniformizationHom` applies. The map is
injective because distinct constants have distinct classes modulo `q^ℤ`
(`Units.periodQuotientConstants_injective`).

The coordinates `(x, y)` of the point of `u ≠ 1` are explicit power series. A nonzero constant has
norm one, so `(1 - u)² x` and `(1 - u)³ y` are the cleared formal coordinates
`TauCeti.tateClearedX` and `TauCeti.tateClearedY` of `ℤ[u]⟦v⟧`, evaluated at `u` and `v = q / u`
(`TauCeti.hasSum_aeval_coeff_tateClearedX`). In particular they lie in `K⟦q⟧`, and their
coefficients are integral polynomials in `u` and `u⁻¹`.

## Main definitions

* `TauCeti.tateCurveLaurentUnitsHom`: the map `Kˣ → Tate(q)(K⸨q⸩)`.

## Main results

* `TauCeti.tateCurveAt_unitX`: for the `X`-adic norm, the specialized Tate curve at `q` is
  `Tate(q)`.
* `TauCeti.tateCurveLaurentUnitsHom_injective`: the map on constant units is injective.
* `TauCeti.xCoord_tateCurveLaurentUnitsHom` and `TauCeti.yCoord_tateCurveLaurentUnitsHom`: the
  coordinates of the point of `u` are the analytic Tate coordinates of `u`.
* `TauCeti.one_sub_sq_mul_xCoord_tateCurveLaurentUnitsHom` and
  `TauCeti.one_sub_pow_three_mul_yCoord_tateCurveLaurentUnitsHom`: the coordinates of the point of
  `u ≠ 1` as power series.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, §V.3.
-/

public section

open scoped LaurentSeries PowerSeries
open Function WeierstrassCurve WeierstrassCurve.Affine TauCeti.LaurentSeries

namespace TauCeti

variable (K : Type*) [Field K]

/-- For the `X`-adic norm on `K⸨q⸩`, the specialized Tate curve at the parameter `q` is the Tate
curve `Tate(q)`: evaluating the integral coefficients at `q` returns the coefficients themselves. -/
theorem tateCurveAt_unitX
    (hq : letI := xAdicNormedField K; ‖((unitX : K⸨X⸩ˣ) : K⸨X⸩)‖ < 1) :
    letI := xAdicNormedField K
    letI := xAdicNormedField_completeSpace (K := K)
    letI := xAdicNormedField_isUltrametricDist (K := K)
    tateCurveAt (unitX : K⸨X⸩ˣ) hq = tateCurveLaurent K := by
  let _ := xAdicNormedField K
  let _ := xAdicNormedField_completeSpace (K := K)
  let _ := xAdicNormedField_isUltrametricDist (K := K)
  have h : evalIntSeries ((unitX : K⸨X⸩ˣ) : K⸨X⸩) hq =
      evalIntSeries ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) xAdicNormedField_norm_X_lt_one := by
    congr 1
    simp
  rw [tateCurveAt_def, tateCurveLaurent_eq_map, h, xAdicNormedField_evalIntSeries_coe_X]

section Points

variable [DecidableEq K⸨X⸩]

/-- The map `Kˣ → Tate(q)(K⸨q⸩)` induced by the constants `Kˣ ⊆ K⸨q⸩ˣ` and the uniformization
`𝔾_m / q^ℤ ≅ Tate(q)`. It sends `1` to the origin and `u ≠ 1` to the affine point with
parameter `u`. -/
noncomputable def tateCurveLaurentUnitsHom :
    Additive Kˣ →+ (tateCurveLaurent K).toAffine.Point :=
  letI := xAdicNormedField K
  letI := xAdicNormedField_completeSpace (K := K)
  letI := xAdicNormedField_isUltrametricDist (K := K)
  ((AddEquiv.cast (M := fun V : WeierstrassCurve K⸨X⸩ ↦ V.toAffine.Point)
    (tateCurveAt_unitX K xAdicNormedField_norm_unitX_lt_one)).toAddMonoidHom.comp
    (tateUniformizationHom (unitX : K⸨X⸩ˣ) xAdicNormedField_norm_unitX_lt_one)).comp
      (unitX : K⸨X⸩ˣ).periodQuotientConstants.toAdditive

/-- The point of a constant unit `u` is the Tate uniformization of the class of `u` modulo `q^ℤ`,
transported to `Tate(q)`. -/
theorem tateCurveLaurentUnitsHom_ofMul (u : Kˣ) :
    letI := xAdicNormedField K
    letI := xAdicNormedField_completeSpace (K := K)
    letI := xAdicNormedField_isUltrametricDist (K := K)
    tateCurveLaurentUnitsHom K (.ofMul u) =
      cast (congrArg (fun V : WeierstrassCurve K⸨X⸩ ↦ V.toAffine.Point)
        (tateCurveAt_unitX K xAdicNormedField_norm_unitX_lt_one))
        (tateUniformization (unitX : K⸨X⸩ˣ) xAdicNormedField_norm_unitX_lt_one
          ((unitX : K⸨X⸩ˣ).periodQuotientConstants u)) := by
  simp [tateCurveLaurentUnitsHom]

/-- **Constant units embed in the Tate curve.** The map `Kˣ → Tate(q)(K⸨q⸩)` is injective. -/
theorem tateCurveLaurentUnitsHom_injective : Injective (tateCurveLaurentUnitsHom K) := by
  let _ := xAdicNormedField K
  let _ := xAdicNormedField_completeSpace (K := K)
  let _ := xAdicNormedField_isUltrametricDist (K := K)
  rw [tateCurveLaurentUnitsHom, AddMonoidHom.coe_comp, AddMonoidHom.coe_comp,
    AddEquiv.coe_toAddMonoidHom, MonoidHom.coe_toAdditive]
  exact ((AddEquiv.injective _).comp (tateUniformizationHom_injective _ _)).comp
    (Additive.ofMul.injective.comp (((unitX : K⸨X⸩ˣ).periodQuotientConstants_injective
      (by simp)).comp Additive.toMul.injective))

/-- The point of a constant unit `u` is the origin exactly when `u = 1`. -/
@[simp]
theorem tateCurveLaurentUnitsHom_eq_zero_iff (u : Additive Kˣ) :
    tateCurveLaurentUnitsHom K u = 0 ↔ u = 0 :=
  map_eq_zero_iff _ (tateCurveLaurentUnitsHom_injective K)

/-- The `x`-coordinate of the point of a constant unit `u` is the first analytic Tate coordinate
of `u`. -/
theorem xCoord_tateCurveLaurentUnitsHom (u : Kˣ) :
    letI := xAdicNormedField K
    (tateCurveLaurentUnitsHom K (.ofMul u)).xCoord =
      tateUniformizationX unitX (Units.map (algebraMap K K⸨X⸩ : K →* K⸨X⸩) u) := by
  let _ := xAdicNormedField K
  let _ := xAdicNormedField_completeSpace (K := K)
  let _ := xAdicNormedField_isUltrametricDist (K := K)
  rw [tateCurveLaurentUnitsHom_ofMul,
    Point.xCoord_cast (tateCurveAt_unitX K xAdicNormedField_norm_unitX_lt_one),
    xCoord_tateUniformization, Units.periodQuotientConstants_apply, tateQuotientCoordinates_mk]

/-- The `y`-coordinate of the point of a constant unit `u` is the second analytic Tate coordinate
of `u`. -/
theorem yCoord_tateCurveLaurentUnitsHom (u : Kˣ) :
    letI := xAdicNormedField K
    (tateCurveLaurentUnitsHom K (.ofMul u)).yCoord =
      tateUniformizationY unitX (Units.map (algebraMap K K⸨X⸩ : K →* K⸨X⸩) u) := by
  let _ := xAdicNormedField K
  let _ := xAdicNormedField_completeSpace (K := K)
  let _ := xAdicNormedField_isUltrametricDist (K := K)
  rw [tateCurveLaurentUnitsHom_ofMul,
    Point.yCoord_cast (tateCurveAt_unitX K xAdicNormedField_norm_unitX_lt_one),
    yCoord_tateUniformization, Units.periodQuotientConstants_apply, tateQuotientCoordinates_mk]

end Points

variable {K}

/-- If a series `F ∈ ℤ[u]⟦v⟧`, evaluated at a nonzero constant `u = c` and `v = q / c`, sums to
`Z`, then `Z` is the power series with coefficients `c⁻ᴺ F_N(c)`. -/
private theorem eq_ofPowerSeries_of_hasSum {c : Kˣ} {F : (Polynomial ℤ)⟦X⟧} {Z : K⸨X⸩}
    (hF : letI := xAdicNormedField K
      HasSum (fun N ↦ (PowerSeries.coeff N F).eval₂ (Int.castRingHom K⸨X⸩)
        ((Units.map (algebraMap K K⸨X⸩ : K →* K⸨X⸩) c : K⸨X⸩ˣ) : K⸨X⸩) *
          (((unitX : K⸨X⸩ˣ) : K⸨X⸩) /
            ((Units.map (algebraMap K K⸨X⸩ : K →* K⸨X⸩) c : K⸨X⸩ˣ) : K⸨X⸩)) ^ N) Z) :
    Z = HahnSeries.ofPowerSeries ℤ K (PowerSeries.rescale ((c : K)⁻¹)
        (PowerSeries.map (Polynomial.aeval (c : K)).toRingHom F)) := by
  let _ := xAdicNormedField K
  refine hF.unique ?_
  convert hasSum_laurentSeries_coe_monomial
    (PowerSeries.rescale ((c : K)⁻¹) (PowerSeries.map (Polynomial.aeval (c : K)).toRingHom F))
    using 1
  funext N
  have hC (p : Polynomial ℤ) : p.eval₂ (Int.castRingHom K⸨X⸩) (HahnSeries.C (c : K)) =
      HahnSeries.C (Polynomial.aeval (c : K) p) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, RingHom.ext_int (Int.castRingHom K⸨X⸩)]
  simp only [Units.coe_map, MonoidHom.coe_ofClass, algebraMap_eq_C, hC, val_unitX,
    ← PowerSeries.coe_X, AlgHom.toRingHom_eq_coe, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map, RingHom.coe_coe, PowerSeries.monomial_eq_C_mul_X_pow, map_mul, map_pow,
    map_inv₀, HahnSeries.ofPowerSeries_C]
  ring

/-- A constant unit `u ≠ 1` lies in the annulus `‖q‖ < ‖u‖ < ‖q‖⁻¹` of
`hasSum_aeval_coeff_tateClearedX`, and is not `1` in `K⸨q⸩`. -/
private theorem annulus_map_algebraMap {u : Kˣ} (hu : u ≠ 1) :
    letI := xAdicNormedField K
    let c : K⸨X⸩ˣ := Units.map (algebraMap K K⸨X⸩ : K →* K⸨X⸩) u
    ‖((unitX : K⸨X⸩ˣ) : K⸨X⸩) * c‖ < 1 ∧ ‖((unitX : K⸨X⸩ˣ) : K⸨X⸩) / c‖ < 1 ∧ c ≠ 1 := by
  let _ := xAdicNormedField K
  have hc : ‖((Units.map (algebraMap K K⸨X⸩ : K →* K⸨X⸩) u : K⸨X⸩ˣ) : K⸨X⸩)‖ = 1 := by
    simpa [algebraMap_eq_C] using xAdicNormedField_norm_C u.ne_zero
  refine ⟨?_, ?_, (map_ne_one_iff _ (Units.map_injective (algebraMap K K⸨X⸩).injective)).mpr hu⟩
  · rw [norm_mul, hc, mul_one]
    exact xAdicNormedField_norm_unitX_lt_one
  · rw [norm_div, hc, div_one]
    exact xAdicNormedField_norm_unitX_lt_one

variable [DecidableEq K⸨X⸩]

/-- **The `x`-coordinate of the point of a constant.** For a constant unit `u ≠ 1`, the point of
`u` on `Tate(q)` has `x`-coordinate in `K⟦q⟧[(1 - u)⁻¹]`: multiplied by `(1 - u)²` it is the power
series whose coefficient of `qᴺ` is `u⁻ᴺ` times the coefficient of `vᴺ` in
`TauCeti.tateClearedX ∈ ℤ[u]⟦v⟧`, evaluated at `u`. -/
theorem one_sub_sq_mul_xCoord_tateCurveLaurentUnitsHom {u : Kˣ} (hu : u ≠ 1) :
    HahnSeries.C ((1 - (u : K)) ^ 2) * (tateCurveLaurentUnitsHom K (.ofMul u)).xCoord =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.rescale ((u : K)⁻¹)
        (PowerSeries.map (Polynomial.aeval (u : K)).toRingHom tateClearedX)) := by
  let _ := xAdicNormedField K
  let _ := xAdicNormedField_completeSpace (K := K)
  obtain ⟨h₁, h₂, h₃⟩ := annulus_map_algebraMap hu
  have h := hasSum_aeval_coeff_tateClearedX h₁ h₂ h₃
  simp only [Polynomial.aeval_def, algebraMap_int_eq] at h
  rw [← eq_ofPowerSeries_of_hasSum h, xCoord_tateCurveLaurentUnitsHom]
  rw [map_pow, map_sub, map_one, Units.coe_map, MonoidHom.coe_ofClass, algebraMap_eq_C]

/-- **The `y`-coordinate of the point of a constant.** For a constant unit `u ≠ 1`, the point of
`u` on `Tate(q)` has `y`-coordinate in `K⟦q⟧[(1 - u)⁻¹]`: multiplied by `(1 - u)³` it is the power
series whose coefficient of `qᴺ` is `u⁻ᴺ` times the coefficient of `vᴺ` in
`TauCeti.tateClearedY ∈ ℤ[u]⟦v⟧`, evaluated at `u`. -/
theorem one_sub_pow_three_mul_yCoord_tateCurveLaurentUnitsHom {u : Kˣ} (hu : u ≠ 1) :
    HahnSeries.C ((1 - (u : K)) ^ 3) * (tateCurveLaurentUnitsHom K (.ofMul u)).yCoord =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.rescale ((u : K)⁻¹)
        (PowerSeries.map (Polynomial.aeval (u : K)).toRingHom tateClearedY)) := by
  let _ := xAdicNormedField K
  let _ := xAdicNormedField_completeSpace (K := K)
  obtain ⟨h₁, h₂, h₃⟩ := annulus_map_algebraMap hu
  have h := hasSum_aeval_coeff_tateClearedY h₁ h₂ h₃
  simp only [Polynomial.aeval_def, algebraMap_int_eq] at h
  rw [← eq_ofPowerSeries_of_hasSum h, yCoord_tateCurveLaurentUnitsHom]
  rw [map_pow, map_sub, map_one, Units.coe_map, MonoidHom.coe_ofClass, algebraMap_eq_C]

end TauCeti

end
