/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
public import TauCeti.RingTheory.LaurentSeries.Norm

/-!
# The canonical roots of unity on the Tate curve over `K⸨q⸩`

For a commutative ring `R`, the integral formal Tate curve `y² + x y = x³ + a₄(q) x + a₆(q)` has
coefficients in `ℤ⟦q⟧`; mapping them into `R⟦q⟧ ⊆ R⸨q⸩` gives the Tate curve `Tate(q)` over
the Laurent series ring (`TauCeti.tateCurveLaurent`). It is elliptic, since its discriminant is
`q` times a unit power series.

The parametrization `𝔾_m / q^ℤ ≅ Tate(q)` sends the subgroup `μ_N ⊆ 𝔾_m` into the `N`-torsion;
this is the canonical embedding `μ_N ↪ Tate(q)[N]`. For a field `K`, on `K`-points it is the
injective homomorphism

`TauCeti.tateCurveLaurentRootsOfUnityHom K N : μ_N(K) →+ Tate(q)(K⸨q⸩)[N]`,

sending `1` to the origin and `ζ ≠ 1` to the affine point with parameter `ζ`. To construct it,
`K⸨q⸩` is given its `X`-adic norm (`TauCeti.LaurentSeries.xAdicNormedField`), for which `q` has
norm `1 / 2`, and the specialized curve `tateCurveAt q` of the analytic theory is identified with
`Tate(q)` (`TauCeti.tateCurveAt_unitX`); then the Tate uniformization
`TauCeti.tateUniformizationHom` applies. A constant unit `ζ ≠ 1` is not a power of `q`, so the
map is injective for every `N`. Statements other than `TauCeti.tateCurveAt_unitX` do not
mention the norm.

The coordinates of the canonical points are explicit power series. A root of unity has norm one,
so the coordinates of its point are the cleared formal coordinates `TauCeti.tateClearedX` and
`TauCeti.tateClearedY` of `ℤ[u]⟦v⟧`, evaluated at `u = ζ` and `v = q / ζ`
(`TauCeti.hasSum_aeval_coeff_tateClearedX`). In particular `(1 - ζ)² x` and `(1 - ζ)³ y` lie in
`K⟦q⟧`, with coefficients polynomial in `ζ` and `ζ⁻¹` with integer coefficients.

## Main definitions

* `TauCeti.tateCurveLaurent`: the Tate curve over `R⸨q⸩`.
* `TauCeti.tateCurveLaurentRootsOfUnityHom`: the canonical map `μ_N(K) → Tate(q)(K⸨q⸩)[N]`.

## Main results

* `TauCeti.tateCurveAt_unitX`: for the `X`-adic norm, the specialized Tate curve at `q` is
  `Tate(q)`.
* `TauCeti.tateCurveLaurentRootsOfUnityHom_injective`: the canonical map is injective.
* `TauCeti.one_sub_sq_mul_xCoord_tateCurveLaurentRootsOfUnityHom` and
  `TauCeti.one_sub_pow_three_mul_yCoord_tateCurveLaurentRootsOfUnityHom`: the coordinates of the
  canonical point of `ζ ≠ 1`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, §V.3.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2, where modular forms are evaluated on the Tate curve with its canonical level
  structure (p. 511).
-/

public section

open scoped LaurentSeries PowerSeries
open Function WeierstrassCurve WeierstrassCurve.Affine TauCeti.LaurentSeries

namespace TauCeti

section CommRing

variable (R : Type*) [CommRing R]

/-- The Tate curve `Tate(q)` over the Laurent series ring `R⸨q⸩`: the integral formal Tate curve
with its coefficients mapped into `R⟦q⟧ ⊆ R⸨q⸩`. -/
noncomputable def tateCurveLaurent : WeierstrassCurve R⸨X⸩ :=
  tateCurve.map ((HahnSeries.ofPowerSeries ℤ R).comp (PowerSeries.map (Int.castRingHom R)))

/-- The Tate curve over `R⸨q⸩` is elliptic: its discriminant is `q` times a unit power series, and
`q` is a unit of `R⸨q⸩`. -/
instance isElliptic_tateCurveLaurent : (tateCurveLaurent R).IsElliptic := by
  obtain ⟨u, -, hu, hΔ⟩ := exists_tateCurve_Δ_eq_X_mul
  refine ⟨?_⟩
  rw [tateCurveLaurent, WeierstrassCurve.map_Δ, hΔ, map_mul]
  refine IsUnit.mul ?_ (hu.map _)
  simpa using (unitX : R⸨X⸩ˣ).isUnit

end CommRing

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
  rw [tateCurveAt_def, tateCurveLaurent, h, evalIntSeries_xAdicNormedField]

/-- A nontrivial constant unit is not a power of the parameter `q`. -/
private theorem map_C_notMem_zpowers {u : Kˣ} (hu : u ≠ 1) :
    Units.map ((HahnSeries.C : K →+* K⸨X⸩) : K →* K⸨X⸩) u ∉ Subgroup.zpowers unitX := by
  rintro ⟨k, hk⟩
  have h := congrArg (fun v : K⸨X⸩ˣ ↦ (v : K⸨X⸩).coeff k) hk
  simp only [val_unitX_zpow, HahnSeries.coeff_single_same, Units.coe_map, MonoidHom.coe_ofClass,
    HahnSeries.C_apply, HahnSeries.coeff_single] at h
  split_ifs at h with hk0
  · exact hu (Units.ext h.symm)
  · exact one_ne_zero h

/-- A series in `ℤ[u]⟦v⟧`, evaluated at a nonzero constant `u = c` and `v = q / c`, is the
power series with coefficients `c⁻ᴺ F_N(c)`. -/
private theorem hasSum_aeval_coeff_mul_div_pow {c : Kˣ} (F : (Polynomial ℤ)⟦X⟧) :
    letI := xAdicNormedField K
    HasSum (fun N ↦ (PowerSeries.coeff N F).eval₂ (Int.castRingHom K⸨X⸩) (HahnSeries.C (c : K)) *
        (((unitX : K⸨X⸩ˣ) : K⸨X⸩) / HahnSeries.C (c : K)) ^ N)
      (HahnSeries.ofPowerSeries ℤ K (PowerSeries.rescale ((c : K)⁻¹)
        (PowerSeries.map (Polynomial.aeval (c : K)).toRingHom F))) := by
  let _ := xAdicNormedField K
  convert xAdicNormedField_hasSum_coe
    (PowerSeries.rescale ((c : K)⁻¹) (PowerSeries.map (Polynomial.aeval (c : K)).toRingHom F))
    using 1
  funext N
  have hC : (HahnSeries.C : K →+* K⸨X⸩).comp (Int.castRingHom K) = Int.castRingHom K⸨X⸩ :=
    RingHom.ext_int _ _
  rw [← hC, ← Polynomial.hom_eval₂]
  simp only [HahnSeries.C_apply, val_unitX, div_eq_mul_inv, HahnSeries.inv_single, neg_zero,
    HahnSeries.single_mul_single, add_zero, one_mul, HahnSeries.single_pow, Int.nsmul_eq_mul,
    mul_one, inv_pow, AlgHom.toRingHom_eq_coe, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
    RingHom.coe_coe, Polynomial.aeval_def, algebraMap_int_eq, PowerSeries.monomial_eq_C_mul_X_pow,
    map_mul, HahnSeries.ofPowerSeries_C, map_inv₀, map_pow, HahnSeries.ofPowerSeries_X, one_pow]
  rw [zero_add, mul_zero, neg_zero, zero_add, mul_comm]

/-- If a series in `ℤ[u]⟦v⟧`, evaluated at a nonzero constant `u = c` and `v = q / c`, sums to
`(1 - c)ᵏ Z`, then `(1 - c)ᵏ Z` is the power series with coefficients `c⁻ᴺ F_N(c)`. -/
private theorem C_one_sub_pow_mul_eq_of_hasSum {c : Kˣ} (F : (Polynomial ℤ)⟦X⟧) (k : ℕ)
    (Z : K⸨X⸩)
    (hF : letI := xAdicNormedField K
      HasSum (fun N ↦ (PowerSeries.coeff N F).eval₂ (Int.castRingHom K⸨X⸩)
          ((Units.map ((HahnSeries.C : K →+* K⸨X⸩) : K →* K⸨X⸩) c : K⸨X⸩ˣ) : K⸨X⸩) *
            (((unitX : K⸨X⸩ˣ) : K⸨X⸩) /
              ((Units.map ((HahnSeries.C : K →+* K⸨X⸩) : K →* K⸨X⸩) c : K⸨X⸩ˣ) : K⸨X⸩)) ^ N)
        ((1 - ((Units.map ((HahnSeries.C : K →+* K⸨X⸩) : K →* K⸨X⸩) c : K⸨X⸩ˣ) :
          K⸨X⸩)) ^ k * Z)) :
    HahnSeries.C ((1 - (c : K)) ^ k) * Z =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.rescale ((c : K)⁻¹)
        (PowerSeries.map (Polynomial.aeval (c : K)).toRingHom F)) := by
  let _ := xAdicNormedField K
  simp only [Units.coe_map, MonoidHom.coe_ofClass] at hF
  rw [map_pow, map_sub, map_one]
  exact hF.unique (hasSum_aeval_coeff_mul_div_pow K F)

/-- The constant unit of a root of unity `ζ ≠ 1` has norm one and is not `1`. -/
private theorem norm_map_C_eq_one_and_ne_one {n : ℕ} {ζ : rootsOfUnity n K} (hζ : ζ ≠ 1) :
    letI := xAdicNormedField K
    ‖((Units.map ((HahnSeries.C : K →+* K⸨X⸩) : K →* K⸨X⸩) (ζ : Kˣ) : K⸨X⸩ˣ) : K⸨X⸩)‖ = 1 ∧
      Units.map ((HahnSeries.C : K →+* K⸨X⸩) : K →* K⸨X⸩) (ζ : Kˣ) ≠ 1 := by
  refine ⟨xAdicNormedField_norm_C (ζ : Kˣ).ne_zero, fun h ↦ hζ (Subtype.ext (Units.ext ?_))⟩
  exact HahnSeries.C_injective (Γ := ℤ) (by simpa using congrArg Units.val h)

variable [DecidableEq K⸨X⸩]

/-- The canonical map `μ_N(K) → Tate(q)(K⸨q⸩)[N]` induced by `μ_N ⊆ 𝔾_m` and the uniformization
`𝔾_m / q^ℤ ≅ Tate(q)`. It sends `1` to the origin and `ζ ≠ 1` to the affine point with
parameter `ζ`. -/
noncomputable def tateCurveLaurentRootsOfUnityHom (n : ℕ) :
    Additive (rootsOfUnity n K) →+
      Submodule.torsionBy ℤ (tateCurveLaurent K).toAffine.Point (n : ℤ) :=
  letI := xAdicNormedField K
  letI := xAdicNormedField_completeSpace (K := K)
  letI := xAdicNormedField_isUltrametricDist (K := K)
  (torsionByMap (n : ℤ)
      (((AddEquiv.cast (M := fun V : WeierstrassCurve K⸨X⸩ ↦ V.toAffine.Point)
        (tateCurveAt_unitX K xAdicNormedField_norm_unitX_lt_one)).toAddMonoidHom.comp
        ((tateUniformizationHom (unitX : K⸨X⸩ˣ) xAdicNormedField_norm_unitX_lt_one).comp
          (QuotientGroup.mk' _).toAdditive)).toIntLinearMap)).toAddMonoidHom.comp
    ((torsionByUnitsEquivRootsOfUnity n).symm.toAddMonoidHom.comp
      (restrictRootsOfUnity (HahnSeries.C : K →+* K⸨X⸩) n).toAdditive)

/-- The canonical point of `ζ` is the Tate uniformization of the constant unit `ζ`, transported
to `Tate(q)`. -/
private theorem coe_tateCurveLaurentRootsOfUnityHom {n : ℕ} (ζ : rootsOfUnity n K) :
    letI := xAdicNormedField K
    letI := xAdicNormedField_completeSpace (K := K)
    letI := xAdicNormedField_isUltrametricDist (K := K)
    (tateCurveLaurentRootsOfUnityHom K n (.ofMul ζ) : (tateCurveLaurent K).toAffine.Point) =
      cast (congrArg (fun V : WeierstrassCurve K⸨X⸩ ↦ V.toAffine.Point)
        (tateCurveAt_unitX K xAdicNormedField_norm_unitX_lt_one))
        (tateUniformization (unitX : K⸨X⸩ˣ) xAdicNormedField_norm_unitX_lt_one
          (QuotientGroup.mk (Units.map ((HahnSeries.C : K →+* K⸨X⸩) : K →* K⸨X⸩) (ζ : Kˣ)) :
            K⸨X⸩ˣ ⧸ Subgroup.zpowers unitX)) := by
  simp only [tateCurveLaurentRootsOfUnityHom, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_ofClass,
    MonoidHom.coe_toAdditive, comp_apply, toMul_ofMul, coe_torsionByMap_apply,
    coe_torsionByUnitsEquivRootsOfUnity_symm_apply, AddMonoidHom.coe_toIntLinearMap,
    QuotientGroup.coe_mk', tateUniformizationHom_apply, AddEquiv.cast_apply, cast_inj,
    tateUniformization_inj]
  exact congrArg _ (Units.ext (restrictRootsOfUnity_coe_apply _ ζ))

/-- The canonical point of a root of unity `ζ ≠ 1` has the analytic Tate coordinates of `ζ`. -/
private theorem coords_tateCurveLaurentRootsOfUnityHom {n : ℕ} {ζ : rootsOfUnity n K}
    (hζ : ζ ≠ 1) :
    letI := xAdicNormedField K
    letI := xAdicNormedField_completeSpace (K := K)
    letI := xAdicNormedField_isUltrametricDist (K := K)
    Point.xCoord (tateCurveLaurentRootsOfUnityHom K n (.ofMul ζ) :
        (tateCurveLaurent K).toAffine.Point) =
        tateUniformizationX unitX (Units.map ((HahnSeries.C : K →+* K⸨X⸩) : K →* K⸨X⸩) (ζ : Kˣ)) ∧
      Point.yCoord (tateCurveLaurentRootsOfUnityHom K n (.ofMul ζ) :
          (tateCurveLaurent K).toAffine.Point) =
        tateUniformizationY unitX
          (Units.map ((HahnSeries.C : K →+* K⸨X⸩) : K →* K⸨X⸩) (ζ : Kˣ)) := by
  let _ := xAdicNormedField K
  let _ := xAdicNormedField_completeSpace (K := K)
  let _ := xAdicNormedField_isUltrametricDist (K := K)
  have h := tateCurveAt_unitX K xAdicNormedField_norm_unitX_lt_one
  rw [coe_tateCurveLaurentRootsOfUnityHom, Point.xCoord_cast h, Point.yCoord_cast h,
    tateUniformization_mk_of_notMem_zpowers _ _ _
      (map_C_notMem_zpowers K fun h ↦ hζ (Subtype.ext h))]
  simp [Point.mk]

/-- The canonical point of `ζ` is the origin exactly when `ζ = 1`. -/
@[simp]
theorem tateCurveLaurentRootsOfUnityHom_eq_zero_iff {n : ℕ} (ζ : rootsOfUnity n K) :
    tateCurveLaurentRootsOfUnityHom K n (.ofMul ζ) = 0 ↔ ζ = 1 := by
  let _ := xAdicNormedField K
  let _ := xAdicNormedField_completeSpace (K := K)
  let _ := xAdicNormedField_isUltrametricDist (K := K)
  rw [← Subtype.coe_inj, Submodule.coe_zero, coe_tateCurveLaurentRootsOfUnityHom,
    ← Point.cast_zero (tateCurveAt_unitX K xAdicNormedField_norm_unitX_lt_one), cast_inj,
    tateUniformization_eq_zero_iff, QuotientGroup.eq_one_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hζ
  exact map_C_notMem_zpowers K (fun h' ↦ hζ (Subtype.ext h')) h

/-- **The canonical embedding `μ_N ↪ Tate(q)[N]`.** The canonical map
`μ_N(K) → Tate(q)(K⸨q⸩)[N]` is injective. -/
theorem tateCurveLaurentRootsOfUnityHom_injective (n : ℕ) :
    Injective (tateCurveLaurentRootsOfUnityHom K n) := by
  refine (injective_iff_map_eq_zero _).mpr fun ζ hζ ↦ ?_
  obtain ⟨ζ, rfl⟩ := Additive.ofMul.surjective ζ
  rw [tateCurveLaurentRootsOfUnityHom_eq_zero_iff] at hζ
  simp [hζ]

/-- **The `x`-coordinate of the canonical point of `ζ`.** For a root of unity `ζ ≠ 1`, the
canonical point of `ζ` on `Tate(q)` has `x`-coordinate in `K⟦q⟧[(1 - ζ)⁻¹]`: multiplied by
`(1 - ζ)²` it is the power series whose coefficient of `qᴺ` is `ζ⁻ᴺ` times the coefficient of
`vᴺ` in `TauCeti.tateClearedX ∈ ℤ[u]⟦v⟧`, evaluated at `u = ζ`. -/
theorem one_sub_sq_mul_xCoord_tateCurveLaurentRootsOfUnityHom {n : ℕ} {ζ : rootsOfUnity n K}
    (hζ : ζ ≠ 1) :
    HahnSeries.C ((1 - ((ζ : Kˣ) : K)) ^ 2) *
        Point.xCoord (tateCurveLaurentRootsOfUnityHom K n (.ofMul ζ) :
          (tateCurveLaurent K).toAffine.Point) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.rescale (((ζ : Kˣ) : K)⁻¹)
        (PowerSeries.map (Polynomial.aeval ((ζ : Kˣ) : K)).toRingHom tateClearedX)) := by
  let _ := xAdicNormedField K
  let _ := xAdicNormedField_completeSpace (K := K)
  let _ := xAdicNormedField_isUltrametricDist (K := K)
  obtain ⟨hu, hu₁⟩ := norm_map_C_eq_one_and_ne_one K hζ
  have h := hasSum_aeval_coeff_tateClearedX xAdicNormedField_norm_unitX_lt_one hu hu₁
  simp only [Polynomial.aeval_def, algebraMap_int_eq] at h
  rw [(coords_tateCurveLaurentRootsOfUnityHom K hζ).1]
  exact C_one_sub_pow_mul_eq_of_hasSum K tateClearedX 2 _ h

/-- **The `y`-coordinate of the canonical point of `ζ`.** For a root of unity `ζ ≠ 1`, the
canonical point of `ζ` on `Tate(q)` has `y`-coordinate in `K⟦q⟧[(1 - ζ)⁻¹]`: multiplied by
`(1 - ζ)³` it is the power series whose coefficient of `qᴺ` is `ζ⁻ᴺ` times the coefficient of
`vᴺ` in `TauCeti.tateClearedY ∈ ℤ[u]⟦v⟧`, evaluated at `u = ζ`. -/
theorem one_sub_pow_three_mul_yCoord_tateCurveLaurentRootsOfUnityHom {n : ℕ}
    {ζ : rootsOfUnity n K} (hζ : ζ ≠ 1) :
    HahnSeries.C ((1 - ((ζ : Kˣ) : K)) ^ 3) *
        Point.yCoord (tateCurveLaurentRootsOfUnityHom K n (.ofMul ζ) :
          (tateCurveLaurent K).toAffine.Point) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.rescale (((ζ : Kˣ) : K)⁻¹)
        (PowerSeries.map (Polynomial.aeval ((ζ : Kˣ) : K)).toRingHom tateClearedY)) := by
  let _ := xAdicNormedField K
  let _ := xAdicNormedField_completeSpace (K := K)
  let _ := xAdicNormedField_isUltrametricDist (K := K)
  obtain ⟨hu, hu₁⟩ := norm_map_C_eq_one_and_ne_one K hζ
  have h := hasSum_aeval_coeff_tateClearedY xAdicNormedField_norm_unitX_lt_one hu hu₁
  simp only [Polynomial.aeval_def, algebraMap_int_eq] at h
  rw [(coords_tateCurveLaurentRootsOfUnityHom K hζ).2]
  exact C_one_sub_pow_mul_eq_of_hasSum K tateClearedY 3 _ h

end TauCeti

end
