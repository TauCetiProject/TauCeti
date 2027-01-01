/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.KerrStar
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The Kerr–Newman–(anti-)de Sitter metric in Boyer–Lindquist coordinates

In Boyer–Lindquist coordinates `(t, r, θ, φ)` on `ℝ⁴` the Kerr–Newman–(anti-)de Sitter metric is

`g = -(Δ_r/(Ξ²ρ²)) α² + ρ² (dr²/Δ_r + dθ²/Δ_θ) + (Δ_θ sin² θ/(Ξ²ρ²)) β²`,

with the coefficients and covectors of
`TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.Coframe`. If `T' = Ξ(r² + a²)/Δ_r` and
`P' = Ξa/Δ_r`, the change of coordinates `(t, r, θ, φ) ↦ (t + T(r), r, θ, φ + P(r))` pulls the
Kerr-star metric back to `g` where `Ξ`, `ρ²` and `Δ_r` do not vanish. Its derivative is an
isomorphism. So, if moreover `Ξ > 0` and `sin θ ≠ 0`, the form `g` is Lorentzian like the Kerr-star
metric, whatever the sign of `Δ_r`. For `Ξ > 0` the Kerr-star metric is therefore an extension of
`g` across the zeros of `Δ_r` in the region `{ρ² ≠ 0, sin θ ≠ 0}`.

## Main definitions

* `TauCeti.Manifold.knadsMetric`: the field of bilinear forms `g` on `ℝ⁴`.
* `TauCeti.Manifold.knadsLorentzianMetric`: the Lorentzian metric `g` on an open subset of
  `{ρ² ≠ 0, Δ_r ≠ 0, sin θ ≠ 0}`.
* `TauCeti.Manifold.kerrStarChart`: the map `(t, r, θ, φ) ↦ (t + T(r), r, θ, φ + P(r))`.
* `TauCeti.Manifold.knadsMetricIsometryEquiv`: the isometry from `g` to the Kerr-star form at a
  point, which is the derivative of this map.

## Main results

* `TauCeti.Manifold.kerrStarMetric_fderiv_kerrStarChart`: this map pulls the Kerr-star metric back
  to the Boyer–Lindquist metric.
* `TauCeti.Manifold.knadsPotential_fderiv_kerrStarChart`: it pulls the potential back to the
  Boyer–Lindquist one up to the closed form `(Ξer/Δ_r) dr`.
* `TauCeti.Manifold.isLorentzian_toBilinForm_knadsMetric` and
  `TauCeti.Manifold.det_toMatrix_knadsMetric`: for `Ξ > 0`, the form `g` is Lorentzian where `ρ²`,
  `Δ_r` and `sin θ` do not vanish, with `det g = -ρ⁴ sin² θ/Ξ⁴`.
* `TauCeti.Manifold.nondegenerate_toBilinForm_knadsMetric_iff`: `g` is nondegenerate exactly where
  `Ξ`, `ρ²`, `Δ_r`, `Δ_θ` and `sin θ` do not vanish.

## References

* P. Hintz, *Non-linear stability of the Kerr–Newman–de Sitter family of charged black holes*,
  Ann. PDE **4** (2018), §3.2.
* R. H. Boyer, R. W. Lindquist, *Maximal analytic extension of the Kerr metric*,
  J. Math. Phys. **8** (1967), 265–281.
-/

public section

noncomputable section

open Module Real TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

/-! ### The bilinear form at a point -/

/-- The **Kerr–Newman–(anti-)de Sitter metric in Boyer–Lindquist coordinates** at the point
`x = (t, r, θ, φ)`:
`-(Δ_r/(Ξ²ρ²)) α² + ρ² (dr²/Δ_r + dθ²/Δ_θ) + (Δ_θ sin² θ/(Ξ²ρ²)) β²`. -/
def knadsMetric (M a e Λ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (-(knadsDeltaR M a e Λ (x 1) / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2))) •
      knadsAlpha a x).smulRight (knadsAlpha a x) +
    ((knadsRhoSq a (x 1) (x 2) / knadsDeltaR M a e Λ (x 1)) •
      EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1) +
    ((knadsRhoSq a (x 1) (x 2) / knadsDeltaTheta a Λ (x 2)) •
      EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2) +
    ((knadsDeltaTheta a Λ (x 2) * sin (x 2) ^ 2 / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2))) •
      knadsBeta a x).smulRight (knadsBeta a x)

variable {M a e Λ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}

variable (M a e Λ x) in
/-- The Boyer–Lindquist metric evaluated on two vectors. -/
theorem knadsMetric_apply (v w : EuclideanSpace ℝ (Fin 4)) :
    knadsMetric M a e Λ x v w =
      -(knadsDeltaR M a e Λ (x 1) / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2))) *
          (knadsAlpha a x v * knadsAlpha a x w) +
        knadsRhoSq a (x 1) (x 2) / knadsDeltaR M a e Λ (x 1) * (v 1 * w 1) +
        knadsRhoSq a (x 1) (x 2) / knadsDeltaTheta a Λ (x 2) * (v 2 * w 2) +
        knadsDeltaTheta a Λ (x 2) * sin (x 2) ^ 2 / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2)) *
          (knadsBeta a x v * knadsBeta a x w) := by
  simp only [knadsMetric, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, smul_eq_mul]
  ring

/-- The components of the Boyer–Lindquist metric depend only on `r` and `θ`: they do not change
under translations of the coordinates `t` and `φ`. -/
theorem knadsMetric_congr {y : EuclideanSpace ℝ (Fin 4)} (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    knadsMetric M a e Λ x = knadsMetric M a e Λ y := by
  ext v w
  simp only [knadsMetric_apply, knadsAlpha_apply, knadsBeta_apply, h1, h2]

/-- The Boyer–Lindquist metric is symmetric. -/
theorem isSymm_toBilinForm_knadsMetric : (knadsMetric M a e Λ x).toBilinForm.IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, knadsMetric_apply]
  ring

/-- **The Reissner–Nordström–(anti-)de Sitter metric.** Without rotation the Boyer–Lindquist metric
is `-D dt² + D⁻¹ dr² + r² (dθ² + sin² θ dφ²)` with `D = 1 - 2M/r + e²/r² - Λr²/3`. -/
theorem knadsMetric_zero_rotation_apply (hr : x 1 ≠ 0) (v w : EuclideanSpace ℝ (Fin 4)) :
    knadsMetric M 0 e Λ x v w =
      -(1 - 2 * M / x 1 + e ^ 2 / x 1 ^ 2 - Λ * x 1 ^ 2 / 3) * (v 0 * w 0) +
        (1 - 2 * M / x 1 + e ^ 2 / x 1 ^ 2 - Λ * x 1 ^ 2 / 3)⁻¹ * (v 1 * w 1) +
        x 1 ^ 2 * (v 2 * w 2 + sin (x 2) ^ 2 * (v 3 * w 3)) := by
  simp only [knadsMetric_apply, knadsAlpha_apply, knadsBeta_apply, knadsDeltaR_zero_rotation hr,
    knadsXi_zero_left, knadsRhoSq_zero_left, knadsDeltaTheta_zero_left,
    div_mul_cancel_left₀ (pow_ne_zero 2 hr)]
  field_simp
  ring

/-! ### The change of coordinates -/

/-- The map `(t, r, θ, φ) ↦ (t + T(r), r, θ, φ + P(r))`. It takes Boyer–Lindquist to Kerr-star
coordinates when `T' = Ξ(r² + a²)/Δ_r` and `P' = Ξa/Δ_r`. -/
def kerrStarChart (T P : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  x + (T (x 1) • EuclideanSpace.single 0 1 + P (x 1) • EuclideanSpace.single 3 1)

@[simp] theorem kerrStarChart_zero (T P : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    kerrStarChart T P x 0 = x 0 + T (x 1) := by
  simp [kerrStarChart]

@[simp] theorem kerrStarChart_one (T P : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    kerrStarChart T P x 1 = x 1 := by simp [kerrStarChart]

@[simp] theorem kerrStarChart_two (T P : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    kerrStarChart T P x 2 = x 2 := by simp [kerrStarChart]

@[simp] theorem kerrStarChart_three (T P : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    kerrStarChart T P x 3 = x 3 + P (x 1) := by
  simp [kerrStarChart]

/-- The change of coordinates is undone by the one with `-T` and `-P` in place of `T` and `P`. -/
@[simp]
theorem kerrStarChart_neg_kerrStarChart (T P : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    kerrStarChart (-T) (-P) (kerrStarChart T P x) = x := by
  ext i
  fin_cases i <;> simp

/-- The change of coordinates undoes the one with `-T` and `-P` in place of `T` and `P`. -/
@[simp]
theorem kerrStarChart_kerrStarChart_neg (T P : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    kerrStarChart T P (kerrStarChart (-T) (-P) x) = x := by
  simpa only [neg_neg] using kerrStarChart_neg_kerrStarChart (-T) (-P) x

/-- The derivative of the change of coordinates is `v ↦ v + dr(v) (T' ∂_t + P' ∂_φ)`. -/
theorem hasFDerivAt_kerrStarChart {T P : ℝ → ℝ} {T' P' : ℝ} (hT : HasDerivAt T T' (x 1))
    (hP : HasDerivAt P P' (x 1)) :
    HasFDerivAt (kerrStarChart T P)
      (.id ℝ _ + (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight
        (T' • EuclideanSpace.single 0 1 + P' • EuclideanSpace.single 3 1)) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1)
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  refine ((hasFDerivAt_id x).add (((hT.comp_hasFDerivAt x h1).smul_const _).add
    ((hP.comp_hasFDerivAt x h1).smul_const _))).congr_fderiv ?_
  ext v i
  fin_cases i <;> simp [mul_comm]

/-- For `T' = Ξ(r² + a²)/Δ_r` and `P' = Ξa/Δ_r`, the derivative of the change of coordinates is
`v ↦ v + (Ξ/Δ_r) dr(v) ((r² + a²) ∂_v + a ∂_{φ_*})`. -/
theorem fderiv_kerrStarChart_apply {T P : ℝ → ℝ}
    (hT : HasDerivAt T (knadsXi a Λ * (x 1 ^ 2 + a ^ 2) / knadsDeltaR M a e Λ (x 1)) (x 1))
    (hP : HasDerivAt P (knadsXi a Λ * a / knadsDeltaR M a e Λ (x 1)) (x 1))
    (v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (kerrStarChart T P) x v =
      v + v 1 • (knadsXi a Λ / knadsDeltaR M a e Λ (x 1)) • knadsCarterVector a x := by
  rw [(hasFDerivAt_kerrStarChart hT hP).fderiv]
  ext i
  fin_cases i <;> simp [-mul_eq_mul_left_iff] <;> ring

/-- The pull-back at a point: the Kerr-star form of `v + (Ξ/Δ_r) dr(v) ((r² + a²) ∂_v + a ∂_{φ_*})`
is the Boyer–Lindquist form of `v`. -/
theorem kerrStarMetric_add_smul_knadsCarterVector (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0)
    (v w : EuclideanSpace ℝ (Fin 4)) :
    kerrStarMetric M a e Λ x
        (v + v 1 • (knadsXi a Λ / knadsDeltaR M a e Λ (x 1)) • knadsCarterVector a x)
        (w + w 1 • (knadsXi a Λ / knadsDeltaR M a e Λ (x 1)) • knadsCarterVector a x) =
      knadsMetric M a e Λ x v w := by
  rw [kerrStarMetric_apply, knadsMetric_apply]
  simp only [map_add, map_smul, knadsAlpha_knadsCarterVector, knadsBeta_knadsCarterVector,
    PiLp.add_apply, PiLp.smul_apply, knadsCarterVector_one, knadsCarterVector_two, smul_eq_mul,
    mul_zero, add_zero]
  field_simp
  ring

/-- **The Kerr-star metric extends the Boyer–Lindquist metric.** Where `Ξ`, `ρ²` and `Δ_r`
do not vanish, the change of coordinates with `T' = Ξ(r² + a²)/Δ_r` and `P' = Ξa/Δ_r` pulls the
Kerr-star form back to the Boyer–Lindquist form. Both forms are Lorentzian if moreover `Ξ > 0` and
`sin θ ≠ 0`. -/
theorem kerrStarMetric_fderiv_kerrStarChart {T P : ℝ → ℝ} (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0)
    (hT : HasDerivAt T (knadsXi a Λ * (x 1 ^ 2 + a ^ 2) / knadsDeltaR M a e Λ (x 1)) (x 1))
    (hP : HasDerivAt P (knadsXi a Λ * a / knadsDeltaR M a e Λ (x 1)) (x 1))
    (v w : EuclideanSpace ℝ (Fin 4)) :
    kerrStarMetric M a e Λ (kerrStarChart T P x) (fderiv ℝ (kerrStarChart T P) x v)
      (fderiv ℝ (kerrStarChart T P) x w) = knadsMetric M a e Λ x v w := by
  rw [fderiv_kerrStarChart_apply hT hP, fderiv_kerrStarChart_apply hT hP,
    kerrStarMetric_congr (kerrStarChart_one T P x) (kerrStarChart_two T P x),
    kerrStarMetric_add_smul_knadsCarterVector hΞ hρ hΔ]

/-- **The potential in Kerr-star coordinates.** The change of coordinates pulls `A_*` back to
`A - (Ξer/Δ_r) dr`, which differs from the Boyer–Lindquist potential `A` by a function of `r` times
`dr`. -/
theorem knadsPotential_fderiv_kerrStarChart {T P : ℝ → ℝ}
    (hT : HasDerivAt T (knadsXi a Λ * (x 1 ^ 2 + a ^ 2) / knadsDeltaR M a e Λ (x 1)) (x 1))
    (hP : HasDerivAt P (knadsXi a Λ * a / knadsDeltaR M a e Λ (x 1)) (x 1))
    (v : EuclideanSpace ℝ (Fin 4)) :
    knadsPotential a e (kerrStarChart T P x) (fderiv ℝ (kerrStarChart T P) x v) =
      knadsPotential a e x v - knadsXi a Λ * e * x 1 / knadsDeltaR M a e Λ (x 1) * v 1 := by
  have hα : knadsAlpha a (kerrStarChart T P x) = knadsAlpha a x := by
    ext w
    simp
  simp only [fderiv_kerrStarChart_apply hT hP, knadsPotential_apply, hα, kerrStarChart_one,
    kerrStarChart_two, map_add, map_smul, knadsAlpha_knadsCarterVector, smul_eq_mul]
  by_cases hρ : knadsRhoSq a (x 1) (x 2) = 0
  · have hr : x 1 = 0 := by
      rw [knadsRhoSq_def] at hρ
      nlinarith [sq_nonneg (x 1), sq_nonneg (a * cos (x 2))]
    simp [hr]
  · field

/-! ### The signature and the determinant -/

/-- The derivative of the change of coordinates to Kerr-star coordinates, a transvection, is an
isometry from the Boyer–Lindquist form to the Kerr-star form. -/
def knadsMetricIsometryEquiv (hΞ : knadsXi a Λ ≠ 0) (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0)
    (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0) :
    (knadsMetric M a e Λ x).toBilinForm.IsometryEquiv (kerrStarMetric M a e Λ x).toBilinForm where
  toLinearEquiv := LinearEquiv.transvection
    (f := (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).toLinearMap)
    (v := (knadsXi a Λ / knadsDeltaR M a e Λ (x 1)) • knadsCarterVector a x) (by simp)
  map_app' v w := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.transvection.apply,
      LinearEquiv.transvection.coe_toLinearMap, ContinuousLinearMap.coe_coe, PiLp.proj_apply,
      ContinuousLinearMap.toBilinForm_apply]
    exact kerrStarMetric_add_smul_knadsCarterVector hΞ hρ hΔ v w

/-- The isometry `knadsMetricIsometryEquiv` is `v ↦ v + (Ξ/Δ_r) dr(v) ((r² + a²) ∂_v + a ∂_{φ_*})`,
as in `fderiv_kerrStarChart_apply`. -/
@[simp]
theorem knadsMetricIsometryEquiv_apply (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0)
    (v : EuclideanSpace ℝ (Fin 4)) :
    knadsMetricIsometryEquiv hΞ hρ hΔ v =
      v + v 1 • (knadsXi a Λ / knadsDeltaR M a e Λ (x 1)) • knadsCarterVector a x :=
  -- An isometry is applied through its underlying linear equivalence, by definition.
  LinearMap.transvection.apply ..

/-- **The Boyer–Lindquist metric is Lorentzian** where `Ξ`, `ρ²`, `Δ_r` and `sin θ` do not vanish
and `Δ_θ > 0`, so on both sides of every zero of `Δ_r`. If `Ξ > 0`, then `Δ_θ > 0` everywhere. -/
theorem isLorentzian_toBilinForm_knadsMetric (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0)
    (hΔθ : 0 < knadsDeltaTheta a Λ (x 2)) (hθ : sin (x 2) ≠ 0) :
    (knadsMetric M a e Λ x).toBilinForm.IsLorentzian :=
  (knadsMetricIsometryEquiv hΞ hρ hΔ).isLorentzian_iff.mp
    (isLorentzian_toBilinForm_kerrStarMetric hΞ hρ hΔθ hθ)

/-- **The determinant of the Boyer–Lindquist metric** in the coordinates `(t, r, θ, φ)` is
`-ρ⁴ sin² θ/Ξ⁴` where `Δ_r` and `Δ_θ` do not vanish, the same as for the Kerr-star metric. -/
theorem det_toMatrix_knadsMetric (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0)
    (hθ : knadsDeltaTheta a Λ (x 2) ≠ 0) :
    ((knadsMetric M a e Λ x).toBilinForm.toMatrix
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).det =
      -(knadsRhoSq a (x 1) (x 2) ^ 2 * sin (x 2) ^ 2 / knadsXi a Λ ^ 4) := by
  rw [det_toMatrix_of_eq_knadsCoframe (a := a) (x := x)
    (A := knadsDeltaR M a e Λ (x 1) / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2)))
    (X := 0) (R := knadsRhoSq a (x 1) (x 2) / knadsDeltaR M a e Λ (x 1))
    (T := knadsRhoSq a (x 1) (x 2) / knadsDeltaTheta a Λ (x 2))
    (B := knadsDeltaTheta a Λ (x 2) * sin (x 2) ^ 2 /
      (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2))) fun v w ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply, knadsMetric_apply, zero_mul, add_zero]]
  rw [zero_pow two_ne_zero, add_zero]
  field

/-- **The Boyer–Lindquist form is nondegenerate exactly where `Ξ`, `ρ²`, `Δ_r`, `Δ_θ` and `sin θ` do
not vanish.** At a zero of `Ξ`, `ρ²`, `Δ_r` or `Δ_θ` a coefficient with that denominator is `0` by
the convention for division. On the axis `sin θ = 0` the coefficient `Δ_θ sin² θ/(Ξ²ρ²)` of `β²`
vanishes. -/
theorem nondegenerate_toBilinForm_knadsMetric_iff :
    (knadsMetric M a e Λ x).toBilinForm.Nondegenerate ↔
      knadsXi a Λ ≠ 0 ∧ knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧
        knadsDeltaTheta a Λ (x 2) ≠ 0 ∧ sin (x 2) ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hΞ, hρ, hΔ, hΔθ, hθ⟩ ↦ ?_⟩
  · -- A vanishing factor puts `∂_r`, `∂_θ` or `a sin² θ ∂_t + ∂_φ` in the kernel.
    have h1 := mt (h.1 (EuclideanSpace.single 1 1)) (by simp)
    have h2 := mt (h.1 (EuclideanSpace.single 2 1)) (by simp)
    have h3 := mt (h.1 (knadsCarterAngularVector a x)) fun h0 ↦ by simpa using congr($h0 3)
    simp only [ContinuousLinearMap.toBilinForm_apply, knadsMetric_apply] at h1 h2 h3
    refine ⟨fun h0 ↦ h3 ?_, fun h0 ↦ h1 ?_, fun h0 ↦ h1 ?_, fun h0 ↦ h2 ?_, fun h0 ↦ h3 ?_⟩ <;>
      intro w <;> simp [h0]
  · refine LinearMap.BilinForm.Nondegenerate.of_det_ne_zero _
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ?_
    rw [det_toMatrix_knadsMetric hΔ hΔθ, neg_ne_zero]
    positivity

/-! ### The Lorentzian metric on an open set -/

/-- The Boyer–Lindquist metric is analytic where `ρ²`, `Δ_r` and `Δ_θ` do not vanish. -/
theorem contDiffOn_knadsMetric {k : ℕ∞ω} {s : Set (EuclideanSpace ℝ (Fin 4))}
    (hs : ∀ x ∈ s, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧
      knadsDeltaTheta a Λ (x 2) ≠ 0) :
    ContDiffOn ℝ k (knadsMetric M a e Λ) s := by
  have hα : ContDiffOn ℝ k (fun x ↦ (1 / knadsXi a Λ) • knadsAlpha a x) s :=
    (contDiff_knadsAlpha.const_smul _).contDiffOn
  have hc (c : ℝ) : ContDiffOn ℝ k (fun _ : EuclideanSpace ℝ (Fin 4) ↦
    c • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) s := contDiffOn_const
  have h1 : ContDiffOn ℝ k (fun x ↦ (knadsRhoSq a (x 1) (x 2) / knadsDeltaR M a e Λ (x 1)) •
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) s :=
    (ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx ↦ (hs x hx).2.1).smul contDiffOn_const
  -- Only the terms in `dr` differ from the Kerr-star metric.
  refine (((contDiffOn_kerrStarMetric (M := M) (e := e) fun x hx ↦
    ⟨(hs x hx).1, (hs x hx).2.2⟩).sub ((hα.smulRight (hc 1)).add ((hc (1 / knadsXi a Λ)).smulRight
      (contDiff_knadsAlpha (a := a)).contDiffOn))).add (h1.smulRight (hc 1))).congr fun x _ ↦ ?_
  ext v w
  simp only [knadsMetric_apply, kerrStarMetric_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul]
  ring

/-- **The Kerr–Newman–(anti-)de Sitter metric in Boyer–Lindquist coordinates**: for `Ξ > 0`, the
Lorentzian metric `knadsMetric` on an open subset of `{ρ² ≠ 0, Δ_r ≠ 0, sin θ ≠ 0}` of `ℝ⁴`. It has
every class `C^k`, including the analytic one. -/
def knadsLorentzianMetric (U : Opens (EuclideanSpace ℝ (Fin 4))) (M a e Λ : ℝ)
    (hΞ : 0 < knadsXi a Λ)
    (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧ sin (x 2) ≠ 0)
    (k : ℕ∞ω := ∞) : LorentzianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k :=
  .ofContDiffOn U (knadsMetric M a e Λ)
    (contDiffOn_knadsMetric fun x hx ↦
      ⟨(hU x hx).1, (hU x hx).2.1, (knadsDeltaTheta_pos hΞ _).ne'⟩)
    fun x hx ↦ isLorentzian_toBilinForm_knadsMetric hΞ.ne' (hU x hx).1 (hU x hx).2.1
      (knadsDeltaTheta_pos hΞ _) (hU x hx).2.2

/-- The defining formula of `knadsLorentzianMetric`. -/
theorem knadsLorentzianMetric_def {U : Opens (EuclideanSpace ℝ (Fin 4))} {k : ℕ∞ω}
    (hΞ : 0 < knadsXi a Λ)
    (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧ sin (x 2) ≠ 0) :
    knadsLorentzianMetric U M a e Λ hΞ hU k = .ofContDiffOn U (knadsMetric M a e Λ)
      (contDiffOn_knadsMetric fun x hx ↦
        ⟨(hU x hx).1, (hU x hx).2.1, (knadsDeltaTheta_pos hΞ _).ne'⟩)
      fun x hx ↦ isLorentzian_toBilinForm_knadsMetric hΞ.ne' (hU x hx).1 (hU x hx).2.1
        (knadsDeltaTheta_pos hΞ _) (hU x hx).2.2 :=
  (rfl)

/-- The Lorentzian metric `knadsLorentzianMetric` pairs tangent vectors by `knadsMetric`. -/
@[simp]
theorem knadsLorentzianMetric_apply {U : Opens (EuclideanSpace ℝ (Fin 4))} {k : ℕ∞ω}
    (hΞ : 0 < knadsXi a Λ)
    (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧ sin (x 2) ≠ 0)
    (x : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    knadsLorentzianMetric U M a e Λ hΞ hU k x v w = knadsMetric M a e Λ x v w :=
  LorentzianMetric.ofContDiffOn_apply ..

/-- At each point the Lorentzian metric `knadsLorentzianMetric` is the bilinear form `knadsMetric`.
The two sides have the same type because the tangent space at a point of `U` is the model space `ℝ⁴`
by definition. -/
theorem knadsLorentzianMetric_eq_knadsMetric {U : Opens (EuclideanSpace ℝ (Fin 4))} {k : ℕ∞ω}
    (hΞ : 0 < knadsXi a Λ)
    (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧ sin (x 2) ≠ 0)
    (x : U) : knadsLorentzianMetric U M a e Λ hΞ hU k x = knadsMetric M a e Λ x := by
  ext v w
  exact knadsLorentzianMetric_apply hΞ hU x v w

end TauCeti.Manifold
