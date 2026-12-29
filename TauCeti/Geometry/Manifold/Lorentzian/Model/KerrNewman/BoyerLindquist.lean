/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.KerrStar
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The Kerr–Newman–(anti-)de Sitter metric in Boyer–Lindquist coordinates

In Boyer–Lindquist coordinates `(t, r, θ, φ)` on `ℝ⁴` the Kerr–Newman–(anti-)de Sitter metric is

`g = -(Δ_r/(Ξ²ρ²)) α² + ρ² (dr²/Δ_r + dθ²/Δ_θ) + (Δ_θ sin² θ/(Ξ²ρ²)) β²`,

with the coefficients and covectors of
`TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.Coframe`. It is defined away from the zeros
of `Δ_r`. If `T' = Ξ(r² + a²)/Δ_r` and `P' = Ξa/Δ_r`, the change of coordinates
`(t, r, θ, φ) ↦ (t + T(r), r, θ, φ + P(r))` pulls the Kerr-star metric back to `g`. Its derivative
is an isomorphism, so `g` is Lorentzian like the Kerr-star metric, whatever the sign of `Δ_r`. The
Kerr-star metric is therefore an extension of `g` across the zeros of `Δ_r`.

## Main definitions

* `TauCeti.Manifold.knadsMetric`: the field of bilinear forms `g` on `ℝ⁴`.
* `TauCeti.Manifold.knadsLorentzianMetric`: the Lorentzian metric `g` on an open subset of
  `{ρ² ≠ 0, Δ_r ≠ 0, sin θ ≠ 0}`.
* `TauCeti.Manifold.kerrStarChart`: the map `(t, r, θ, φ) ↦ (t + T(r), r, θ, φ + P(r))`.

## Main results

* `TauCeti.Manifold.kerrStarMetric_fderiv_kerrStarChart`: this map pulls the Kerr-star metric back
  to the Boyer–Lindquist metric.
* `TauCeti.Manifold.knadsPotential_fderiv_kerrStarChart`: it pulls the potential back to the
  Boyer–Lindquist one up to the closed form `(Ξer/Δ_r) dr`.
* `TauCeti.Manifold.isLorentzian_toBilinForm_knadsMetric` and
  `TauCeti.Manifold.det_toMatrix_knadsMetric`: `g` is Lorentzian, with `det g = -ρ⁴ sin² θ/Ξ⁴`.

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

/-- **The Reissner–Nordström–(anti-)de Sitter metric.** Without rotation the Boyer–Lindquist metric
is `-D dt² + D⁻¹ dr² + r² (dθ² + sin² θ dφ²)` with `D = 1 - 2M/r + e²/r² - Λr²/3`. -/
theorem knadsMetric_zero_apply (hr : x 1 ≠ 0) (v w : EuclideanSpace ℝ (Fin 4)) :
    knadsMetric M 0 e Λ x v w =
      -(1 - 2 * M / x 1 + e ^ 2 / x 1 ^ 2 - Λ * x 1 ^ 2 / 3) * (v 0 * w 0) +
        (1 - 2 * M / x 1 + e ^ 2 / x 1 ^ 2 - Λ * x 1 ^ 2 / 3)⁻¹ * (v 1 * w 1) +
        x 1 ^ 2 * (v 2 * w 2 + sin (x 2) ^ 2 * (v 3 * w 3)) := by
  simp only [knadsMetric_apply, knadsAlpha_apply, knadsBeta_apply, knadsDeltaR_zero hr,
    knadsXi_zero_left, knadsRhoSq_zero, knadsDeltaTheta_zero_left,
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
theorem kerrStarChart_neg_kerrStarChart (T P : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    kerrStarChart (-T) (-P) (kerrStarChart T P x) = x := by
  ext i
  fin_cases i <;> simp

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
private theorem kerrStarMetric_add_smul_knadsCarterVector (hΞ : knadsXi a Λ ≠ 0)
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

/-- **The Kerr-star metric extends the Boyer–Lindquist metric.** Where `Δ_r ≠ 0`, the change of
coordinates with `T' = Ξ(r² + a²)/Δ_r` and `P' = Ξa/Δ_r` pulls the Kerr-star metric back to the
Boyer–Lindquist metric. -/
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
  have hα (w : EuclideanSpace ℝ (Fin 4)) :
      knadsAlpha a (kerrStarChart T P x) w = knadsAlpha a x w := by simp
  rw [fderiv_kerrStarChart_apply hT hP, knadsPotential_apply, knadsPotential_apply, hα,
    kerrStarChart_one, kerrStarChart_two, map_add, map_smul, map_smul,
    knadsAlpha_knadsCarterVector, smul_eq_mul, smul_eq_mul]
  by_cases hρ : knadsRhoSq a (x 1) (x 2) = 0
  · have hr : x 1 = 0 := by
      rw [knadsRhoSq_def] at hρ
      nlinarith [sq_nonneg (x 1), sq_nonneg (a * cos (x 2))]
    simp [hr]
  · field

/-! ### The signature and the determinant -/

/-- The derivative of the change of coordinates to Kerr-star coordinates, a transvection, is an
isometry from the Boyer–Lindquist form to the Kerr-star form. -/
private def knadsIsometryEquiv (hΞ : knadsXi a Λ ≠ 0) (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0)
    (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0) :
    (knadsMetric M a e Λ x).toBilinForm.IsometryEquiv (kerrStarMetric M a e Λ x).toBilinForm where
  toLinearEquiv := LinearEquiv.transvection
    (f := (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).toLinearMap)
    (v := (knadsXi a Λ / knadsDeltaR M a e Λ (x 1)) • knadsCarterVector a x) (by simp)
  map_app' := kerrStarMetric_add_smul_knadsCarterVector hΞ hρ hΔ

/-- **The Boyer–Lindquist metric is Lorentzian** on both sides of every zero of `Δ_r`. -/
theorem isLorentzian_toBilinForm_knadsMetric (hΞ : 0 < knadsXi a Λ)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0)
    (hθ : sin (x 2) ≠ 0) : (knadsMetric M a e Λ x).toBilinForm.IsLorentzian :=
  (knadsIsometryEquiv hΞ.ne' hρ hΔ).isLorentzian_iff.mp
    (isLorentzian_toBilinForm_kerrStarMetric hΞ hρ hθ)

/-- The Gram matrix of `-A α² + R dr² + T dθ² + B β²`, for covectors `α = dt - p dφ` and
`β = a dt - q dφ`, in the coordinates `(t, r, θ, φ)`. -/
private def diagonalCoframeMatrix (A R T B a p q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-A + B * (a * a), 0, 0, A * p - B * a * q; 0, R, 0, 0; 0, 0, T, 0;
    A * p - B * a * q, 0, 0, -(A * p ^ 2) + B * q ^ 2]

private theorem det_diagonalCoframeMatrix (A R T B a p q : ℝ) :
    (diagonalCoframeMatrix A R T B a p q).det = -(A * R * T * B * (q - a * p) ^ 2) := by
  simp [diagonalCoframeMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- **The determinant of the Boyer–Lindquist metric** in the coordinates `(t, r, θ, φ)` is
`-ρ⁴ sin² θ/Ξ⁴`, the same as for the Kerr-star metric. -/
theorem det_toMatrix_knadsMetric (hΔ : knadsDeltaR M a e Λ (x 1) ≠ 0)
    (hθ : knadsDeltaTheta a Λ (x 2) ≠ 0) :
    ((knadsMetric M a e Λ x).toBilinForm.toMatrix
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).det =
      -(knadsRhoSq a (x 1) (x 2) ^ 2 * sin (x 2) ^ 2 / knadsXi a Λ ^ 4) := by
  have hG : (knadsMetric M a e Λ x).toBilinForm.toMatrix
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis = diagonalCoframeMatrix
        (knadsDeltaR M a e Λ (x 1) / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2)))
        (knadsRhoSq a (x 1) (x 2) / knadsDeltaR M a e Λ (x 1))
        (knadsRhoSq a (x 1) (x 2) / knadsDeltaTheta a Λ (x 2))
        (knadsDeltaTheta a Λ (x 2) * sin (x 2) ^ 2 / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2)))
        a (a * sin (x 2) ^ 2) (x 1 ^ 2 + a ^ 2) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
      knadsMetric_apply]
    fin_cases i <;> fin_cases j <;> simp [diagonalCoframeMatrix] <;> ring
  have hq : x 1 ^ 2 + a ^ 2 - a * (a * sin (x 2) ^ 2) = knadsRhoSq a (x 1) (x 2) := by
    linear_combination sq_add_sq_eq_knadsRhoSq_add a (x 1) (x 2)
  rw [hG, det_diagonalCoframeMatrix, hq]
  field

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
    (contDiff_knadsRhoSq.contDiffOn.div (contDiff_knadsDeltaR M e Λ).contDiffOn
      fun x hx ↦ (hs x hx).2.1).smul contDiffOn_const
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
    fun x hx ↦ isLorentzian_toBilinForm_knadsMetric hΞ (hU x hx).1 (hU x hx).2.1 (hU x hx).2.2

/-- The Lorentzian metric `knadsLorentzianMetric` pairs tangent vectors by `knadsMetric`. -/
@[simp]
theorem knadsLorentzianMetric_apply {U : Opens (EuclideanSpace ℝ (Fin 4))} {k : ℕ∞ω}
    (hΞ : 0 < knadsXi a Λ)
    (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧ sin (x 2) ≠ 0)
    (x : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    knadsLorentzianMetric U M a e Λ hΞ hU k x v w = knadsMetric M a e Λ x v w :=
  LorentzianMetric.ofContDiffOn_apply ..

end TauCeti.Manifold
