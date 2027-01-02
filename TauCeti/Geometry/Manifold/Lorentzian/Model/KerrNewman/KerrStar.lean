/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.Coframe
public import TauCeti.Geometry.Manifold.Lorentzian.Null.Hypersurface
public import TauCeti.Geometry.Manifold.Lorentzian.Restriction
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The Kerr–Newman–(anti-)de Sitter metric in Kerr-star coordinates

In ingoing Kerr-star coordinates `(v, r, θ, φ_*)` on `ℝ⁴` the Kerr–Newman–(anti-)de Sitter metric is

`g_* = -(Δ_r/(Ξ²ρ²)) α_*² + (2/Ξ) α_* dr + (ρ²/Δ_θ) dθ² + (Δ_θ sin² θ/(Ξ²ρ²)) β_*²`,

with the coefficients and covectors of
`TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.Coframe`. No coefficient is divided by `Δ_r`.
So, for `Ξ > 0`, this is an analytic Lorentzian metric wherever `ρ² ≠ 0` and `sin θ ≠ 0`, across
every zero of `Δ_r`, whether the zero is simple or not. Its inverse satisfies
`g_*⁻¹(dr, dr) = Δ_r/ρ²`. So a hypersurface of that region on which `r` is constant is null exactly
when `r` is a zero of `Δ_r` there: these are the horizons. The coordinates degenerate on the axis
`sin θ = 0`, which is excluded here.

For `a = e = Λ = 0` this is the ingoing Eddington–Finkelstein form
`-(1 - 2M/r) dv² + 2 dv dr + r² (dθ² + sin² θ dφ²)` of the Schwarzschild metric.

## Main definitions

* `TauCeti.Manifold.kerrStarMetric`: the field of bilinear forms `g_*` on `ℝ⁴`.
* `TauCeti.Manifold.kerrStarScaledGradient`: the vector `Ξ ((r² + a²) ∂_v + a ∂_{φ_*}) + Δ_r ∂_r`,
  which is `ρ²` times the gradient of `r`.
* `TauCeti.Manifold.kerrStarLorentzianMetric`: the Lorentzian metric `g_*` on an open subset of
  `{ρ² ≠ 0, sin θ ≠ 0}`.
* `TauCeti.Manifold.kerrStarTimeOrientation`: its time orientation, for which `-∂_r` is
  future-directed.

## Main results

* `TauCeti.Manifold.isLorentzian_toBilinForm_kerrStarMetric`: `g_*` is Lorentzian where
  `Ξ`, `ρ²` and `sin θ` do not vanish and `Δ_θ > 0`.
* `TauCeti.Manifold.det_toMatrix_kerrStarMetric`: `det g_* = -ρ⁴ sin² θ/Ξ⁴` where `Δ_θ ≠ 0`.
* `TauCeti.Manifold.kerrStarMetric_kerrStarScaledGradient_apply` and
  `TauCeti.Manifold.kerrStarMetric_inverse_dr`: the pairing with `kerrStarScaledGradient` is
  `ρ² dr`, and the gradient of `r` is `ρ⁻²` times this vector.
* `TauCeti.Manifold.kerrStarMetric_inverse_dr_dr`: `g_*⁻¹(dr, dr) = Δ_r/ρ²`.
* `TauCeti.Manifold.isNullHypersurface_kerrStarLorentzianMetric_iff`: the horizons are the null
  hypersurfaces among the level sets of `r`.
* `TauCeti.Manifold.isFutureCausal_kerrStarTimeOrientation_neg_single_one` and
  `TauCeti.Manifold.isFutureCausal_kerrStarTimeOrientation_knadsCarterVector_iff`: the
  future-directed vectors `-∂_r` and, where `Δ_r ≥ 0`, `(r² + a²) ∂_v + a ∂_{φ_*}`.
* `TauCeti.Manifold.apply_one_nonpos_of_isFutureCausal_kerrStarTimeOrientation` and
  `TauCeti.Manifold.apply_one_neg_of_isFutureCausal_kerrStarTimeOrientation`: a future-directed
  causal vector `v` has `dr(v) ≤ 0` where `Δ_r ≤ 0`, in particular on the horizons, and `dr(v) < 0`
  where `Δ_r < 0`.

## References

* P. Hintz, *Non-linear stability of the Kerr–Newman–de Sitter family of charged black holes*,
  Ann. PDE **4** (2018), §3.2.
* B. O'Neill, *The Geometry of Kerr Black Holes*, A K Peters (1995), §2.5 (Kerr-star coordinates).
-/

public section

noncomputable section

open Module Real TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

/-! ### The bilinear form at a point -/

/-- The **ingoing Kerr-star form of the Kerr–Newman–(anti-)de Sitter metric** at the point
`x = (v, r, θ, φ_*)`:
`-(Δ_r/(Ξ²ρ²)) α_*² + (2/Ξ) α_* dr + (ρ²/Δ_θ) dθ² + (Δ_θ sin² θ/(Ξ²ρ²)) β_*²`, where `α_* dr` is the
symmetric product. -/
def kerrStarMetric (M a e Λ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (-(knadsDeltaR M a e Λ (x 1) / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2))) •
      knadsAlpha a x).smulRight (knadsAlpha a x) +
    (((1 / knadsXi a Λ) • knadsAlpha a x).smulRight (EuclideanSpace.proj 1) +
      ((1 / knadsXi a Λ) • EuclideanSpace.proj 1).smulRight (knadsAlpha a x)) +
    ((knadsRhoSq a (x 1) (x 2) / knadsDeltaTheta a Λ (x 2)) •
      EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2) +
    ((knadsDeltaTheta a Λ (x 2) * sin (x 2) ^ 2 / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2))) •
      knadsBeta a x).smulRight (knadsBeta a x)

variable {M a e Λ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}

variable (M a e Λ x) in
/-- The Kerr-star metric evaluated on two vectors. -/
theorem kerrStarMetric_apply (v w : EuclideanSpace ℝ (Fin 4)) :
    kerrStarMetric M a e Λ x v w =
      -(knadsDeltaR M a e Λ (x 1) / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2))) *
          (knadsAlpha a x v * knadsAlpha a x w) +
        1 / knadsXi a Λ * (knadsAlpha a x v * w 1 + v 1 * knadsAlpha a x w) +
        knadsRhoSq a (x 1) (x 2) / knadsDeltaTheta a Λ (x 2) * (v 2 * w 2) +
        knadsDeltaTheta a Λ (x 2) * sin (x 2) ^ 2 / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2)) *
          (knadsBeta a x v * knadsBeta a x w) := by
  simp only [kerrStarMetric, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, smul_eq_mul]
  ring

/-- The components of the Kerr-star metric depend only on `r` and `θ`: they do not change under
translations of the coordinates `v` and `φ_*`. -/
theorem kerrStarMetric_congr {y : EuclideanSpace ℝ (Fin 4)} (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    kerrStarMetric M a e Λ x = kerrStarMetric M a e Λ y := by
  ext v w
  simp only [kerrStarMetric_apply, knadsAlpha_apply, knadsBeta_apply, h1, h2]

/-- **The Reissner–Nordström–(anti-)de Sitter metric in ingoing Eddington–Finkelstein form.**
Without rotation the Kerr-star metric is `-D dv² + 2 dv dr + r² (dθ² + sin² θ dφ²)` with
`D = 1 - 2M/r + e²/r² - Λr²/3`. -/
theorem kerrStarMetric_zero_rotation_apply (hr : x 1 ≠ 0) (v w : EuclideanSpace ℝ (Fin 4)) :
    kerrStarMetric M 0 e Λ x v w =
      -(1 - 2 * M / x 1 + e ^ 2 / x 1 ^ 2 - Λ * x 1 ^ 2 / 3) * (v 0 * w 0) +
        (v 0 * w 1 + v 1 * w 0) + x 1 ^ 2 * (v 2 * w 2 + sin (x 2) ^ 2 * (v 3 * w 3)) := by
  simp only [kerrStarMetric_apply, knadsAlpha_apply, knadsBeta_apply, knadsDeltaR_zero_rotation hr,
    knadsXi_zero_left, knadsRhoSq_zero_left, knadsDeltaTheta_zero_left]
  field_simp
  ring

/-- The Kerr-star metric is symmetric. -/
theorem isSymm_toBilinForm_kerrStarMetric : (kerrStarMetric M a e Λ x).toBilinForm.IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, kerrStarMetric_apply]
  ring

variable (M a e Λ x) in
/-- Pairing with `∂_r` is `Ξ⁻¹ α_*`. In particular `∂_r` is null. -/
@[simp]
theorem kerrStarMetric_single_one_apply (w : EuclideanSpace ℝ (Fin 4)) :
    kerrStarMetric M a e Λ x (EuclideanSpace.single 1 1) w = knadsAlpha a x w / knadsXi a Λ := by
  simp [kerrStarMetric_apply]
  ring

/-- Where `ρ² ≠ 0`, pairing with `(r² + a²) ∂_v + a ∂_{φ_*}` is `(ρ²/Ξ) dr - (Δ_r/Ξ²) α_*`. At a
zero of `Δ_r` it is a multiple of `dr`. -/
theorem kerrStarMetric_knadsCarterVector_apply (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0)
    (w : EuclideanSpace ℝ (Fin 4)) :
    kerrStarMetric M a e Λ x (knadsCarterVector a x) w =
      knadsRhoSq a (x 1) (x 2) / knadsXi a Λ * w 1 -
        knadsDeltaR M a e Λ (x 1) / knadsXi a Λ ^ 2 * knadsAlpha a x w := by
  rw [kerrStarMetric_apply, knadsAlpha_knadsCarterVector, knadsBeta_knadsCarterVector,
    knadsCarterVector_one, knadsCarterVector_two]
  field

/-! ### The timelike field and the signature -/

variable (M a e Λ x) in
/-- The vector `(r² + a²) ∂_v + a ∂_{φ_*} - Ξ⁻¹(1 + Δ_r²) ∂_r`, timelike for the Kerr-star metric
where `Ξ ≠ 0` and `ρ² ≠ 0`, whatever the sign of `Δ_r`. -/
def kerrStarTimeVector : EuclideanSpace ℝ (Fin 4) :=
  knadsCarterVector a x -
    ((1 + knadsDeltaR M a e Λ (x 1) ^ 2) / knadsXi a Λ) • EuclideanSpace.single 1 1

variable (M a e Λ x) in
/-- The defining formula of `kerrStarTimeVector`. -/
theorem kerrStarTimeVector_def : kerrStarTimeVector M a e Λ x = knadsCarterVector a x -
    ((1 + knadsDeltaR M a e Λ (x 1) ^ 2) / knadsXi a Λ) • EuclideanSpace.single 1 1 :=
  (rfl)

/-- The components of `kerrStarTimeVector` depend only on `r`. -/
theorem kerrStarTimeVector_congr {y : EuclideanSpace ℝ (Fin 4)} (h1 : x 1 = y 1) :
    kerrStarTimeVector M a e Λ x = kerrStarTimeVector M a e Λ y := by
  have hK : knadsCarterVector a x = knadsCarterVector a y := by
    ext i
    fin_cases i <;> simp [h1]
  rw [kerrStarTimeVector_def, kerrStarTimeVector_def, hK, h1]

/-- The pairing with the field `kerrStarTimeVector`, where `ρ² ≠ 0`. -/
theorem kerrStarMetric_kerrStarTimeVector_apply (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0)
    (w : EuclideanSpace ℝ (Fin 4)) :
    kerrStarMetric M a e Λ x (kerrStarTimeVector M a e Λ x) w =
      knadsRhoSq a (x 1) (x 2) / knadsXi a Λ * w 1 -
        (knadsDeltaR M a e Λ (x 1) + 1 + knadsDeltaR M a e Λ (x 1) ^ 2) / knadsXi a Λ ^ 2 *
          knadsAlpha a x w := by
  rw [kerrStarTimeVector_def, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    kerrStarMetric_knadsCarterVector_apply hρ, kerrStarMetric_single_one_apply]
  ring

/-- The square of `kerrStarTimeVector` is `-(ρ²/Ξ²)(Δ_r + 2(1 + Δ_r²))`. -/
theorem kerrStarMetric_kerrStarTimeVector_self :
    kerrStarMetric M a e Λ x (kerrStarTimeVector M a e Λ x) (kerrStarTimeVector M a e Λ x) =
      -(knadsRhoSq a (x 1) (x 2) / knadsXi a Λ ^ 2 *
        (knadsDeltaR M a e Λ (x 1) + 2 * (1 + knadsDeltaR M a e Λ (x 1) ^ 2))) := by
  have h1 : kerrStarTimeVector M a e Λ x 1 =
      -((1 + knadsDeltaR M a e Λ (x 1) ^ 2) / knadsXi a Λ) := by
    simp [kerrStarTimeVector_def]
  have hα : knadsAlpha a x (kerrStarTimeVector M a e Λ x) = knadsRhoSq a (x 1) (x 2) := by
    rw [kerrStarTimeVector_def, map_sub, map_smul, knadsAlpha_knadsCarterVector]
    simp
  by_cases hρ : knadsRhoSq a (x 1) (x 2) = 0
  · rw [kerrStarMetric_apply, hα]
    simp [hρ]
  · rw [kerrStarMetric_kerrStarTimeVector_apply hρ, h1, hα]
    ring

/-- The field `kerrStarTimeVector` is timelike for the Kerr-star metric where `Ξ ≠ 0` and
`ρ² ≠ 0`. -/
theorem isTimelike_kerrStarTimeVector (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) :
    (kerrStarMetric M a e Λ x).toBilinForm.IsTimelike (kerrStarTimeVector M a e Λ x) := by
  rw [LinearMap.BilinForm.isTimelike_iff, ContinuousLinearMap.toBilinForm_apply,
    kerrStarMetric_kerrStarTimeVector_self, neg_lt_zero]
  have hρ' := (knadsRhoSq_nonneg a (x 1) (x 2)).lt_of_ne' hρ
  exact mul_pos (by positivity) (by nlinarith [sq_nonneg (knadsDeltaR M a e Λ (x 1) + 1)])

/-- On the orthogonal complement of `kerrStarTimeVector` the Kerr-star metric is the weighted sum of
squares `((Δ_r + 2(1 + Δ_r²)) α_*² + Δ_θ sin² θ β_*²)/(Ξ²ρ²) + (ρ²/Δ_θ) dθ²`. The weights are
nonnegative where `Δ_θ > 0`. -/
private theorem kerrStarMetric_self_of_orthogonal (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) {w : EuclideanSpace ℝ (Fin 4)}
    (hw : kerrStarMetric M a e Λ x (kerrStarTimeVector M a e Λ x) w = 0) :
    w 1 = (knadsDeltaR M a e Λ (x 1) + 1 + knadsDeltaR M a e Λ (x 1) ^ 2) * knadsAlpha a x w /
        (knadsXi a Λ * knadsRhoSq a (x 1) (x 2)) ∧
      kerrStarMetric M a e Λ x w w =
        (knadsDeltaR M a e Λ (x 1) + 2 * (1 + knadsDeltaR M a e Λ (x 1) ^ 2)) *
            knadsAlpha a x w ^ 2 / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2)) +
          knadsRhoSq a (x 1) (x 2) / knadsDeltaTheta a Λ (x 2) * w 2 ^ 2 +
          knadsDeltaTheta a Λ (x 2) * (sin (x 2) * knadsBeta a x w) ^ 2 /
            (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2)) := by
  have h1 : w 1 = (knadsDeltaR M a e Λ (x 1) + 1 + knadsDeltaR M a e Λ (x 1) ^ 2) *
      knadsAlpha a x w / (knadsXi a Λ * knadsRhoSq a (x 1) (x 2)) := by
    rw [kerrStarMetric_kerrStarTimeVector_apply hρ] at hw
    field_simp at hw ⊢
    linear_combination hw
  refine ⟨h1, ?_⟩
  rw [kerrStarMetric_apply, h1]
  field_simp
  ring

/-- **The Kerr-star metric is Lorentzian** where `Ξ`, `ρ²` and `sin θ` do not vanish and `Δ_θ > 0`,
with no condition on `Δ_r`: it extends across the horizons. If `Ξ > 0`, then `Δ_θ > 0`
everywhere. -/
theorem isLorentzian_toBilinForm_kerrStarMetric (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) (hΔ : 0 < knadsDeltaTheta a Λ (x 2))
    (hθ : sin (x 2) ≠ 0) :
    (kerrStarMetric M a e Λ x).toBilinForm.IsLorentzian := by
  refine LinearMap.BilinForm.isLorentzian_iff_exists_apply_self_neg.mpr
    ⟨isSymm_toBilinForm_kerrStarMetric, _,
      LinearMap.BilinForm.isTimelike_iff.mp (isTimelike_kerrStarTimeVector hΞ hρ),
      fun w hw hw0 ↦ ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply] at hw ⊢
  obtain ⟨h1, h⟩ := kerrStarMetric_self_of_orthogonal hΞ hρ hw
  have hρ' := (knadsRhoSq_nonneg a (x 1) (x 2)).lt_of_ne' hρ
  have hD : 0 < knadsDeltaR M a e Λ (x 1) + 2 * (1 + knadsDeltaR M a e Λ (x 1) ^ 2) := by
    nlinarith [sq_nonneg (knadsDeltaR M a e Λ (x 1) + 1)]
  rw [h]
  -- The three squares vanish together only at `w = 0`.
  by_cases hα : knadsAlpha a x w = 0
  · by_cases h2 : w 2 = 0
    · have hβ : knadsBeta a x w ≠ 0 := fun hβ ↦ hw0 <|
        eq_zero_of_knadsAlpha_eq_zero_of_knadsBeta_eq_zero hρ hα (by simp [h1, hα]) h2 hβ
      positivity
    · positivity
  · positivity

/-- **The determinant of the Kerr-star metric** in the coordinates `(v, r, θ, φ_*)` is
`-ρ⁴ sin² θ/Ξ⁴` where `Δ_θ ≠ 0`. -/
theorem det_toMatrix_kerrStarMetric (hθ : knadsDeltaTheta a Λ (x 2) ≠ 0) :
    ((kerrStarMetric M a e Λ x).toBilinForm.toMatrix
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).det =
      -(knadsRhoSq a (x 1) (x 2) ^ 2 * sin (x 2) ^ 2 / knadsXi a Λ ^ 4) := by
  rw [det_toMatrix_of_eq_knadsCoframe (a := a) (x := x)
    (A := knadsDeltaR M a e Λ (x 1) / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2)))
    (X := 1 / knadsXi a Λ) (R := 0)
    (T := knadsRhoSq a (x 1) (x 2) / knadsDeltaTheta a Λ (x 2))
    (B := knadsDeltaTheta a Λ (x 2) * sin (x 2) ^ 2 /
      (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2))) fun v w ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply, kerrStarMetric_apply, zero_mul, add_zero]]
  field

/-- Where `Δ_θ ≠ 0`, the Kerr-star metric is invertible as a map to the dual space exactly when `Ξ`,
`ρ²` and `sin θ` do not vanish. -/
theorem isInvertible_kerrStarMetric_iff (hΔθ : knadsDeltaTheta a Λ (x 2) ≠ 0) :
    (kerrStarMetric M a e Λ x).IsInvertible ↔
      knadsXi a Λ ≠ 0 ∧ knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ sin (x 2) ≠ 0 := by
  rw [ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm,
    LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    det_toMatrix_kerrStarMetric hΔθ]
  simp
  tauto

/-! ### The gradient of `r` -/

variable (M a e Λ x) in
/-- The vector `Ξ ((r² + a²) ∂_v + a ∂_{φ_*}) + Δ_r ∂_r`. Where the Kerr-star metric is
nondegenerate it is `ρ²` times the gradient of `r`, by `kerrStarMetric_inverse_dr`. -/
def kerrStarScaledGradient : EuclideanSpace ℝ (Fin 4) :=
  knadsXi a Λ • knadsCarterVector a x + knadsDeltaR M a e Λ (x 1) • EuclideanSpace.single 1 1

variable (M a e Λ x) in
/-- The defining formula of `kerrStarScaledGradient`. -/
theorem kerrStarScaledGradient_def : kerrStarScaledGradient M a e Λ x =
    knadsXi a Λ • knadsCarterVector a x + knadsDeltaR M a e Λ (x 1) • EuclideanSpace.single 1 1 :=
  (rfl)

variable (M a e Λ x) in
/-- The `∂_r` component of `kerrStarScaledGradient` is `Δ_r`. -/
@[simp]
theorem kerrStarScaledGradient_one :
    kerrStarScaledGradient M a e Λ x 1 = knadsDeltaR M a e Λ (x 1) := by
  simp [kerrStarScaledGradient_def]

variable (M a e Λ x) in
/-- The covector `α_*` takes the value `Ξρ²` on `kerrStarScaledGradient`. -/
@[simp high] -- before `knadsAlpha_apply`, which expands the pairing into coordinates
theorem knadsAlpha_kerrStarScaledGradient :
    knadsAlpha a x (kerrStarScaledGradient M a e Λ x) =
      knadsXi a Λ * knadsRhoSq a (x 1) (x 2) := by
  rw [kerrStarScaledGradient_def, map_add, map_smul, knadsAlpha_knadsCarterVector]
  simp

/-- Where `Ξ ≠ 0` and `ρ² ≠ 0`, pairing with `kerrStarScaledGradient` is `ρ² dr`. -/
theorem kerrStarMetric_kerrStarScaledGradient_apply (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) (w : EuclideanSpace ℝ (Fin 4)) :
    kerrStarMetric M a e Λ x (kerrStarScaledGradient M a e Λ x) w =
      knadsRhoSq a (x 1) (x 2) * w 1 := by
  simp only [kerrStarScaledGradient_def, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    kerrStarMetric_knadsCarterVector_apply hρ, kerrStarMetric_single_one_apply]
  field

/-- Where `Ξ ≠ 0` and `ρ² ≠ 0`, the pairing of `kerrStarScaledGradient` with itself is `ρ²Δ_r`. -/
theorem kerrStarMetric_kerrStarScaledGradient_self (hΞ : knadsXi a Λ ≠ 0)
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) :
    kerrStarMetric M a e Λ x (kerrStarScaledGradient M a e Λ x) (kerrStarScaledGradient M a e Λ x) =
      knadsRhoSq a (x 1) (x 2) * knadsDeltaR M a e Λ (x 1) := by
  rw [kerrStarMetric_kerrStarScaledGradient_apply hΞ hρ, kerrStarScaledGradient_one]

/-- **The gradient of `r`** for the Kerr-star metric is
`ρ⁻²(Ξ ((r² + a²) ∂_v + a ∂_{φ_*}) + Δ_r ∂_r)` where `Ξ`, `Δ_θ`, `sin θ` and `ρ²` do not vanish. If
only `ρ²` vanishes, the form is degenerate and there is no inverse metric; the identity still holds
because both sides are `0` by convention. -/
theorem kerrStarMetric_inverse_dr (hΞ : knadsXi a Λ ≠ 0) (hΔθ : knadsDeltaTheta a Λ (x 2) ≠ 0)
    (hθ : sin (x 2) ≠ 0) :
    (kerrStarMetric M a e Λ x).inverse (EuclideanSpace.proj 1) =
      (knadsRhoSq a (x 1) (x 2))⁻¹ • kerrStarScaledGradient M a e Λ x := by
  by_cases hρ : knadsRhoSq a (x 1) (x 2) = 0
  · have hinv : ¬ (kerrStarMetric M a e Λ x).IsInvertible := fun h ↦
      ((isInvertible_kerrStarMetric_iff hΔθ).mp h).2.1 hρ
    simp [ContinuousLinearMap.inverse_of_not_isInvertible hinv, hρ]
  rw [((isInvertible_kerrStarMetric_iff hΔθ).mpr ⟨hΞ, hρ, hθ⟩).inverse_apply_eq]
  ext w
  rw [map_smul, smul_apply, kerrStarMetric_kerrStarScaledGradient_apply hΞ hρ, smul_eq_mul,
    inv_mul_cancel_left₀ hρ, PiLp.proj_apply]

/-- **Horizons are null**: `g_*⁻¹(dr, dr) = Δ_r/ρ²`. So, where `Ξ`, `Δ_θ`, `sin θ` and `ρ²` do not
vanish, the covector `dr` is null exactly at the zeros of `Δ_r`, simple or not. If only `ρ²`
vanishes, there is no inverse metric, and both sides are `0` by convention. -/
theorem kerrStarMetric_inverse_dr_dr (hΞ : knadsXi a Λ ≠ 0)
    (hΔθ : knadsDeltaTheta a Λ (x 2) ≠ 0) (hθ : sin (x 2) ≠ 0) :
    EuclideanSpace.proj 1 ((kerrStarMetric M a e Λ x).inverse (EuclideanSpace.proj 1)) =
      knadsDeltaR M a e Λ (x 1) / knadsRhoSq a (x 1) (x 2) := by
  rw [kerrStarMetric_inverse_dr hΞ hΔθ hθ]
  simp
  ring

/-! ### The Lorentzian metric on an open set -/

/-- The Kerr-star metric is analytic where `ρ²` and `Δ_θ` do not vanish. -/
theorem contDiffOn_kerrStarMetric {k : ℕ∞ω} {s : Set (EuclideanSpace ℝ (Fin 4))}
    (hs : ∀ x ∈ s, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaTheta a Λ (x 2) ≠ 0) :
    ContDiffOn ℝ k (kerrStarMetric M a e Λ) s := by
  have h (x) (hx : x ∈ s) := (hs x hx).1
  have h' (x) (hx : x ∈ s) := (hs x hx).2
  have hρ : ContDiffOn ℝ k (fun x : EuclideanSpace ℝ (Fin 4) ↦
      (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2))⁻¹) s := by
    simp only [mul_inv]
    exact contDiffOn_const.mul (ContDiffOn.inv (by fun_prop) h)
  have h1 : ContDiffOn ℝ k (fun x : EuclideanSpace ℝ (Fin 4) ↦
      -(knadsDeltaR M a e Λ (x 1) / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2)))) s := by
    simp only [div_eq_mul_inv]
    exact (ContDiffOn.mul (by fun_prop) hρ).neg
  have h2 : ContDiffOn ℝ k (fun x : EuclideanSpace ℝ (Fin 4) ↦
      knadsRhoSq a (x 1) (x 2) / knadsDeltaTheta a Λ (x 2)) s :=
    ContDiffOn.div (by fun_prop) (by fun_prop) h'
  have h3 : ContDiffOn ℝ k (fun x : EuclideanSpace ℝ (Fin 4) ↦ knadsDeltaTheta a Λ (x 2) *
      sin (x 2) ^ 2 / (knadsXi a Λ ^ 2 * knadsRhoSq a (x 1) (x 2))) s := by
    simp only [div_eq_mul_inv]
    exact ContDiffOn.mul (by fun_prop) hρ
  have hα : ContDiffOn ℝ k (knadsAlpha a) s := contDiff_knadsAlpha.contDiffOn
  have hβ : ContDiffOn ℝ k (knadsBeta a) s := contDiff_knadsBeta.contDiffOn
  have hc (i) : ContDiffOn ℝ k (fun _ : EuclideanSpace ℝ (Fin 4) ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) s := contDiffOn_const
  have hX : ContDiffOn ℝ k (fun _ : EuclideanSpace ℝ (Fin 4) ↦ 1 / knadsXi a Λ) s :=
    contDiffOn_const
  refine ((((h1.smul hα).smulRight hα).add (((hX.smul hα).smulRight (hc 1)).add
    ((hX.smul (hc 1)).smulRight hα))).add ((h2.smul (hc 2)).smulRight (hc 2))).add
      ((h3.smul hβ).smulRight hβ) |>.congr fun x _ ↦ ?_
  simp only [kerrStarMetric, Pi.smul_apply']

variable (U : Opens (EuclideanSpace ℝ (Fin 4))) {k : ℕ∞ω}

/-- **The Kerr–Newman–(anti-)de Sitter metric in Kerr-star coordinates**: for `Ξ > 0`, the
Lorentzian metric `kerrStarMetric` on an open subset of `{ρ² ≠ 0, sin θ ≠ 0}` of `ℝ⁴`, with no
condition on `Δ_r`. It has every class `C^k`, including the analytic one. -/
def kerrStarLorentzianMetric (M a e Λ : ℝ) (hΞ : 0 < knadsXi a Λ)
    (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ sin (x 2) ≠ 0) (k : ℕ∞ω := ∞) :
    LorentzianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k :=
  .ofContDiffOn U (kerrStarMetric M a e Λ)
    (contDiffOn_kerrStarMetric fun x hx ↦ ⟨(hU x hx).1, (knadsDeltaTheta_pos hΞ _).ne'⟩)
    fun x hx ↦ isLorentzian_toBilinForm_kerrStarMetric hΞ.ne' (hU x hx).1
      (knadsDeltaTheta_pos hΞ _) (hU x hx).2

variable {U} (hΞ : 0 < knadsXi a Λ) (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ sin (x 2) ≠ 0)

/-- The defining formula of `kerrStarLorentzianMetric`. -/
theorem kerrStarLorentzianMetric_def : kerrStarLorentzianMetric U M a e Λ hΞ hU k =
    .ofContDiffOn U (kerrStarMetric M a e Λ)
      (contDiffOn_kerrStarMetric fun x hx ↦ ⟨(hU x hx).1, (knadsDeltaTheta_pos hΞ _).ne'⟩)
      fun x hx ↦ isLorentzian_toBilinForm_kerrStarMetric hΞ.ne' (hU x hx).1
        (knadsDeltaTheta_pos hΞ _) (hU x hx).2 :=
  (rfl)

/-- The Lorentzian metric `kerrStarLorentzianMetric` pairs tangent vectors by `kerrStarMetric`. -/
@[simp]
theorem kerrStarLorentzianMetric_apply (x : U)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    kerrStarLorentzianMetric U M a e Λ hΞ hU k x v w = kerrStarMetric M a e Λ x v w :=
  LorentzianMetric.ofContDiffOn_apply ..

/-- At each point the Lorentzian metric `kerrStarLorentzianMetric` is the bilinear form
`kerrStarMetric`. The two sides have the same type because the tangent space at a point of `U` is
the model space `ℝ⁴` by definition. -/
theorem kerrStarLorentzianMetric_eq_kerrStarMetric (x : U) :
    kerrStarLorentzianMetric U M a e Λ hΞ hU k x = kerrStarMetric M a e Λ x := by
  ext v w
  exact kerrStarLorentzianMetric_apply hΞ hU x v w

/-- Pairing with `kerrStarScaledGradient` for the metric `kerrStarLorentzianMetric` is `ρ² dr`. -/
theorem kerrStarLorentzianMetric_kerrStarScaledGradient_apply (x : U)
    (v : EuclideanSpace ℝ (Fin 4)) :
    kerrStarLorentzianMetric U M a e Λ hΞ hU k x (kerrStarScaledGradient M a e Λ x) v =
      knadsRhoSq a ((x : EuclideanSpace ℝ (Fin 4)) 1) ((x : EuclideanSpace ℝ (Fin 4)) 2) * v 1 :=
  -- The tangent space at a point of `U` is the model space by definition.
  (kerrStarLorentzianMetric_apply hΞ hU x _ _).trans
    (kerrStarMetric_kerrStarScaledGradient_apply hΞ.ne' (hU x x.property).1 v)

/-! ### Horizons -/

/-- The differential of the function `r` on an open set of points `(v, r, θ, φ_*)`. -/
private theorem mvfderiv_r (x : U) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y : U ↦ (y : EuclideanSpace ℝ (Fin 4)) 1) x =
      EuclideanSpace.proj 1 :=
  -- By definition the function `r` is `EuclideanSpace.proj 1` after the inclusion of `U`.
  ContinuousLinearMap.mvfderiv_comp_subtype_val
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x

/-- The gradient of the function `r` for the metric `kerrStarLorentzianMetric` has the components
computed in `kerrStarMetric_inverse_dr`. -/
theorem gradient_r_kerrStarLorentzianMetric (x : U) :
    (kerrStarLorentzianMetric U M a e Λ hΞ hU k).val.gradient
        (fun y : U ↦ (y : EuclideanSpace ℝ (Fin 4)) 1) x =
      (kerrStarMetric M a e Λ x).inverse (EuclideanSpace.proj 1) := by
  rw [ContMDiffNondegenerateMetric.gradient_def, ← ContMDiffNondegenerateMetric.inverse_apply,
    LorentzianMetric.val_apply, kerrStarLorentzianMetric_eq_kerrStarMetric]
  -- The tangent space at a point of `U` is the model space by definition.
  exact congrArg (kerrStarMetric M a e Λ x).inverse (mvfderiv_r x)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {S : Type*} [TopologicalSpace S] [ChartedSpace H' S]

/-- **The horizons are the null level sets of `r`.** An immersed hypersurface on which `r` is
constantly `r₀` is null exactly when `Δ_r(r₀) = 0`. The zero `r₀` need not be simple: degenerate
horizons are included. -/
theorem isNullHypersurface_kerrStarLorentzianMetric_iff [Nonempty S] {F : S → U} {r₀ : ℝ}
    (hF : Manifold.IsImmersion J 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 1 F)
    (hdim : finrank ℝ E' + 1 = 4) (hr : ∀ y, (F y : EuclideanSpace ℝ (Fin 4)) 1 = r₀) :
    (kerrStarLorentzianMetric U M a e Λ hΞ hU k).val.IsNullHypersurface J F ↔
      knadsDeltaR M a e Λ r₀ = 0 := by
  have hdim' : finrank ℝ E' + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simpa using hdim
  have hdr : (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) ≠ 0 := fun h ↦ by
    simpa using DFunLike.congr_fun h (EuclideanSpace.single 1 1)
  let g := (kerrStarLorentzianMetric U M a e Λ hΞ hU k).val
  let u : U → ℝ := fun z ↦ (z : EuclideanSpace ℝ (Fin 4)) 1
  have hΔ (y : S) : g (F y) (g.gradient u (F y)) (g.gradient u (F y)) = 0 ↔
      knadsDeltaR M a e Λ r₀ = 0 := by
    have hy := hU _ (F y).property
    have h : EuclideanSpace.proj 1 ((kerrStarMetric M a e Λ (F y)).inverse
        (EuclideanSpace.proj 1)) = 0 ↔ knadsDeltaR M a e Λ r₀ = 0 := by
      rw [kerrStarMetric_inverse_dr_dr hΞ.ne' (knadsDeltaTheta_pos hΞ _).ne' hy.2,
        div_eq_zero_iff, or_iff_left hy.1, hr]
    rw [ContMDiffNondegenerateMetric.apply_gradient_left, mvfderiv_r,
      gradient_r_kerrStarLorentzianMetric]
    -- The tangent space at a point of `U` is the model space by definition.
    exact h
  have key (y : S) := (g.not_restrict_range_mfderiv_nondegenerate_iff
    (hF.mfderiv_injective one_ne_zero y) hdim' (u := u)
    (.of_forall fun z ↦ (hr z).trans (hr y).symm) ((mvfderiv_r (F y)).trans_ne hdr)).trans (hΔ y)
  exact ⟨fun h ↦ (key (Classical.arbitrary S)).mp (h.not_nondegenerate _),
    fun h ↦ ⟨hF, hdim', fun y ↦ (key y).mpr h⟩⟩

/-! ### The time orientation -/

/-- The timelike vector field `(r² + a²) ∂_v + a ∂_{φ_*} - Ξ⁻¹(1 + Δ_r²) ∂_r` of the Kerr-star
metric. -/
def kerrStarTimeField (U : Opens (EuclideanSpace ℝ (Fin 4))) (M a e Λ : ℝ) (hΞ : 0 < knadsXi a Λ)
    (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ sin (x 2) ≠ 0) (k : ℕ∞ω := ∞) :
    (kerrStarLorentzianMetric U M a e Λ hΞ hU k).TimelikeVectorField where
  toFun x := (tangentSpaceOpenEquiv x).symm (kerrStarTimeVector M a e Λ x)
  continuous_toFun := by
    have h : ContDiff ℝ 0 (kerrStarTimeVector M a e Λ) := by
      simp only [funext (kerrStarTimeVector_def M a e Λ)]
      fun_prop
    exact (contMDiff_restrictOpen_vectorField
      (contMDiff_vectorSpace_iff_contDiff.mpr h) U).continuous
  isTimelike_toFun x := by
    have hX := isTimelike_kerrStarTimeVector (M := M) (e := e) hΞ.ne' (hU x x.property).1
    rw [kerrStarLorentzianMetric_eq_kerrStarMetric, tangentSpaceOpenEquiv_symm_apply
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x (kerrStarTimeVector M a e Λ x)]
    -- The tangent space at a point of `U` is the model space by definition.
    exact hX

/-- The field `kerrStarTimeField` has the components `kerrStarTimeVector`. -/
@[simp]
theorem kerrStarTimeField_apply (x : U) :
    kerrStarTimeField U M a e Λ hΞ hU k x = kerrStarTimeVector M a e Λ x :=
  tangentSpaceOpenEquiv_symm_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x _

/-- The **time orientation of the Kerr-star metric** for which `-∂_r` is future-directed. -/
def kerrStarTimeOrientation (U : Opens (EuclideanSpace ℝ (Fin 4))) (M a e Λ : ℝ)
    (hΞ : 0 < knadsXi a Λ)
    (hU : ∀ x ∈ U, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ sin (x 2) ≠ 0) (k : ℕ∞ω := ∞) :
    (kerrStarLorentzianMetric U M a e Λ hΞ hU k).TimeOrientation :=
  .mk (kerrStarTimeField U M a e Λ hΞ hU k)

/-- The time orientation is the class of `kerrStarTimeField`. -/
theorem kerrStarTimeOrientation_eq_mk :
    kerrStarTimeOrientation U M a e Λ hΞ hU k = .mk (kerrStarTimeField U M a e Λ hΞ hU k) :=
  (rfl)

/-- A vector is future-directed causal when it is causal for the bilinear form `kerrStarMetric` and
pairs negatively with `kerrStarTimeVector`. -/
theorem isFutureCausal_kerrStarTimeOrientation_iff {x : U} {v : EuclideanSpace ℝ (Fin 4)} :
    (kerrStarTimeOrientation U M a e Λ hΞ hU k).IsFutureCausal (x := x) v ↔
      (kerrStarMetric M a e Λ x).toBilinForm.IsCausal v ∧
        kerrStarMetric M a e Λ x (kerrStarTimeVector M a e Λ x) v < 0 := by
  rw [kerrStarTimeOrientation_eq_mk]
  refine LorentzianMetric.TimeOrientation.isFutureCausal_mk_iff.trans ?_
  rw [(kerrStarLorentzianMetric U M a e Λ hΞ hU k).apply_comm x v
      (kerrStarTimeField U M a e Λ hΞ hU k x), kerrStarTimeField_apply,
    kerrStarLorentzianMetric_eq_kerrStarMetric]
  -- The tangent space at a point of `U` is the model space by definition.
  exact Iff.rfl

/-- The null vector `-∂_r` is future-directed: `r` decreases along the ingoing null curves. -/
theorem isFutureCausal_kerrStarTimeOrientation_neg_single_one (x : U) :
    (kerrStarTimeOrientation U M a e Λ hΞ hU k).IsFutureCausal (x := x)
      (-EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)) := by
  have hρ := (hU x x.property).1
  have hρ' := (knadsRhoSq_nonneg a _ _).lt_of_ne' hρ
  refine (isFutureCausal_kerrStarTimeOrientation_iff hΞ hU).mpr
    ⟨LinearMap.BilinForm.isCausal_iff.mpr ⟨?_, by simp⟩, ?_⟩
  · simp [kerrStarMetric_single_one_apply]
  · rw [map_neg, kerrStarMetric_kerrStarTimeVector_apply hρ]
    simpa using by positivity

/-- **The future direction on the horizons.** The vector `(r² + a²) ∂_v + a ∂_{φ_*}` is
future-directed causal exactly where `Δ_r ≥ 0`. At a zero of `Δ_r` it is the future-directed null
normal of the horizon. -/
theorem isFutureCausal_kerrStarTimeOrientation_knadsCarterVector_iff (x : U) :
    (kerrStarTimeOrientation U M a e Λ hΞ hU k).IsFutureCausal (x := x)
      (knadsCarterVector a x) ↔ 0 ≤ knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hρ := (hU x x.property).1
  have hρ' := (knadsRhoSq_nonneg a _ _).lt_of_ne' hρ
  have hK : knadsCarterVector a (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h ↦ hρ <| by
    rw [← knadsAlpha_knadsCarterVector, h, map_zero]
  have hself : kerrStarMetric M a e Λ x (knadsCarterVector a x) (knadsCarterVector a x) ≤ 0 ↔
      0 ≤ knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) := by
    simp only [kerrStarMetric_knadsCarterVector_apply hρ, knadsAlpha_knadsCarterVector,
      knadsCarterVector_one, mul_zero, zero_sub, neg_nonpos]
    rw [mul_nonneg_iff_of_pos_right hρ', le_div_iff₀ (by positivity), zero_mul]
  have hpair : kerrStarMetric M a e Λ x (kerrStarTimeVector M a e Λ x) (knadsCarterVector a x)
      < 0 := by
    have hD : 0 < knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) + 1 +
        knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) ^ 2 := by nlinarith
    simp only [kerrStarMetric_kerrStarTimeVector_apply hρ, knadsAlpha_knadsCarterVector,
      knadsCarterVector_one, mul_zero, zero_sub, neg_lt_zero]
    positivity
  rw [isFutureCausal_kerrStarTimeOrientation_iff, LinearMap.BilinForm.isCausal_iff,
    ContinuousLinearMap.toBilinForm_apply, hself, and_iff_left hK, and_iff_left hpair]

/-- **The gradient of `r`, scaled by `ρ²`, is future-directed causal where `Δ_r ≤ 0`.** The vector
`kerrStarScaledGradient` is `ρ²` times this gradient, by `kerrStarMetric_inverse_dr`. -/
theorem isFutureCausal_kerrStarTimeOrientation_kerrStarScaledGradient (x : U)
    (hΔ : knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) ≤ 0) :
    (kerrStarTimeOrientation U M a e Λ hΞ hU k).IsFutureCausal (x := x)
      (kerrStarScaledGradient M a e Λ x) := by
  have hρ := (hU x x.property).1
  have hρ' := (knadsRhoSq_nonneg a _ _).lt_of_ne' hρ
  refine (isFutureCausal_kerrStarTimeOrientation_iff hΞ hU).mpr
    ⟨LinearMap.BilinForm.isCausal_iff.mpr ⟨?_, fun h ↦ ?_⟩, ?_⟩
  · rw [ContinuousLinearMap.toBilinForm_apply,
      kerrStarMetric_kerrStarScaledGradient_self hΞ.ne' hρ]
    exact mul_nonpos_of_nonneg_of_nonpos hρ'.le hΔ
  · have hα := congrArg (knadsAlpha a (x : EuclideanSpace ℝ (Fin 4))) h
    rw [knadsAlpha_kerrStarScaledGradient, map_zero] at hα
    exact mul_ne_zero hΞ.ne' hρ hα
  · rw [kerrStarMetric_kerrStarTimeVector_apply hρ, kerrStarScaledGradient_one,
      knadsAlpha_kerrStarScaledGradient]
    have h : 0 < (1 + knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) ^ 2) *
        knadsRhoSq a ((x : EuclideanSpace ℝ (Fin 4)) 1) ((x : EuclideanSpace ℝ (Fin 4)) 2) /
          knadsXi a Λ := by positivity
    convert neg_neg_of_pos h using 1
    field

/-- **The radius does not increase to the future where `Δ_r ≤ 0`**, in particular on the horizons:
a future-directed causal vector `v` of the Kerr-star metric has `dr(v) ≤ 0` there. -/
theorem apply_one_nonpos_of_isFutureCausal_kerrStarTimeOrientation {x : U}
    {v : EuclideanSpace ℝ (Fin 4)}
    (hv : (kerrStarTimeOrientation U M a e Λ hΞ hU k).IsFutureCausal (x := x) v)
    (hΔ : knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) ≤ 0) : v 1 ≤ 0 := by
  have h := (isFutureCausal_kerrStarTimeOrientation_kerrStarScaledGradient hΞ hU
    (k := k) x hΔ).apply_nonpos hv
  rw [kerrStarLorentzianMetric_kerrStarScaledGradient_apply] at h
  exact nonpos_of_mul_nonpos_right h ((knadsRhoSq_nonneg a _ _).lt_of_ne' (hU x x.property).1)

/-- **The radius decreases to the future where `Δ_r < 0`**: a future-directed causal vector `v` of
the Kerr-star metric has `dr(v) < 0` there. -/
theorem apply_one_neg_of_isFutureCausal_kerrStarTimeOrientation {x : U}
    {v : EuclideanSpace ℝ (Fin 4)}
    (hv : (kerrStarTimeOrientation U M a e Λ hΞ hU k).IsFutureCausal (x := x) v)
    (hΔ : knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1) < 0) : v 1 < 0 := by
  have hρ := (hU x x.property).1
  have hρ' := (knadsRhoSq_nonneg a _ _).lt_of_ne' hρ
  have hG := isFutureCausal_kerrStarTimeOrientation_kerrStarScaledGradient hΞ hU (k := k) x hΔ.le
  have h := ((kerrStarLorentzianMetric U M a e Λ hΞ hU k).apply_comm x _ _).trans_lt
    (hv.apply_neg (LorentzianMetric.TimeOrientation.isFutureTimelike_iff.mpr ⟨?_, hG⟩))
  · rw [kerrStarLorentzianMetric_kerrStarScaledGradient_apply] at h
    exact neg_of_mul_neg_right h hρ'.le
  · have hself : (kerrStarMetric M a e Λ x).toBilinForm.IsTimelike
        (kerrStarScaledGradient M a e Λ x) := by
      rw [LinearMap.BilinForm.isTimelike_iff, ContinuousLinearMap.toBilinForm_apply,
        kerrStarMetric_kerrStarScaledGradient_self hΞ.ne' hρ]
      exact mul_neg_of_pos_of_neg hρ' hΔ
    rw [kerrStarLorentzianMetric_eq_kerrStarMetric]
    -- The tangent space at a point of `U` is the model space by definition.
    exact hself

end TauCeti.Manifold
