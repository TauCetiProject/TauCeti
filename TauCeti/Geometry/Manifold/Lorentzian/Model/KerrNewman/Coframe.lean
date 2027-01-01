/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# The coefficients and the coframe of the Kerr–Newman–(anti-)de Sitter family

The Kerr–Newman–(anti-)de Sitter metric with mass `M`, rotation parameter `a`, Gauss charge `e` and
cosmological constant `Λ` is written with the functions

* `Ξ = 1 + Λa²/3`, `ρ² = r² + a² cos² θ`, `Δ_θ = 1 + (Λa²/3) cos² θ`,
* `Δ_r = (r² + a²)(1 - Λr²/3) - 2Mr + Ξ²e²`,

and the covectors `α = dt - a sin² θ dφ` and `β = a dt - (r² + a²) dφ`, in coordinates
`(t, r, θ, φ)` on `ℝ⁴`. The same covectors, read in the coordinates `(v, r, θ, φ_*)`, enter the
Kerr-star form of the metric, so they are shared by
`TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.KerrStar` and
`TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.BoyerLindquist`. The electromagnetic
potential is `A = -(er/ρ²) α`.

The parameter `e` enters `Δ_r` through `Ξ²e²`. Some authors write `Q²` in its place, with `Q = Ξe`.

## Main definitions

* `TauCeti.Manifold.knadsXi`, `TauCeti.Manifold.knadsRhoSq`, `TauCeti.Manifold.knadsDeltaTheta`,
  `TauCeti.Manifold.knadsDeltaR`: the functions `Ξ`, `ρ²`, `Δ_θ` and `Δ_r`.
* `TauCeti.Manifold.knadsAlpha`, `TauCeti.Manifold.knadsBeta`: the covectors `α` and `β`.
* `TauCeti.Manifold.knadsPotential`: the potential `A`.
* `TauCeti.Manifold.knadsCarterVector`: the vector `(r² + a²) ∂_t + a ∂_φ`, on which `α` is `ρ²`
  and `β` vanishes.
* `TauCeti.Manifold.knadsCarterAngularVector`: the vector `a sin² θ ∂_t + ∂_φ`, on which `α`
  vanishes and `β` is `-ρ²`.

## Main results

* `TauCeti.Manifold.min_one_knadsXi_le_knadsDeltaTheta`: `Δ_θ ≥ min(1, Ξ)`, so `Δ_θ` is positive
  when `Ξ` is.
* `TauCeti.Manifold.eq_zero_of_knadsAlpha_eq_zero_of_knadsBeta_eq_zero`: `α, dr, dθ, β` are
  linearly independent where `ρ² ≠ 0`.
* `TauCeti.Manifold.det_toMatrix_of_eq_knadsCoframe`: the determinant of the form
  `-A α² + 2X α dr + R dr² + T dθ² + B β²`, which covers both coordinate forms of the metric.

## References

* P. Hintz, *Non-linear stability of the Kerr–Newman–de Sitter family of charged black holes*,
  Ann. PDE **4** (2018), §3.2.
* B. Carter, *Hamilton–Jacobi and Schrödinger separable solutions of Einstein's equations*,
  Comm. Math. Phys. **10** (1968), 280–310.
-/

public section

noncomputable section

open Module Real
open scoped ContDiff

namespace TauCeti.Manifold

/-! ### The coefficient functions -/

/-- The constant `Ξ = 1 + Λa²/3` of the Kerr–Newman–(anti-)de Sitter family. -/
def knadsXi (a Λ : ℝ) : ℝ := 1 + Λ * a ^ 2 / 3

/-- The function `ρ² = r² + a² cos² θ`. -/
def knadsRhoSq (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * cos θ ^ 2

/-- The function `Δ_r = (r² + a²)(1 - Λr²/3) - 2Mr + Ξ²e²`. Here `e` is the Gauss charge. For
`Ξ > 0`, the horizons are the level sets of `r` at its zeros, where `ρ² ≠ 0`. -/
def knadsDeltaR (M a e Λ r : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2) * (1 - Λ * r ^ 2 / 3) - 2 * M * r + knadsXi a Λ ^ 2 * e ^ 2

/-- The function `Δ_θ = 1 + (Λa²/3) cos² θ`. -/
def knadsDeltaTheta (a Λ θ : ℝ) : ℝ := 1 + Λ * a ^ 2 * cos θ ^ 2 / 3

theorem knadsXi_def (a Λ : ℝ) : knadsXi a Λ = 1 + Λ * a ^ 2 / 3 := (rfl)

theorem knadsRhoSq_def (a r θ : ℝ) : knadsRhoSq a r θ = r ^ 2 + a ^ 2 * cos θ ^ 2 := (rfl)

theorem knadsDeltaR_def (M a e Λ r : ℝ) : knadsDeltaR M a e Λ r =
    (r ^ 2 + a ^ 2) * (1 - Λ * r ^ 2 / 3) - 2 * M * r + knadsXi a Λ ^ 2 * e ^ 2 := (rfl)

theorem knadsDeltaTheta_def (a Λ θ : ℝ) :
    knadsDeltaTheta a Λ θ = 1 + Λ * a ^ 2 * cos θ ^ 2 / 3 := (rfl)

@[simp] theorem knadsXi_zero_left (Λ : ℝ) : knadsXi 0 Λ = 1 := by simp [knadsXi]

@[simp] theorem knadsXi_zero_right (a : ℝ) : knadsXi a 0 = 1 := by simp [knadsXi]

@[simp] theorem knadsRhoSq_zero_left (r θ : ℝ) : knadsRhoSq 0 r θ = r ^ 2 := by simp [knadsRhoSq]

@[simp] theorem knadsDeltaTheta_zero_left (Λ θ : ℝ) : knadsDeltaTheta 0 Λ θ = 1 := by
  simp [knadsDeltaTheta]

@[simp] theorem knadsDeltaTheta_zero_right (a θ : ℝ) : knadsDeltaTheta a 0 θ = 1 := by
  simp [knadsDeltaTheta]

/-- Without rotation `Δ_r = r² D(r)`, with `D = 1 - 2M/r + e²/r² - Λr²/3` the coefficient of the
Reissner–Nordström–(anti-)de Sitter metric. -/
theorem knadsDeltaR_zero_rotation {r : ℝ} (hr : r ≠ 0) (M e Λ : ℝ) :
    knadsDeltaR M 0 e Λ r = r ^ 2 * (1 - 2 * M / r + e ^ 2 / r ^ 2 - Λ * r ^ 2 / 3) := by
  rw [knadsDeltaR, knadsXi_zero_left]
  field_simp
  ring

/-- The function `ρ²` is nonnegative. -/
theorem knadsRhoSq_nonneg (a r θ : ℝ) : 0 ≤ knadsRhoSq a r θ := by
  rw [knadsRhoSq]
  positivity

/-- The function `Δ_θ` is the average of `1` and `Ξ` with weights `sin² θ` and `cos² θ`. -/
theorem knadsDeltaTheta_eq (a Λ θ : ℝ) :
    knadsDeltaTheta a Λ θ = sin θ ^ 2 + knadsXi a Λ * cos θ ^ 2 := by
  rw [knadsDeltaTheta, knadsXi, sin_sq]
  ring

/-- The function `Δ_θ` is bounded below by `min(1, Ξ)`. -/
theorem min_one_knadsXi_le_knadsDeltaTheta (a Λ θ : ℝ) :
    min 1 (knadsXi a Λ) ≤ knadsDeltaTheta a Λ θ := by
  rw [knadsDeltaTheta_eq]
  nlinarith [sin_sq_add_cos_sq θ, min_le_left 1 (knadsXi a Λ), min_le_right 1 (knadsXi a Λ),
    sq_nonneg (sin θ), sq_nonneg (cos θ)]

/-- The function `Δ_θ` is positive when `Ξ` is. -/
theorem knadsDeltaTheta_pos {a Λ : ℝ} (hΞ : 0 < knadsXi a Λ) (θ : ℝ) :
    0 < knadsDeltaTheta a Λ θ :=
  (lt_min one_pos hΞ).trans_le (min_one_knadsXi_le_knadsDeltaTheta a Λ θ)

/-- The function `r² + a²` is `ρ² + a² sin² θ`. -/
theorem sq_add_sq_eq_knadsRhoSq_add (a r θ : ℝ) :
    r ^ 2 + a ^ 2 = knadsRhoSq a r θ + a ^ 2 * sin θ ^ 2 := by
  rw [knadsRhoSq, sin_sq]
  ring

/-! ### The coframe and the potential -/

/-- The covector `α = dt - a sin² θ dφ` at the point `x = (t, r, θ, φ)`. Read in Kerr-star
coordinates `(v, r, θ, φ_*)` it is `α_* = dv - a sin² θ dφ_*`. -/
def knadsAlpha (a : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 - (a * sin (x 2) ^ 2) • EuclideanSpace.proj 3

/-- The covector `β = a dt - (r² + a²) dφ` at the point `x = (t, r, θ, φ)`. Read in Kerr-star
coordinates `(v, r, θ, φ_*)` it is `β_* = a dv - (r² + a²) dφ_*`. -/
def knadsBeta (a : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  a • EuclideanSpace.proj 0 - (x 1 ^ 2 + a ^ 2) • EuclideanSpace.proj 3

/-- The potential `A = -(er/ρ²) α` of the Kerr–Newman–(anti-)de Sitter field at the point `x`. Read
in Kerr-star coordinates it is `A_* = -(er/ρ²) α_*`. -/
def knadsPotential (a e : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (-(e * x 1 / knadsRhoSq a (x 1) (x 2))) • knadsAlpha a x

variable (a e : ℝ) (x v : EuclideanSpace ℝ (Fin 4))

@[simp] theorem knadsAlpha_apply : knadsAlpha a x v = v 0 - a * sin (x 2) ^ 2 * v 3 := by
  simp [knadsAlpha]

@[simp] theorem knadsBeta_apply : knadsBeta a x v = a * v 0 - (x 1 ^ 2 + a ^ 2) * v 3 := by
  simp [knadsBeta]

theorem knadsPotential_apply : knadsPotential a e x v =
    -(e * x 1 / knadsRhoSq a (x 1) (x 2)) * knadsAlpha a x v := by
  simp only [knadsPotential, smul_apply, smul_eq_mul]

/-- The covectors `α`, `dr`, `dθ`, `β` have no common zero but `0` where `ρ² ≠ 0`: they form a
coframe there. -/
theorem eq_zero_of_knadsAlpha_eq_zero_of_knadsBeta_eq_zero {a : ℝ} {x v : EuclideanSpace ℝ (Fin 4)}
    (hρ : knadsRhoSq a (x 1) (x 2) ≠ 0) (hα : knadsAlpha a x v = 0) (h1 : v 1 = 0) (h2 : v 2 = 0)
    (hβ : knadsBeta a x v = 0) : v = 0 := by
  rw [knadsAlpha_apply] at hα
  rw [knadsBeta_apply, sq_add_sq_eq_knadsRhoSq_add a (x 1) (x 2)] at hβ
  have h3 : v 3 = 0 := mul_left_cancel₀ hρ (by linear_combination a * hα - hβ)
  have h0 : v 0 = 0 := by simpa [h3] using hα
  ext i
  fin_cases i <;> simpa

/-- The vector `(r² + a²) ∂_t + a ∂_φ` at the point `x = (t, r, θ, φ)`. Where the metric is
Lorentzian and `Δ_r > 0`, it is timelike and has the direction of the four-velocity of the Carter
observers; where `Δ_r < 0` it is spacelike. Read in Kerr-star coordinates it is
`(r² + a²) ∂_v + a ∂_{φ_*}`, which spans the null normal of a horizon where the metric is
Lorentzian. -/
def knadsCarterVector : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 1 ^ 2 + a ^ 2, 0, 0, a]

@[simp] theorem knadsCarterVector_zero : knadsCarterVector a x 0 = x 1 ^ 2 + a ^ 2 := (rfl)

@[simp] theorem knadsCarterVector_one : knadsCarterVector a x 1 = 0 := (rfl)

@[simp] theorem knadsCarterVector_two : knadsCarterVector a x 2 = 0 := (rfl)

@[simp] theorem knadsCarterVector_three : knadsCarterVector a x 3 = a := (rfl)

/-- The covector `α` takes the value `ρ²` on `(r² + a²) ∂_t + a ∂_φ`. -/
@[simp high] -- before `knadsAlpha_apply`, which expands the pairing into coordinates
theorem knadsAlpha_knadsCarterVector :
    knadsAlpha a x (knadsCarterVector a x) = knadsRhoSq a (x 1) (x 2) := by
  rw [knadsAlpha_apply, knadsCarterVector_zero, knadsCarterVector_three,
    sq_add_sq_eq_knadsRhoSq_add a (x 1) (x 2)]
  ring

/-- The covector `β` vanishes on `(r² + a²) ∂_t + a ∂_φ`. -/
@[simp high] -- before `knadsBeta_apply`, which expands the pairing into coordinates
theorem knadsBeta_knadsCarterVector : knadsBeta a x (knadsCarterVector a x) = 0 := by
  rw [knadsBeta_apply, knadsCarterVector_zero, knadsCarterVector_three]
  ring

/-- The vector `a sin² θ ∂_t + ∂_φ` at the point `x = (t, r, θ, φ)`, on which `α` vanishes and `β`
is `-ρ²`. With `(r² + a²) ∂_t + a ∂_φ` it spans the plane of `∂_t` and `∂_φ` where `ρ² ≠ 0`. Read in
Kerr-star coordinates it is `a sin² θ ∂_v + ∂_{φ_*}`. -/
def knadsCarterAngularVector : EuclideanSpace ℝ (Fin 4) :=
  !₂[a * sin (x 2) ^ 2, 0, 0, 1]

@[simp] theorem knadsCarterAngularVector_zero :
    knadsCarterAngularVector a x 0 = a * sin (x 2) ^ 2 := (rfl)

@[simp] theorem knadsCarterAngularVector_one : knadsCarterAngularVector a x 1 = 0 := (rfl)

@[simp] theorem knadsCarterAngularVector_two : knadsCarterAngularVector a x 2 = 0 := (rfl)

@[simp] theorem knadsCarterAngularVector_three : knadsCarterAngularVector a x 3 = 1 := (rfl)

/-- The covector `α` vanishes on `a sin² θ ∂_t + ∂_φ`. -/
@[simp high] -- before `knadsAlpha_apply`, which expands the pairing into coordinates
theorem knadsAlpha_knadsCarterAngularVector :
    knadsAlpha a x (knadsCarterAngularVector a x) = 0 := by
  rw [knadsAlpha_apply, knadsCarterAngularVector_zero, knadsCarterAngularVector_three, mul_one,
    sub_self]

/-- The covector `β` takes the value `-ρ²` on `a sin² θ ∂_t + ∂_φ`. -/
@[simp high] -- before `knadsBeta_apply`, which expands the pairing into coordinates
theorem knadsBeta_knadsCarterAngularVector :
    knadsBeta a x (knadsCarterAngularVector a x) = -knadsRhoSq a (x 1) (x 2) := by
  rw [knadsBeta_apply, knadsCarterAngularVector_zero, knadsCarterAngularVector_three,
    sq_add_sq_eq_knadsRhoSq_add a (x 1) (x 2)]
  ring

/-! ### The determinant -/

variable {a x} in
/-- The determinant of the bilinear form `-A α² + 2X α dr + R dr² + T dθ² + B β²` in the coordinates
`(t, r, θ, φ)` is `-(AR + X²) T B ρ⁴`. -/
theorem det_toMatrix_of_eq_knadsCoframe {b : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4))}
    {A X R T B : ℝ} (hb : ∀ v w, b v w = -A * (knadsAlpha a x v * knadsAlpha a x w) +
      X * (knadsAlpha a x v * w 1 + v 1 * knadsAlpha a x w) + R * (v 1 * w 1) + T * (v 2 * w 2) +
      B * (knadsBeta a x v * knadsBeta a x w)) :
    (b.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).det =
      -((A * R + X ^ 2) * T * B * knadsRhoSq a (x 1) (x 2) ^ 2) := by
  have hρ : knadsRhoSq a (x 1) (x 2) = x 1 ^ 2 + a ^ 2 - a ^ 2 * sin (x 2) ^ 2 := by
    rw [sq_add_sq_eq_knadsRhoSq_add a (x 1) (x 2), add_sub_cancel_right]
  simp [Matrix.det_fin_four, LinearMap.BilinForm.toMatrix_apply, hb, hρ]
  ring

/-! ### Regularity -/

variable {a} {k : ℕ∞ω}

@[fun_prop]
theorem contDiff_knadsRhoSq : ContDiff ℝ k fun p : ℝ × ℝ ↦ knadsRhoSq a p.1 p.2 := by
  simp only [knadsRhoSq]
  fun_prop

@[fun_prop]
theorem contDiff_knadsDeltaR (M e Λ : ℝ) : ContDiff ℝ k (knadsDeltaR M a e Λ) := by
  unfold knadsDeltaR
  fun_prop

@[fun_prop]
theorem contDiff_knadsDeltaTheta (Λ : ℝ) : ContDiff ℝ k (knadsDeltaTheta a Λ) := by
  unfold knadsDeltaTheta
  fun_prop

@[fun_prop]
theorem differentiable_knadsRhoSq : Differentiable ℝ fun p : ℝ × ℝ ↦ knadsRhoSq a p.1 p.2 :=
  (contDiff_knadsRhoSq (k := 1)).differentiable (by simp)

@[fun_prop]
theorem differentiable_knadsDeltaR (M e Λ : ℝ) : Differentiable ℝ (knadsDeltaR M a e Λ) :=
  (contDiff_knadsDeltaR (k := 1) M e Λ).differentiable (by simp)

@[fun_prop]
theorem differentiable_knadsDeltaTheta (Λ : ℝ) : Differentiable ℝ (knadsDeltaTheta a Λ) :=
  (contDiff_knadsDeltaTheta (k := 1) Λ).differentiable (by simp)

@[fun_prop]
theorem contDiff_knadsAlpha : ContDiff ℝ k (knadsAlpha a) := by
  unfold knadsAlpha
  fun_prop

@[fun_prop]
theorem contDiff_knadsBeta : ContDiff ℝ k (knadsBeta a) := by
  unfold knadsBeta
  fun_prop

@[fun_prop]
theorem contDiff_knadsCarterVector : ContDiff ℝ k (knadsCarterVector a) := by
  have h : ContDiff ℝ k fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1 ^ 2 + a ^ 2 := by fun_prop
  simpa [contDiff_euclidean, Fin.forall_fin_succ, contDiff_const] using h

@[fun_prop]
theorem contDiff_knadsCarterAngularVector : ContDiff ℝ k (knadsCarterAngularVector a) := by
  have h : ContDiff ℝ k fun x : EuclideanSpace ℝ (Fin 4) ↦ a * sin (x 2) ^ 2 := by fun_prop
  simpa [contDiff_euclidean, Fin.forall_fin_succ, contDiff_const] using h

/-! ### Derivatives -/

/-- `∂_r ρ² = 2r`. -/
theorem hasDerivAt_knadsRhoSq_radius (a r θ : ℝ) :
    HasDerivAt (fun r ↦ knadsRhoSq a r θ) (2 * r) r := by
  simpa [knadsRhoSq] using (hasDerivAt_pow 2 r).add_const (a ^ 2 * cos θ ^ 2)

/-- `∂_θ ρ² = -2a² sin θ cos θ`. -/
theorem hasDerivAt_knadsRhoSq_angle (a r θ : ℝ) :
    HasDerivAt (knadsRhoSq a r) (-(2 * a ^ 2 * (sin θ * cos θ))) θ := by
  refine ((((hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)).const_add (r ^ 2)).congr_deriv ?_
  ring

/-- `Δ_r' = 2r - 4Λr³/3 - 2Λa²r/3 - 2M`. -/
theorem hasDerivAt_knadsDeltaR (M a e Λ r : ℝ) :
    HasDerivAt (knadsDeltaR M a e Λ)
      (2 * r - 4 * Λ * r ^ 3 / 3 - 2 * Λ * a ^ 2 * r / 3 - 2 * M) r := by
  have h := hasDerivAt_pow 2 r
  refine ((((h.add_const (a ^ 2)).mul (((h.const_mul Λ).div_const 3).const_sub 1)).sub
    ((hasDerivAt_id r).const_mul (2 * M))).add_const (knadsXi a Λ ^ 2 * e ^ 2)).congr_deriv ?_
  norm_num
  ring

/-- `Δ_r'' = 2 - 4Λr² - 2Λa²/3`. -/
theorem hasDerivAt_deriv_knadsDeltaR (M a e Λ r : ℝ) :
    HasDerivAt (deriv (knadsDeltaR M a e Λ)) (2 - 4 * Λ * r ^ 2 - 2 * Λ * a ^ 2 / 3) r := by
  rw [funext fun r ↦ (hasDerivAt_knadsDeltaR M a e Λ r).deriv]
  refine (((((hasDerivAt_id r).const_mul 2).sub
    (((hasDerivAt_pow 3 r).const_mul (4 * Λ)).div_const 3)).sub
      (((hasDerivAt_id r).const_mul (2 * Λ * a ^ 2)).div_const 3)).sub_const (2 * M)).congr_deriv ?_
  norm_num
  ring

/-- `Δ_θ' = -(2Λa²/3) sin θ cos θ`. -/
theorem hasDerivAt_knadsDeltaTheta (a Λ θ : ℝ) :
    HasDerivAt (knadsDeltaTheta a Λ) (-(2 * Λ * a ^ 2 / 3 * (sin θ * cos θ))) θ := by
  refine (((((hasDerivAt_cos θ).pow 2).const_mul (Λ * a ^ 2)).div_const 3).const_add 1).congr_deriv
    ?_
  ring

/-- `Δ_θ'' = -(2Λa²/3) (cos² θ - sin² θ)`. -/
theorem hasDerivAt_deriv_knadsDeltaTheta (a Λ θ : ℝ) :
    HasDerivAt (deriv (knadsDeltaTheta a Λ))
      (-(2 * Λ * a ^ 2 / 3 * (cos θ ^ 2 - sin θ ^ 2))) θ := by
  rw [funext fun θ ↦ (hasDerivAt_knadsDeltaTheta a Λ θ).deriv]
  refine (((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).const_mul
    (2 * Λ * a ^ 2 / 3)).neg.congr_deriv ?_
  ring

end TauCeti.Manifold
