/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature
import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# The normal strip of a latitude of the round sphere

Let `e₀, e₁, e₂` be orthonormal vectors of `E` and `0 < φ < π`. On the unit sphere of `E`, the
latitude at polar angle `φ` from the pole `e₀`, parametrized by arclength, is
`σ(s) = cos φ e₀ + sin φ u(s)`, with `u(s) = cos (s / sin φ) e₁ + sin (s / sin φ) e₂`. Its unit
normal pointing toward the pole is the normalized gradient `n = (sin φ)⁻¹ ∇h` of the height
`h = ⟪·, e₀⟫` (`TauCeti.sphereHeight`), which is `sin φ e₀ − cos φ u(s)` in ambient coordinates.

The moving exponential `F(s, t) = exp_(σ(s)) (t n(s))` is the latitude at polar angle `φ − t`:
`F(s, t) = cos (φ − t) e₀ + sin (φ − t) u(s)`. Hence

* the parallel-curve density is `a(s, t) = |sin (φ − t)| / sin φ`;
* the signed geodesic curvature with respect to `n` is `k_g = cot φ`, computed from the Gauss
  formula: the ambient acceleration of `σ` is `−(sin φ)⁻¹ u(s)`;
* the strip density has initial derivative `−k_g`, and its second normal derivative on
  the regular strip `φ − π < t < φ` is `−a`, the Jacobi equation on the round sphere;
* the parallel latitude has length `2π |sin (φ − t)|` and, on the regular strip,
  derivative `−2π cos (φ − t)`;
* the equator is the latitude at `φ = π / 2`, with strip density `|cos t|` and zero
  geodesic curvature.

## References

Adapted from Riccardo Brasca's formalization in
[ColdingMinicozziTheory, SphereLatitudeStrip.lean at 31761180](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/31761180fd2c993e7c2e9ebdd6957bd73a59130f/ForTauCeti/Geometry/Manifold/Riemannian/Examples/Surfaces/Layer1/SphereLatitudeStrip.lean),
with native sphere-height reuse from
[bbd2f908](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/bbd2f908b45b467a64314239d9fe8601dd96aa69).
This adaptation uses Tau Ceti's sphere exponential, height gradient and covariant acceleration.

* I. Chavel, *Riemannian Geometry: A Modern Introduction*, 2nd ed., Cambridge University Press
  (2006), §III.6.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 5 (geodesics of the sphere) and Chapter 8 (the Gauss formula).
-/

public section

open Bundle CovariantDerivative Filter Manifold Metric Module Real Set
open scoped ContDiff Manifold InnerProductSpace Topology

noncomputable section

namespace TauCeti

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {e : Fin 3 → E}

local notation "ι" => ((↑) : sphere (0 : E) 1 → E)

/-- For orthonormal `e`, the ambient unit circle
`u(s) = cos (s / sin φ) e₁ + sin (s / sin φ) e₂` of a latitude. -/
def latitudeDirection (e : Fin 3 → E) (φ s : ℝ) : E :=
  cos (s / sin φ) • e 1 + sin (s / sin φ) • e 2

/-- The phase derivative direction `−sin (s / sin φ) e₁ + cos (s / sin φ) e₂`.
The derivative with respect to `s` is `(sin φ)⁻¹` times this vector. -/
private def latitudeDirectionDeriv (e : Fin 3 → E) (φ s : ℝ) : E :=
  -sin (s / sin φ) • e 1 + cos (s / sin φ) • e 2

/-- The latitude at polar angle `φ − t` from `e₀`, in ambient coordinates. -/
def latitudeAmbient (e : Fin 3 → E) (φ t s : ℝ) : E :=
  cos (φ - t) • e 0 + sin (φ - t) • latitudeDirection e φ s

/-- The latitude direction in ambient coordinates. -/
@[simp] theorem latitudeDirection_def (e : Fin 3 → E) (φ s : ℝ) :
    latitudeDirection e φ s = cos (s / sin φ) • e 1 + sin (s / sin φ) • e 2 := by
  rfl

/-- The ambient latitude in terms of its pole and latitude direction. -/
@[simp] theorem latitudeAmbient_def (e : Fin 3 → E) (φ t s : ℝ) :
    latitudeAmbient e φ t s = cos (φ - t) • e 0 + sin (φ - t) • latitudeDirection e φ s := by
  rfl

section Orthonormal

variable (he : Orthonormal ℝ e)
include he

private theorem inner_e (i j : Fin 3) : ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp he i j

/-- The latitude direction is orthogonal to the pole. -/
private theorem inner_latitudeDirection_of_e_zero (φ s : ℝ) :
    ⟪e 0, latitudeDirection e φ s⟫_ℝ = 0 := by
  simp [latitudeDirection, inner_add_right, real_inner_smul_right, inner_e he]

/-- The derivative direction is orthogonal to the pole. -/
private theorem inner_latitudeDirectionDeriv_of_e_zero (φ s : ℝ) :
    ⟪e 0, latitudeDirectionDeriv e φ s⟫_ℝ = 0 := by
  simp [latitudeDirectionDeriv, inner_add_right, real_inner_smul_right, inner_e he]

/-- The latitude direction is a unit vector. -/
private theorem inner_latitudeDirection_self (φ s : ℝ) :
    ⟪latitudeDirection e φ s, latitudeDirection e φ s⟫_ℝ = 1 := by
  simp only [latitudeDirection, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_e he, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
    mul_one, add_zero, zero_add]
  nlinarith [Real.sin_sq_add_cos_sq (s / sin φ)]

/-- The latitude direction is orthogonal to its derivative direction. -/
private theorem inner_latitudeDirection_latitudeDirectionDeriv (φ s : ℝ) :
    ⟪latitudeDirection e φ s, latitudeDirectionDeriv e φ s⟫_ℝ = 0 := by
  simp only [latitudeDirection, latitudeDirectionDeriv, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_e he, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
  ring

/-- The derivative direction is a unit vector. -/
private theorem inner_latitudeDirectionDeriv_self (φ s : ℝ) :
    ⟪latitudeDirectionDeriv e φ s, latitudeDirectionDeriv e φ s⟫_ℝ = 1 := by
  simp only [latitudeDirectionDeriv, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_e he, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
    mul_one, add_zero, zero_add]
  nlinarith [Real.sin_sq_add_cos_sq (s / sin φ)]

private theorem inner_e0_e0 : ⟪e 0, e 0⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, he.1 0, one_pow]

private theorem inner_cos_sin_self (α φ s : ℝ) :
    ⟪cos α • e 0 + sin α • latitudeDirection e φ s,
      cos α • e 0 + sin α • latitudeDirection e φ s⟫_ℝ = 1 := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_e0_e0 he, inner_latitudeDirection_of_e_zero he, inner_latitudeDirection_self he,
    real_inner_comm (e 0)]
  nlinarith [Real.sin_sq_add_cos_sq α]

/-- The ambient latitudes lie on the unit sphere. -/
private theorem latitudeAmbient_mem_sphere (φ t s : ℝ) :
    latitudeAmbient e φ t s ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, latitudeAmbient,
    inner_cos_sin_self he, Real.sqrt_one]

end Orthonormal

variable (he : Orthonormal ℝ e)

/-- The latitude at polar angle `φ − t` from `e₀`, as a curve in the unit sphere parametrized
by `s`. For `t = 0` and `sin φ > 0` it is the arclength parametrization of the latitude at
polar angle `φ`. -/
def latitudeCurve (φ t : ℝ) : ℝ → sphere (0 : E) 1 :=
  Set.codRestrict (latitudeAmbient e φ t) (sphere (0 : E) 1)
    (latitudeAmbient_mem_sphere he φ t)

/-- The latitude curves in ambient coordinates. -/
@[simp] theorem coe_latitudeCurve (φ t s : ℝ) :
    (latitudeCurve he φ t s : E) = latitudeAmbient e φ t s := by
  exact Set.val_codRestrict_apply _ _ _ _

/-- The latitude curves are smooth. -/
theorem contMDiff_latitudeCurve (φ t : ℝ) :
    ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (latitudeCurve he φ t) := by
  refine ContDiff.contMDiff ?_ |>.codRestrict_sphere _
  unfold latitudeAmbient latitudeDirection
  fun_prop

private theorem hasDerivAt_latitudeDirection (φ s : ℝ) :
    HasDerivAt (latitudeDirection e φ) ((sin φ)⁻¹ • latitudeDirectionDeriv e φ s) s := by
  have h1 := (hasDerivAt_id' s).div_const (sin φ)
  exact ((h1.cos.smul_const (e 1)).add (h1.sin.smul_const (e 2))).congr_deriv (by
    simp only [latitudeDirectionDeriv, one_div]
    module)

/-- The derivative with respect to `s` of the phase derivative direction is
`−(sin φ)⁻¹ u(s)`. -/
private theorem hasDerivAt_latitudeDirectionDeriv (φ s : ℝ) :
    HasDerivAt (latitudeDirectionDeriv e φ) (-(sin φ)⁻¹ • latitudeDirection e φ s) s := by
  have h1 := (hasDerivAt_id' s).div_const (sin φ)
  exact ((h1.sin.neg.smul_const (e 1)).add (h1.cos.smul_const (e 2))).congr_deriv (by
    simp only [latitudeDirection, one_div]
    module)

private theorem hasDerivAt_latitudeAmbient (φ t s : ℝ) :
    HasDerivAt (latitudeAmbient e φ t)
      ((sin (φ - t) / sin φ) • latitudeDirectionDeriv e φ s) s :=
  ((hasDerivAt_const s (cos (φ - t) • e 0)).add
    ((hasDerivAt_latitudeDirection (e := e) φ s).const_smul (sin (φ - t)))).congr_deriv
      (by rw [zero_add, smul_smul, div_eq_mul_inv])

/-- The ambient velocity of the latitude curves. -/
private theorem mvfderiv_coe_curveVelocity_latitudeCurve (φ t s : ℝ) :
    mvfderiv (𝓡 n) ι (latitudeCurve he φ t s) (curveVelocity (𝓡 n) (latitudeCurve he φ t) s) =
      (sin (φ - t) / sin φ) • latitudeDirectionDeriv e φ s := by
  have hγ := (contMDiff_latitudeCurve (n := n) he φ t).mdifferentiable (by simp) s
  exact (hasDerivAt_comp_curve
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp))
    (hasMFDerivAt_curveVelocity hγ)).unique (hasDerivAt_latitudeAmbient φ t s)

/-- The speed of the latitude at polar angle `φ − t`, in the parameter of the latitude at
polar angle `φ`, is `|sin (φ − t)| / |sin φ|`. -/
private theorem norm_curveVelocity_latitudeCurve (φ t s : ℝ) :
    ‖curveVelocity (𝓡 n) (latitudeCurve he φ t) s‖ = |sin (φ - t)| / |sin φ| := by
  rw [norm_tangentSpace_sphere, mvfderiv_coe_curveVelocity_latitudeCurve, norm_smul,
    norm_eq_sqrt_real_inner (latitudeDirectionDeriv e φ s), inner_latitudeDirectionDeriv_self he,
    Real.sqrt_one, mul_one, Real.norm_eq_abs, abs_div]

/-- The latitude at polar angle `φ` has unit speed. -/
private theorem norm_curveVelocity_latitudeCurve_zero {φ : ℝ} (hφ : sin φ ≠ 0) (s : ℝ) :
    ‖curveVelocity (𝓡 n) (latitudeCurve he φ 0) s‖ = 1 := by
  rw [norm_curveVelocity_latitudeCurve he, sub_zero, div_self (abs_ne_zero.mpr hφ)]

/-- The pole `e₀` as a point of the unit sphere. -/
private def latitudePole : sphere (0 : E) 1 :=
  ⟨e 0, mem_sphere_zero_iff_norm.2 (he.1 0)⟩

/-- The pole, read in `E`, is `e₀`. -/
@[simp]
private theorem coe_latitudePole : (latitudePole he : E) = e 0 := by
  unfold latitudePole
  rfl

/-- The signed normalization `(sin φ)⁻¹ ∇h` of the height gradient, for `h = ⟪·, e₀⟫`.
It is unit when `sin φ ≠ 0`, points toward the pole `e₀` when `sin φ > 0`, and points away
when `sin φ < 0`. At polar angles (`sin φ = 0`) it is the zero vector. -/
def latitudeNormal (φ s : ℝ) : TangentSpace (𝓡 n) (latitudeCurve he φ 0 s) :=
  (sin φ)⁻¹ • mgradient (𝓡 n) (sphereHeight (latitudePole he)) (latitudeCurve he φ 0 s)

/-- In ambient coordinates the latitude normal is `sin φ e₀ − cos φ u(s)`. -/
theorem mvfderiv_coe_latitudeNormal {φ : ℝ} (hφ : sin φ ≠ 0) (s : ℝ) :
    mvfderiv (𝓡 n) ι (latitudeCurve he φ 0 s) (latitudeNormal he φ s) =
      sin φ • e 0 - cos φ • latitudeDirection e φ s := by
  have hh : sphereHeight (latitudePole he) = fun x : sphere (0 : E) 1 ↦ ⟪e 0, (x : E)⟫_ℝ :=
    funext fun x ↦ by rw [sphereHeight_apply, coe_latitudePole, real_inner_comm]
  rw [latitudeNormal, map_smul, hh, mvfderiv_coe_mgradient_inner_coe_sphere, coe_latitudeCurve]
  simp only [latitudeAmbient, sub_zero, inner_add_right, real_inner_smul_right, inner_e0_e0 he,
    inner_latitudeDirection_of_e_zero he, mul_zero, add_zero, mul_one]
  have h1 : (sin φ)⁻¹ * (1 - cos φ * cos φ) = sin φ := by
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have h2 : (sin φ)⁻¹ * (cos φ * sin φ) = cos φ := by
    field_simp
  calc _ = ((sin φ)⁻¹ * (1 - cos φ * cos φ)) • e 0 -
        ((sin φ)⁻¹ * (cos φ * sin φ)) • latitudeDirection e φ s := by module
    _ = _ := by rw [h1, h2]

/-- The latitude normal is a unit vector. -/
theorem norm_latitudeNormal {φ : ℝ} (hφ : sin φ ≠ 0) (s : ℝ) :
    ‖latitudeNormal (n := n) he φ s‖ = 1 := by
  have h : ⟪sin φ • e 0 - cos φ • latitudeDirection e φ s,
      sin φ • e 0 - cos φ • latitudeDirection e φ s⟫_ℝ = 1 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_e0_e0 he, inner_latitudeDirection_of_e_zero he, inner_latitudeDirection_self he,
    real_inner_comm (e 0)]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [norm_tangentSpace_sphere, mvfderiv_coe_latitudeNormal he hφ, norm_eq_sqrt_real_inner, h,
    Real.sqrt_one]

/-- **The normal exponential strip of a latitude.** At signed geodesic time `t`, the
exponential along `latitudeNormal` gives the ambient latitude at angle `φ − t`.
For `0 < φ < π`, the normal points toward the pole; for negative sine it points away.
Polar angles are excluded because their normal is zero. -/
theorem exponentialVariation_latitude {φ : ℝ} (hφ : sin φ ≠ 0) (s t : ℝ) :
    exponentialVariation (𝓡 n) (latitudeCurve he φ 0) (latitudeNormal he φ) t s =
      latitudeCurve he φ t s := by
  let q : sphere (0 : E) 1 :=
    ⟨mvfderiv (𝓡 n) ι (latitudeCurve he φ 0 s) (latitudeNormal he φ s),
      mem_sphere_zero_iff_norm.mpr (by
        rw [← norm_tangentSpace_sphere, norm_latitudeNormal he hφ])⟩
  rw [exponentialVariation_apply, riemannianExp_smul_eq_sphereGreatCircle _ q
    (inner_coe_mvfderiv_subtypeVal_sphere _ _) _ rfl]
  apply Subtype.ext
  rw [coe_sphereGreatCircle, coe_latitudeCurve, coe_latitudeCurve]
  simp only [q, mvfderiv_coe_latitudeNormal he hφ]
  simp only [latitudeAmbient, sub_zero, Real.cos_sub, Real.sin_sub]
  module

/-- The latitude normal is orthogonal to the latitude. -/
theorem inner_latitudeNormal_curveVelocity (φ s : ℝ) :
    ⟪latitudeNormal he φ s, curveVelocity (𝓡 n) (latitudeCurve he φ 0) s⟫_ℝ = 0 := by
  by_cases hφ : sin φ = 0
  · simp [latitudeNormal, hφ]
  rw [inner_tangentSpace_sphere, mvfderiv_coe_latitudeNormal he hφ,
    mvfderiv_coe_curveVelocity_latitudeCurve]
  simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    inner_latitudeDirectionDeriv_of_e_zero he, inner_latitudeDirection_latitudeDirectionDeriv he]
  ring

/-- **The geodesic curvature of a latitude.** The latitude at polar angle `φ` has signed
geodesic curvature `cot φ` with respect to `latitudeNormal`, which points toward the pole
for `0 < φ < π` (and whenever `sin φ > 0`). For negative sine the chosen normal points away;
at polar angles both the normal and the totalized curvature are zero. -/
theorem geodesicCurvature_latitude (φ s : ℝ) :
    geodesicCurvature (I := 𝓡 n) (latitudeCurve he φ 0 : ℝ → sphere (0 : E) 1)
      (latitudeNormal he φ) s = cos φ / sin φ := by
  by_cases hφ : sin φ = 0
  · simp [geodesicCurvature_def, latitudeNormal, hφ]
  set γ := latitudeCurve he φ 0
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 n) 2 γ := (contMDiff_latitudeCurve he φ 0).of_le (by simp)
  have hcoord := differentiableAt_sectionCoord_curveVelocity γ hγ.contMDiffOn isOpen_univ
    (mem_univ s)
  have hvel : (fun r ↦ mvfderiv (𝓡 n) ι (γ r) (curveVelocity (𝓡 n) γ r)) =
      fun r ↦ latitudeDirectionDeriv e φ r := funext fun r ↦ by
    rw [mvfderiv_coe_curveVelocity_latitudeCurve, sub_zero, div_self hφ, one_smul]
  have ha : HasDerivAt (fun r ↦ mvfderiv (𝓡 n) ι (γ r) (curveVelocity (𝓡 n) γ r))
      (-(sin φ)⁻¹ • latitudeDirection e φ s) s := by
    rw [hvel]
    exact hasDerivAt_latitudeDirectionDeriv φ s
  rw [geodesicCurvature_eq_inner_of_norm_curveVelocity_eq_one _
      (norm_curveVelocity_latitudeCurve_zero he hφ s), acceleration_def,
    (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n)).inner_alongCurve_eq_inner
      contMDiff_coe_sphere.contMDiffAt inner_tangentSpace_sphere
      (hγ.mdifferentiableAt (by simp)) hcoord ha,
    mvfderiv_coe_latitudeNormal he hφ]
  simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (e 0), inner_latitudeDirection_of_e_zero he, inner_latitudeDirection_self he]
  ring

/-- The density of the normal strip is `|sin (φ − t)| / |sin φ|`, interpreted as zero at the poles.
For a polar angle in `(0, π)` the denominator is `sin φ`. -/
theorem norm_curveVelocity_exponentialVariation_latitude (φ s t : ℝ) :
    ‖curveVelocity (𝓡 n)
      (exponentialVariation (𝓡 n) (latitudeCurve he φ 0) (latitudeNormal he φ) t) s‖ =
      |sin (φ - t)| / |sin φ| := by
  by_cases hφ : sin φ = 0
  · have h : exponentialVariation (𝓡 n) (latitudeCurve he φ 0) (latitudeNormal he φ) t =
        latitudeCurve he φ 0 := by
      funext s
      simp [exponentialVariation_apply, latitudeNormal, hφ]
    rw [h, norm_curveVelocity_latitudeCurve, hφ, abs_zero, div_zero, div_zero]
  have h : exponentialVariation (𝓡 n) (latitudeCurve he φ 0) (latitudeNormal he φ) t =
      latitudeCurve he φ t := funext fun q ↦ exponentialVariation_latitude he hφ q t
  rw [h, norm_curveVelocity_latitudeCurve he]

private theorem sin_sub_pos_of_mem_Ioo {φ t : ℝ} (ht : t ∈ Ioo (φ - π) φ) :
    0 < sin (φ - t) :=
  sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])

/-- The normal derivative of the strip density on `φ − π < t < φ`. -/
theorem hasDerivAt_norm_curveVelocity_exponentialVariation_latitude {φ : ℝ}
    (hφ : 0 < sin φ) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (φ - π) φ) :
    HasDerivAt (fun τ ↦ ‖curveVelocity (𝓡 n)
      (exponentialVariation (𝓡 n) (latitudeCurve he φ 0) (latitudeNormal he φ) τ) s‖)
      (-cos (φ - t) / sin φ) t := by
  refine ((((hasDerivAt_id' t).const_sub φ).sin).div_const (sin φ)
    |>.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  rw [norm_curveVelocity_exponentialVariation_latitude he, abs_of_pos hφ,
    abs_of_pos (sin_sub_pos_of_mem_Ioo hx)]

/-- The initial normal derivative of the density is minus the signed geodesic curvature. -/
theorem hasDerivAt_norm_curveVelocity_exponentialVariation_latitude_zero (φ s : ℝ) :
    HasDerivAt (fun t ↦ ‖curveVelocity (𝓡 n)
      (exponentialVariation (𝓡 n) (latitudeCurve he φ 0) (latitudeNormal he φ) t) s‖)
      (-geodesicCurvature (I := 𝓡 n) (latitudeCurve he φ 0) (latitudeNormal he φ) s) 0 := by
  rw [geodesicCurvature_latitude he]
  simp only [norm_curveVelocity_exponentialVariation_latitude he]
  have h := (((hasDerivAt_id' (0 : ℝ)).const_sub φ).sin)
  rcases lt_trichotomy (sin φ) 0 with hneg | hzero | hpos
  · have h0 : sin (φ - 0) < 0 := by simpa using hneg
    refine (((hasDerivAt_abs_neg h0).comp 0 h).div_const |sin φ|).congr_deriv ?_
    simp [abs_of_neg hneg, div_neg_eq_neg_div]
  · simpa [hzero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have h0 : 0 < sin (φ - 0) := by simpa using hpos
    refine (((hasDerivAt_abs_pos h0).comp 0 h).div_const |sin φ|).congr_deriv ?_
    simp [abs_of_pos hpos, neg_div]

/-- The density of the equator's normal strip is `|cos t|`, and its signed geodesic curvature
with respect to its latitude normal is zero. -/
theorem norm_curveVelocity_exponentialVariation_equator (s t : ℝ) :
    ‖curveVelocity (𝓡 n) (exponentialVariation (𝓡 n) (latitudeCurve he (π / 2) 0)
      (latitudeNormal he (π / 2)) t) s‖ = |cos t| ∧
    geodesicCurvature (I := 𝓡 n) (latitudeCurve he (π / 2) 0)
      (latitudeNormal he (π / 2)) s = 0 := by
  simp [norm_curveVelocity_exponentialVariation_latitude he, geodesicCurvature_latitude he,
    sin_pi_div_two_sub]

/-- The latitude's normal strip density satisfies the scalar Jacobi equation `a'' + a = 0` on
the interval `φ − π < t < φ`. -/
theorem deriv_deriv_norm_curveVelocity_exponentialVariation_latitude {φ : ℝ}
    (hφ : 0 < sin φ) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (φ - π) φ) :
    let a : ℝ → ℝ := fun τ ↦ ‖curveVelocity (𝓡 n)
      (exponentialVariation (𝓡 n) (latitudeCurve he φ 0) (latitudeNormal he φ) τ) s‖
    deriv (deriv a) t + a t = 0 := by
  dsimp only
  rw [norm_curveVelocity_exponentialVariation_latitude he, abs_of_pos hφ,
    abs_of_pos (sin_sub_pos_of_mem_Ioo ht)]
  have heq : (fun τ ↦ deriv (fun u ↦ ‖curveVelocity (𝓡 n)
      (exponentialVariation (𝓡 n) (latitudeCurve he φ 0) (latitudeNormal he φ) u) s‖) τ)
      =ᶠ[𝓝 t] fun τ ↦ -cos (φ - τ) / sin φ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    exact (hasDerivAt_norm_curveVelocity_exponentialVariation_latitude he hφ s hτ).deriv
  have hd : HasDerivAt (fun τ ↦ -cos (φ - τ) / sin φ) (-sin (φ - t) / sin φ) t := by
    refine ((((hasDerivAt_id' t).const_sub φ).cos).neg.div_const (sin φ)).congr_deriv ?_
    ring
  rw [heq.deriv_eq, hd.deriv]
  ring

/-- The latitude strip of the round two-sphere satisfies `a'' + (Scal / 2) a = 0`
on `φ − π < t < φ`. -/
theorem deriv_deriv_norm_curveVelocity_exponentialVariation_latitude_add_scalarCurvature_mul
    [Fact (finrank ℝ E = 2 + 1)] {φ : ℝ} (hφ : 0 < sin φ) (s : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (φ - π) φ) :
    let F := exponentialVariation (𝓡 2) (latitudeCurve he φ 0) (latitudeNormal he φ)
    let a : ℝ → ℝ := fun τ ↦ ‖curveVelocity (𝓡 2) (F τ) s‖
    deriv (deriv a) t + (leviCivitaConnection (𝓡 2) (sphere (0 : E) 1)).scalarCurvature
      (F t s) / 2 * a t = 0 := by
  dsimp only
  rw [scalarCurvature_sphere]
  have hK : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [hK, one_mul]
  exact deriv_deriv_norm_curveVelocity_exponentialVariation_latitude (n := 2) he hφ s ht

/-- The integral of the parallel speed over one period is the parallel latitude's length. -/
theorem integral_norm_curveVelocity_exponentialVariation_latitude {φ : ℝ}
    (hφ : 0 < sin φ) (t : ℝ) :
    (∫ s in 0..2 * π * sin φ, ‖curveVelocity (𝓡 n)
      (exponentialVariation (𝓡 n) (latitudeCurve he φ 0) (latitudeNormal he φ) t) s‖) =
      2 * π * |sin (φ - t)| := by
  simp only [norm_curveVelocity_exponentialVariation_latitude he, abs_of_pos hφ,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- The parallel latitude's length derivative is the integral of the density derivative and is
`−2π cos (φ − t)` on `φ − π < t < φ`. -/
theorem hasDerivAt_integral_norm_curveVelocity_exponentialVariation_latitude {φ : ℝ}
    (hφ : 0 < sin φ) {t : ℝ} (ht : t ∈ Ioo (φ - π) φ) :
    HasDerivAt (fun τ ↦ ∫ s in 0..2 * π * sin φ, ‖curveVelocity (𝓡 n)
      (exponentialVariation (𝓡 n) (latitudeCurve he φ 0) (latitudeNormal he φ) τ) s‖)
      (-2 * π * cos (φ - t)) t ∧
    (∫ s in 0..2 * π * sin φ, deriv (fun τ ↦ ‖curveVelocity (𝓡 n)
      (exponentialVariation (𝓡 n) (latitudeCurve he φ 0) (latitudeNormal he φ) τ) s‖) t) =
      -2 * π * cos (φ - t) := by
  refine ⟨?_, ?_⟩
  · refine ((((hasDerivAt_id' t).const_sub φ).sin).const_mul (2 * π)
      |>.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    rw [integral_norm_curveVelocity_exponentialVariation_latitude he hφ,
      abs_of_pos (sin_sub_pos_of_mem_Ioo hx)]
  · calc
      _ = ∫ _s in 0..2 * π * sin φ, -cos (φ - t) / sin φ :=
        intervalIntegral.integral_congr fun s _ ↦
          (hasDerivAt_norm_curveVelocity_exponentialVariation_latitude he hφ s ht).deriv
      _ = _ := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp

end TauCeti
