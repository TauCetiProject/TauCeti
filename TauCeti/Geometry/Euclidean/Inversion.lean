/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Inversion: the punctured space, analyticity, isometries, and orientation

Inversion in a sphere of positive radius exchanges the punctured open ball with the exterior of the
closed ball (`TauCeti.dist_inversion_center_lt_iff`, `TauCeti.lt_dist_inversion_center_iff`). For a
nonzero radius it restricts to an involutive self-homeomorphism of the complement of its centre
(`TauCeti.inversionHomeomorph`). In an `RCLike` field it is given by the conjugate-reciprocal
formula `c + R ^ 2 / conj (z - c)`, which in `ℂ` is the classical formula for reflection in a
circle.

Inversion is analytic away from its centre (`EuclideanGeometry.contDiffAt_inversion`). This
extends the smooth regularity provided by Mathlib's `ContDiffAt.inversion` to the analytic order.

Inversion in a sphere (`EuclideanGeometry.inversion c R`) is defined from the distance to the
centre and the vector from the centre, both of which an affine isometry preserves. So an affine
isometry carries the inversion in a sphere to the inversion in the image sphere, and a linear
isometry fixing the centre commutes with the inversion. This is the compatibility used to compare
inversion charts of the closed unit balls of two inner product spaces along a linear isometry.

For a nonzero radius `R`, the derivative of the inversion at a point `x ≠ c` is a positive
multiple of the reflection in the hyperplane orthogonal to `x - c` (`hasFDerivAt_inversion`). So
inversion is conformal, and it preserves the metric `⟪u, v⟫ / dist x c ^ 2` on the complement of
`c`, the product metric of a cylinder in polar coordinates about `c`. In finite positive dimension
`n` the determinant of the derivative is `-(R / dist x c) ^ (2 * n)`, which is negative away from
the centre: inversion reverses orientation. A transition
between two inversion charts whose linear isometries lie in the same orientation class is a
composite of two inversions and a linear isometry of positive determinant, so it preserves
orientation. This is how the inversion charts of the closed unit ball attached to the isometries
of one orientation class give an oriented atlas.

## Main results

* `TauCeti.inversionHomeomorph`: inversion as a self-homeomorphism of the complement of its centre.
* `TauCeti.inversion_eq_conj_reciprocal`: inversion in an `RCLike` field is
  `z ↦ c + R ^ 2 / conj (z - c)`.
* `EuclideanGeometry.contDiffAt_inversion`: inversion is analytic away from its centre.
* `TauCeti.snd_inversion`: the last coordinate of inversion about a centre in `E × {0}`.
* `AffineIsometry.map_inversion`: an affine isometry carries inversion in the sphere of centre `c`
  and radius `R` to inversion in the sphere of centre `f c` and radius `R`.
* `LinearIsometry.map_inversion`: the same for a linear isometry.
* `EuclideanGeometry.norm_inversion_zero`, `EuclideanGeometry.norm_inversion_zero_one`: the norm
  of the inversion about the origin.
* `EuclideanGeometry.inv_lt_norm_inversion_iff`, `EuclideanGeometry.norm_inversion_lt_inv_iff`:
  the inversion about the origin in the unit sphere exchanges the regions `‖v‖ < r` and
  `r⁻¹ < ‖w‖`.
* `EuclideanGeometry.inversion_zero_one`: the inversion about the origin in the unit sphere is
  `z ↦ z / ‖z‖²`.
* `EuclideanGeometry.dist_inversion_zero_one_add_sub_sq`,
  `EuclideanGeometry.inversion_zero_one_add_sub_mem_ball`,
  `EuclideanGeometry.one_half_lt_inner_inversion_zero_one_sub_sub`: the inversion about a point
  `c - a` of the sphere of radius `‖a‖` about `c` carries the half-space `{z | 1/2 < ⟪z, a⟫}`
  (translated by `c - a`) into the ball, and the ball into that half-space. It also carries the
  closed half-space `{z | 1/2 ≤ ⟪z, a⟫}` into the closed ball and the hyperplane
  `{z | ⟪z, a⟫ = 1/2}` into the sphere
  (`EuclideanGeometry.inversion_zero_one_add_sub_mem_closedBall`,
  `EuclideanGeometry.inversion_zero_one_add_sub_mem_sphere`).
* `EuclideanGeometry.inner_fderiv_inversion`: inversion is conformal, its derivative scales inner
  products by `(R / dist x c) ^ 4`.
* `EuclideanGeometry.inner_fderiv_inversion_div_dist_sq`: inversion preserves the cylinder metric
  `⟪u, v⟫ / dist x c ^ 2`.
* `LinearIsometryEquiv.map_inversion_zero`: a linear isometry equivalence commutes with inversion
  in a sphere about `0`.
* `EuclideanGeometry.det_fderiv_inversion`: the Jacobian determinant of an inversion.
* `EuclideanGeometry.det_fderiv_inversion_neg`: the derivative of an inversion has negative
  determinant.
-/

public section

open EuclideanGeometry
open scoped ComplexConjugate ContDiff RealInnerProductSpace

namespace EuclideanGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inversion in a sphere is `C^n`, including analytic, away from its centre. -/
theorem contDiffAt_inversion {c x : E} {R : ℝ} {n : ℕ∞ω} (hx : x ≠ c) :
    ContDiffAt ℝ n (inversion c R) x := by
  have h : ContDiffAt ℝ n (fun y : E ↦ R / dist y c) x :=
    contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const hx) (dist_ne_zero.2 hx)
  exact ((h.pow 2).smul (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const

end EuclideanGeometry

variable {V V₂ P P₂ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂]
  [NormedAddTorsor V₂ P₂]

/-- An affine isometry carries the inversion in the sphere of centre `c` and radius `R` to the
inversion in the sphere of centre `f c` and radius `R`. -/
theorem AffineIsometry.map_inversion (f : P →ᵃⁱ[ℝ] P₂) (c : P) (R : ℝ) (x : P) :
    f (inversion c R x) = inversion (f c) R (f x) := by
  simp only [inversion, f.map_vadd, f.linearIsometry.map_smul, f.map_vsub, f.dist_map]

/-- A linear isometry carries the inversion in the sphere of centre `c` and radius `R` to the
inversion in the sphere of centre `f c` and radius `R`. -/
theorem LinearIsometry.map_inversion (f : V →ₗᵢ[ℝ] V₂) (c : V) (R : ℝ) (x : V) :
    f (inversion c R x) = inversion (f c) R (f x) :=
  f.toAffineIsometry.map_inversion c R x

/-- A linear isometry equivalence fixes `0`, so it commutes with the inversion in a sphere about
`0`. -/
theorem LinearIsometryEquiv.map_inversion_zero (f : V ≃ₗᵢ[ℝ] V₂) (R : ℝ) (x : V) :
    f (inversion 0 R x) = inversion 0 R (f x) := by
  simpa using f.toLinearIsometry.map_inversion 0 R x

namespace EuclideanGeometry

/-- The derivative of inversion away from its centre is a continuous linear equivalence. -/
noncomputable def inversionFDerivEquiv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c z : V) (R : ℝ) (hR : R ≠ 0) (hz : z ≠ c) : V ≃L[ℝ] V :=
  ((ℝ ∙ (z - c))ᗮ.reflection).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 ((R / dist z c) ^ 2)
      (pow_ne_zero _ (div_ne_zero hR (dist_ne_zero.mpr hz)))))

/-- The inversion derivative equivalence represents the actual Fréchet derivative. -/
theorem hasFDerivAt_inversionFDerivEquiv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (c z : V) (R : ℝ)
    (hR : R ≠ 0) (hz : z ≠ c) :
    HasFDerivAt (inversion c R) (inversionFDerivEquiv c z R hR hz).toContinuousLinearMap z := by
  convert hasFDerivAt_inversion hz using 1
  ext v
  -- Reflection followed by scalar multiplication evaluates to Mathlib’s derivative formula.
  rfl

/-- The norm of the inversion about the origin in a sphere of radius `R`. -/
@[simp]
theorem norm_inversion_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ℝ) (x : V) : ‖inversion (0 : V) R x‖ = R ^ 2 / ‖x‖ := by
  simpa only [dist_zero_right] using dist_inversion_center (0 : V) x R

/-- The norm of the inversion about the origin in the unit sphere is the inverse norm. -/
theorem norm_inversion_zero_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : V) : ‖inversion (0 : V) 1 x‖ = ‖x‖⁻¹ := by
  rw [norm_inversion_zero, one_pow, one_div]

/-- The inversion about the origin in the unit sphere carries the region `‖v‖ < r` onto
`r⁻¹ < ‖w‖`. -/
theorem inv_lt_norm_inversion_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r : ℝ} (hr : 0 < r) {v : V} (hv : v ≠ 0) :
    r⁻¹ < ‖inversion (0 : V) 1 v‖ ↔ ‖v‖ < r := by
  rw [norm_inversion_zero_one, inv_lt_inv₀ hr (norm_pos_iff.2 hv)]

/-- The inversion about the origin in the unit sphere carries the region `r < ‖v‖` onto
`‖w‖ < r⁻¹`. -/
theorem norm_inversion_lt_inv_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r : ℝ} (hr : 0 < r) {v : V} (hv : v ≠ 0) :
    ‖inversion (0 : V) 1 v‖ < r⁻¹ ↔ r < ‖v‖ := by
  rw [norm_inversion_zero_one, inv_lt_inv₀ (norm_pos_iff.2 hv) hr]

/-- The inversion about the origin in the unit sphere is `z ↦ z / ‖z‖²`. -/
theorem inversion_zero_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (z : V) :
    inversion (0 : V) 1 z = (‖z‖ ^ 2)⁻¹ • z := by
  simp [inversion]

section SphereThroughCentre

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c a z : V} {R : ℝ}

/-- **The image of a sphere through the centre of inversion.** Let `‖a‖ = R`, so that the sphere
of radius `R` about `c` passes through `c - a`. For every `z`, the point `c - a + z / ‖z‖²`
satisfies `dist (c - a + z / ‖z‖²) c ^ 2 - R² = ‖z‖⁻² (1 - 2 ⟪z, a⟫)`. -/
theorem dist_inversion_zero_one_add_sub_sq (ha : ‖a‖ = R) (z : V) :
    dist (inversion 0 1 z + (c - a)) c ^ 2 - R ^ 2 = (‖z‖ ^ 2)⁻¹ * (1 - 2 * ⟪z, a⟫) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [ha]
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [dist_eq_norm, show inversion 0 1 z + (c - a) - c = inversion 0 1 z - a by abel, ← ha,
    inversion_zero_one, norm_sub_sq_real, norm_smul, inner_smul_left, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  simp only [RCLike.conj_to_real]
  field_simp
  ring

/-- The inversion about the origin in the unit sphere, followed by the translation by `c - a`,
carries the closed half-space `{z | 1/2 ≤ ⟪z, a⟫}` into the closed ball of radius `R = ‖a‖`
about `c`. -/
theorem inversion_zero_one_add_sub_mem_closedBall (ha : ‖a‖ = R) (hz : 1 / 2 ≤ ⟪z, a⟫) :
    inversion 0 1 z + (c - a) ∈ Metric.closedBall c R := by
  have h := dist_inversion_zero_one_add_sub_sq (c := c) ha z
  rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (ha ▸ norm_nonneg a)]
  nlinarith [mul_nonneg (inv_nonneg.2 (sq_nonneg ‖z‖)) (by linarith : 0 ≤ 2 * ⟪z, a⟫ - 1)]

/-- The inversion about the origin in the unit sphere, followed by the translation by `c - a`,
carries the open half-space `{z | 1/2 < ⟪z, a⟫}` into the ball of radius `R = ‖a‖` about `c`. -/
theorem inversion_zero_one_add_sub_mem_ball (ha : ‖a‖ = R) (hz : 1 / 2 < ⟪z, a⟫) :
    inversion 0 1 z + (c - a) ∈ Metric.ball c R := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [inner_zero_left] at hz
    norm_num at hz
  have h := dist_inversion_zero_one_add_sub_sq (c := c) ha z
  rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (ha ▸ norm_nonneg a)]
  nlinarith [mul_pos (inv_pos.2 (pow_pos (norm_pos_iff.2 hz0) 2))
    (by linarith : 0 < 2 * ⟪z, a⟫ - 1)]

/-- The inversion about the origin in the unit sphere, followed by the translation by `c - a`,
carries the hyperplane `{z | ⟪z, a⟫ = 1/2}` into the sphere of radius `R = ‖a‖` about `c`. -/
theorem inversion_zero_one_add_sub_mem_sphere (ha : ‖a‖ = R) (hz : ⟪z, a⟫ = 1 / 2) :
    inversion 0 1 z + (c - a) ∈ Metric.sphere c R := by
  have h := dist_inversion_zero_one_add_sub_sq (c := c) ha z
  rw [hz] at h
  rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg (ha ▸ norm_nonneg a)]
  linarith

/-- Conversely, the inversion about the point `c - a` of the sphere of radius `R = ‖a‖` about `c`
carries the ball into the open half-space `{z | 1/2 < ⟪z, a⟫}`. -/
theorem one_half_lt_inner_inversion_zero_one_sub_sub (ha : ‖a‖ = R) {x : V}
    (hx : x ∈ Metric.ball c R) : 1 / 2 < ⟪inversion 0 1 (x - (c - a)), a⟫ := by
  have hxa : x - (c - a) ≠ 0 := sub_ne_zero.2 fun h ↦ (Metric.mem_ball.1 hx).ne <| by
    rw [h, dist_eq_norm, sub_sub_cancel_left, norm_neg, ha]
  have hz : inversion (0 : V) 1 (x - (c - a)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_inversion_zero_one]
    exact inv_ne_zero (norm_ne_zero_iff.2 hxa)
  have h := dist_inversion_zero_one_add_sub_sq (c := c) ha (inversion 0 1 (x - (c - a)))
  rw [inversion_inversion (0 : V) one_ne_zero, sub_add_cancel] at h
  have hpos : 0 < (‖inversion (0 : V) 1 (x - (c - a))‖ ^ 2)⁻¹ :=
    inv_pos.2 (pow_pos (norm_pos_iff.2 hz) 2)
  have h2 : dist x c ^ 2 < R ^ 2 :=
    (sq_lt_sq₀ dist_nonneg (dist_nonneg.trans (Metric.mem_ball.1 hx).le)).2 (Metric.mem_ball.1 hx)
  by_contra hcon
  nlinarith [mul_nonneg hpos.le (by linarith : 0 ≤ 1 - 2 * ⟪inversion (0 : V) 1 (x - (c - a)), a⟫)]

end SphereThroughCentre

/-- **Inversion is conformal**: its derivative at `x` multiplies inner products by
`(R / dist x c) ^ 4`. At the centre both sides vanish. -/
theorem inner_fderiv_inversion {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c x : V) (R : ℝ) (u v : V) :
    inner ℝ (fderiv ℝ (inversion c R) x u) (fderiv ℝ (inversion c R) x v) =
      (R / dist x c) ^ 4 * inner ℝ u v := by
  simp only [fderiv_inversion, FunLike.coe_smul, Pi.smul_apply,
    real_inner_smul_left, real_inner_smul_right, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.inner_map_map]
  ring

/-- **Inversion preserves the cylinder metric.** The metric `⟪u, v⟫ / dist x c ^ 2` on the
complement of `c`, which in polar coordinates about `c` is the product metric of the cylinder
`ℝ × S`, is invariant under the inversion in a sphere of nonzero radius about `c`. -/
theorem inner_fderiv_inversion_div_dist_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (c x : V) {R : ℝ} (hR : R ≠ 0) (u v : V) :
    inner ℝ (fderiv ℝ (inversion c R) x u) (fderiv ℝ (inversion c R) x v) /
        dist (inversion c R x) c ^ 2 =
      inner ℝ u v / dist x c ^ 2 := by
  rw [inner_fderiv_inversion, dist_inversion_center]
  rcases eq_or_ne (dist x c) 0 with hx | hx
  · simp [hx]
  · field_simp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The Jacobian determinant of inversion**: in a nontrivial space of finite dimension `n`,
`LinearMap.det (fderiv ℝ (inversion c R) x) = -(R / dist x c) ^ (2 * n)` for every point `x` and
every radius `R`. Away from the centre the derivative is `(R / dist x c) ^ 2` times the reflection
in the hyperplane orthogonal to `x - c`, whose determinant is `-1`. At the centre `fderiv` is `0`
and both sides vanish: for `R ≠ 0` the inversion is not differentiable there, so `fderiv` takes
its default value `0`, while for `R = 0` the inversion is constant. -/
theorem det_fderiv_inversion [Nontrivial F] (c x : F) (R : ℝ) :
    LinearMap.det (fderiv ℝ (inversion c R) x : F →ₗ[ℝ] F) =
      -(R / dist x c) ^ (2 * Module.finrank ℝ F) := by
  rcases eq_or_ne x c with rfl | hx
  · simp [Module.finrank_pos.ne']
  have hK : Module.finrank ℝ (ℝ ∙ (x - c))ᗮᗮ = 1 := by
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (sub_ne_zero.2 hx)]
  have hrefl : (((ℝ ∙ (x - c))ᗮ.reflection : F →L[ℝ] F) : F →ₗ[ℝ] F) =
      (ℝ ∙ (x - c))ᗮ.reflection.toLinearMap := LinearMap.ext fun v ↦ by simp
  have hdet : LinearMap.det (((ℝ ∙ (x - c))ᗮ.reflection : F →L[ℝ] F) : F →ₗ[ℝ] F) = -1 := by
    rw [hrefl, Submodule.det_reflection, hK, pow_one]
  rw [fderiv_inversion, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, hdet]
  ring

/-- **Inversion reverses orientation**: away from its centre, the derivative of the inversion in a
sphere of nonzero radius has negative determinant. -/
theorem det_fderiv_inversion_neg {c x : F} {R : ℝ} (hR : R ≠ 0) (hx : x ≠ c) :
    LinearMap.det (fderiv ℝ (inversion c R) x : F →ₗ[ℝ] F) < 0 := by
  have : Nontrivial F := ⟨⟨x, c, hx⟩⟩
  have : R / dist x c ≠ 0 := div_ne_zero hR (dist_ne_zero.2 hx)
  rw [det_fderiv_inversion, neg_lt_zero, pow_mul]
  positivity

end EuclideanGeometry

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The last coordinate of the inversion in a sphere centred on the boundary hyperplane. -/
theorem snd_inversion (a : E) (R : ℝ) (p : WithLp 2 (E × ℝ)) :
    (EuclideanGeometry.inversion (WithLp.toLp 2 (a, 0)) R p).snd =
      (R / dist p (WithLp.toLp 2 (a, 0))) ^ 2 * p.snd := by
  simp [EuclideanGeometry.inversion]

/-- Inversion in a sphere of positive radius sends a point other than the centre into the open
ball exactly when the point lies outside the closed ball. -/
@[simp]
theorem dist_inversion_center_lt_iff {c x : P} {R : ℝ} (hR : 0 < R) (hx : x ≠ c) :
    dist (inversion c R x) c < R ↔ R < dist x c := by
  rw [dist_inversion_center, div_lt_iff₀ (dist_pos.2 hx), sq, mul_lt_mul_iff_right₀ hR]

/-- Inversion in a sphere of positive radius sends a point other than the centre outside the
closed ball exactly when the point lies in the open ball. -/
@[simp]
theorem lt_dist_inversion_center_iff {c x : P} {R : ℝ} (hR : 0 < R) (hx : x ≠ c) :
    R < dist (inversion c R x) c ↔ dist x c < R := by
  rw [dist_inversion_center, lt_div_iff₀ (dist_pos.2 hx), sq, mul_lt_mul_iff_right₀ hR]

/-- Inversion in a sphere of nonzero radius restricts to a self-homeomorphism of the complement of
its centre. -/
noncomputable def inversionHomeomorph (c : P) {R : ℝ} (hR : R ≠ 0) :
    ({c}ᶜ : Set P) ≃ₜ ({c}ᶜ : Set P) where
  toFun x := ⟨inversion c R x, (inversion_eq_center hR).not.2 x.property⟩
  invFun x := ⟨inversion c R x, (inversion_eq_center hR).not.2 x.property⟩
  left_inv x := Subtype.ext (inversion_inversion c hR x)
  right_inv x := Subtype.ext (inversion_inversion c hR x)
  continuous_toFun :=
    (continuousOn_const.inversion continuousOn_const continuousOn_id fun _ ↦ id).domRestrict
      |>.subtype_mk _
  continuous_invFun :=
    (continuousOn_const.inversion continuousOn_const continuousOn_id fun _ ↦ id).domRestrict
      |>.subtype_mk _

/-- The restricted inversion homeomorphism acts by inversion. -/
@[simp]
theorem coe_inversionHomeomorph_apply (c : P) {R : ℝ} (hR : R ≠ 0) (x : ({c}ᶜ : Set P)) :
    (inversionHomeomorph c hR x : P) = inversion c R x :=
  (rfl)

/-- The restricted inversion homeomorphism is its own inverse. -/
@[simp]
theorem inversionHomeomorph_symm (c : P) {R : ℝ} (hR : R ≠ 0) :
    (inversionHomeomorph c hR).symm = inversionHomeomorph c hR :=
  Homeomorph.ext fun x ↦ (inversionHomeomorph c hR).symm_apply_eq.2 <|
    Subtype.ext (inversion_inversion c hR x).symm

/-- In an `RCLike` field, inversion in the sphere of centre `c` and radius `R` is given by the
conjugate-reciprocal formula; in `ℂ` this is the standard formula for reflection in a circle. -/
theorem inversion_eq_conj_reciprocal {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (R : ℝ) (z : 𝕜) :
    inversion c R z = c + (R : 𝕜) ^ 2 / conj (z - c) := by
  simp only [inversion, vsub_eq_sub, vadd_eq_add, dist_eq_norm, RCLike.real_smul_eq_coe_mul]
  push_cast
  rw [add_comm, div_pow, ← RCLike.conj_mul]
  rcases eq_or_ne (z - c) 0 with h | h
  · simp [h]
  · field_simp

end TauCeti
