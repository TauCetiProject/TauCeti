/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Normed.Operator.Conformal
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Pow.Real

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
* `TauCeti.dist_inversion_right_le_dist`: inversion moves a point outside the closed ball no
  farther from any point of the closed ball.
* `TauCeti.lipschitzWith_one_ite_inversion`: fixing the closed ball and inverting the points
  outside it is `1`-Lipschitz.
* `TauCeti.inversion_eq_conj_reciprocal`: inversion in an `RCLike` field is
  `z ↦ c + R ^ 2 / conj (z - c)`.
* `EuclideanGeometry.contDiffAt_inversion`: inversion is analytic away from its centre.
* `EuclideanGeometry.eNorm_inversion_sub_inversion` and
  `EuclideanGeometry.eNorm_inversion_sub_center`: distances involving inverted points, as extended
  nonnegative norms.
* `TauCeti.snd_inversion`: the last coordinate of inversion about a centre in `E × {0}`.
* `AffineIsometry.map_inversion`: an affine isometry carries inversion in the sphere of centre `c`
  and radius `R` to inversion in the sphere of centre `f c` and radius `R`.
* `LinearIsometry.map_inversion`: the same for a linear isometry.
* `EuclideanGeometry.norm_inversion_zero`, `EuclideanGeometry.norm_inversion_zero_one`: the norm
  of the inversion about the origin.
* `EuclideanGeometry.norm_sub_rpow_eq_norm_rpow_mul_inversion_zero_one`: powers of `‖x - a‖`
  in terms of the inversion of `x`.
* `EuclideanGeometry.inv_lt_norm_inversion_iff`, `EuclideanGeometry.norm_inversion_lt_inv_iff`:
  the inversion about the origin in the unit sphere exchanges the regions `‖v‖ < r` and
  `r⁻¹ < ‖w‖`.
* `EuclideanGeometry.inner_fderiv_inversion`: inversion is conformal, its derivative scales inner
  products by `(R / dist x c) ^ 4`.
* `EuclideanGeometry.isConformalMap_fderiv_inversion`: away from the centre, the derivative of an
  inversion of nonzero radius is a conformal linear map.
* `EuclideanGeometry.norm_fderiv_inversion_le`: the operator norm of the derivative of an inversion
  is at most `(R / dist x c) ^ 2`.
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

/-- Powers of the distance to a point `a` in terms of the inversion `x* = x / ‖x‖²` in the unit
sphere: `‖x - a‖ ^ p = ‖x‖ ^ p (1 - 2 ⟪x*, a⟫ + ‖a‖² ‖x*‖²) ^ (p / 2)`. The second factor extends
smoothly to `x* = 0`, so this is an expansion of `‖x - a‖ ^ p` at infinity. -/
theorem norm_sub_rpow_eq_norm_rpow_mul_inversion_zero_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {x : V} (hx : x ≠ 0) (a : V) (p : ℝ) :
    ‖x - a‖ ^ p = ‖x‖ ^ p *
      (1 - 2 * ⟪inversion 0 1 x, a⟫ + ‖a‖ ^ 2 * ‖inversion 0 1 x‖ ^ 2) ^ (p / 2) := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h : ‖x - a‖ ^ 2 = ‖x‖ ^ 2 *
      (1 - 2 * ⟪inversion 0 1 x, a⟫ + ‖a‖ ^ 2 * ‖inversion 0 1 x‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_inversion_zero_one, inversion_def]
    simp only [dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, real_inner_smul_left]
    field_simp
  have h0 : 0 ≤ 1 - 2 * ⟪inversion 0 1 x, a⟫ + ‖a‖ ^ 2 * ‖inversion 0 1 x‖ ^ 2 :=
    nonneg_of_mul_nonneg_right (h ▸ sq_nonneg _) (by positivity)
  rw [← Real.sq_rpow_div_two (norm_nonneg (x - a)) p, h, Real.mul_rpow (sq_nonneg _) h0,
    Real.sq_rpow_div_two hx'.le]

/-- Inversion about the origin turns scalar multiplication into multiplication by the reciprocal. -/
theorem inversion_zero_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R a : ℝ) (v : V) :
    inversion 0 R (a • v) = a⁻¹ • inversion 0 R v := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hv : v = 0
  · simp [hv]
  simp only [inversion, dist_zero_right, norm_smul, Real.norm_eq_abs,
    vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul]
  congr 1
  rw [div_pow, div_pow, mul_pow, sq_abs]
  field_simp [ha, norm_ne_zero_iff.2 hv]

/-- The distance between two inverted points, as an extended nonnegative norm. -/
theorem eNorm_inversion_sub_inversion {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {c x y : V} (hx : x ≠ c) (hy : y ≠ c) (R : ℝ) :
    ‖inversion c R x - inversion c R y‖ₑ =
      ENNReal.ofReal (R ^ 2) * ‖x - y‖ₑ / (‖x - c‖ₑ * ‖y - c‖ₑ) := by
  have hdist := dist_inversion_inversion hx hy R
  simp only [dist_eq_norm] at hdist
  rw [← ofReal_norm, hdist, div_mul_eq_mul_div,
    ENNReal.ofReal_div_of_pos (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hy))), ENNReal.ofReal_mul (sq_nonneg R),
    ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm]

/-- The distance from an inverted point to the centre, as an extended nonnegative norm. -/
theorem eNorm_inversion_sub_center {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {c x : V} (hx : x ≠ c) (R : ℝ) :
    ‖inversion c R x - c‖ₑ = ENNReal.ofReal (R ^ 2) / ‖x - c‖ₑ := by
  have ha : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  simp only [← ofReal_norm]
  rw [← dist_eq_norm (inversion c R x) c, dist_inversion_center, dist_eq_norm,
    ENNReal.ofReal_div_of_pos ha]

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

/-- Under inversion in the unit sphere, a nonzero vector has image of norm at least `r⁻¹`
exactly when its norm is at most `r`. -/
theorem inv_le_norm_inversion_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r : ℝ} (hr : 0 < r) {v : V} (hv : v ≠ 0) :
    r⁻¹ ≤ ‖inversion (0 : V) 1 v‖ ↔ ‖v‖ ≤ r := by
  rw [norm_inversion_zero_one, inv_le_inv₀ hr (norm_pos_iff.2 hv)]

/-- Under inversion in the unit sphere, a nonzero vector has image of norm at most `r⁻¹`
exactly when its norm is at least `r`. -/
theorem norm_inversion_le_inv_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r : ℝ} (hr : 0 < r) {v : V} (hv : v ≠ 0) :
    ‖inversion (0 : V) 1 v‖ ≤ r⁻¹ ↔ r ≤ ‖v‖ := by
  rw [norm_inversion_zero_one, inv_le_inv₀ (norm_pos_iff.2 hv) hr]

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

/-- **Inversion is conformal**: away from its centre, the derivative of the inversion in a sphere of
nonzero radius is a conformal linear map. -/
theorem isConformalMap_fderiv_inversion {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c x : V} {R : ℝ} (hR : R ≠ 0) (hx : x ≠ c) :
    IsConformalMap (fderiv ℝ (inversion c R) x) :=
  have : R / dist x c ≠ 0 := div_ne_zero hR (dist_ne_zero.2 hx)
  (isConformalMap_iff _).2 ⟨(R / dist x c) ^ 4, by positivity, inner_fderiv_inversion c x R⟩

/-- The derivative of the inversion of centre `c` and radius `R` at `x` has norm at most
`(R / dist x c) ^ 2`. -/
theorem norm_fderiv_inversion_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c x : V) (R : ℝ) : ‖fderiv ℝ (inversion c R) x‖ ≤ (R / dist x c) ^ 2 := by
  rw [fderiv_inversion, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (LinearIsometry.norm_toContinuousLinearMap_le
    (ℝ ∙ (x - c))ᗮ.reflection.toLinearIsometry)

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

/-- Inversion in a sphere moves a point `z` outside the closed ball no farther from any point `y` of
the closed ball: `dist y (inversion c R z) ≤ dist y z`. The closed ball lies on the side of the
perpendicular bisector of `z` and its inverse that contains the inverse. -/
theorem dist_inversion_right_le_dist {c y z : P} {R : ℝ} (hy : dist y c ≤ R)
    (hz : R ≤ dist z c) : dist y (inversion c R z) ≤ dist y z := by
  have hR : 0 ≤ R := dist_nonneg.trans hy
  rcases (dist_nonneg : 0 ≤ dist z c).eq_or_lt with hs | hs
  · -- The point `z` is the centre, so `R = 0` and `y` is the centre too.
    rw [← hs] at hz
    rw [dist_eq_zero.1 hs.symm, dist_le_zero.1 (hy.trans_eq (le_antisymm hz hR)), inversion_self]
  -- In vectors from the centre, with `k = (R / ‖w‖)²`, compare `‖u - k w‖` with `‖u - w‖`.
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V y z, ← vsub_sub_vsub_cancel_right y _ c,
    inversion_vsub_center, ← vsub_sub_vsub_cancel_right y z c]
  set u := y -ᵥ c
  set w := z -ᵥ c
  set k := (R / dist z c) ^ 2
  have hw : ‖w‖ = dist z c := (dist_eq_norm_vsub V z c).symm
  have hu : ‖u‖ ≤ R := (dist_eq_norm_vsub V y c).symm.trans_le hy
  have hks : k * dist z c ^ 2 = R ^ 2 := by
    simp only [k]
    field_simp
  have hk0 : 0 ≤ k := sq_nonneg _
  have hk1 : k ≤ 1 := pow_le_one₀ (div_nonneg hR hs.le) ((div_le_one hs).2 hz)
  have huw : inner ℝ u w ≤ R * dist z c :=
    (real_inner_le_norm u w).trans (by rw [hw]; exact mul_le_mul_of_nonneg_right hu hs.le)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs,
    abs_of_nonneg hk0, mul_pow, hw]
  -- `‖u - w‖² - ‖u - k w‖² = (1 - k) ((1 + k) ‖w‖² - 2 ⟪u, w⟫) ≥ (1 - k) (‖w‖ - R)² ≥ 0`.
  nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sq_nonneg (dist z c - R)),
    mul_le_mul_of_nonneg_left huw (sub_nonneg.2 hk1)]

/-- The map that fixes the closed ball of centre `c` and radius `R ≥ 0` and inverts the points
outside it in its sphere is `1`-Lipschitz. Outside the ball inversion shrinks distances
(`EuclideanGeometry.dist_inversion_inversion`), and it moves a point outside no farther from the
points of the ball (`TauCeti.dist_inversion_right_le_dist`). -/
theorem lipschitzWith_one_ite_inversion (c : P) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 fun x ↦ if dist x c ≤ R then x else inversion c R x := by
  set F : P → P := fun x ↦ if dist x c ≤ R then x else inversion c R x
  have hmix : ∀ x y, dist x c ≤ R → ¬dist y c ≤ R → dist (F x) (F y) ≤ dist x y :=
    fun x y hx hy ↦ by
      simp only [F, hx, hy, ↓reduceIte]
      exact dist_inversion_right_le_dist hx (not_le.1 hy).le
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  by_cases hx : dist x c ≤ R <;> by_cases hy : dist y c ≤ R
  · simp only [F, hx, hy, ↓reduceIte, le_rfl]
  · exact hmix x y hx hy
  · rw [dist_comm, dist_comm x]
    exact hmix y x hy hx
  · simp only [F, hx, hy, ↓reduceIte]
    have hx' : R < dist x c := not_le.1 hx
    have hy' : R < dist y c := not_le.1 hy
    rw [dist_inversion_inversion (dist_pos.1 (hR.trans_lt hx')) (dist_pos.1 (hR.trans_lt hy'))]
    refine mul_le_of_le_one_left dist_nonneg
      ((div_le_one (mul_pos (hR.trans_lt hx') (hR.trans_lt hy'))).2 ?_)
    rw [sq]
    exact mul_le_mul hx'.le hy'.le hR (hR.trans hx'.le)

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
