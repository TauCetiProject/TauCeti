/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.UnitInterval

/-!
# Homeomorphisms onto the unit balls of normed spaces

A continuous linear equivalence `L : E ≃L[ℝ] F` of real normed spaces carries the closed unit ball
of `E` onto a convex body of `F`, which is usually not the closed unit ball of `F`.  Rescaling
each ray through the origin by the ratio of the gauges of the two convex bodies, which is Mathlib's
`gaugeRescaleHomeomorph`, corrects this: the result
`ContinuousLinearEquiv.unitBallHomeomorph L : E ≃ₜ F` is a homeomorphism carrying the open unit
ball, the closed unit ball and the unit sphere of `E` onto those of `F`.

The typical use compares the closed unit ball of the sup norm on `Fin n → ℝ`, which is the domain
of the characteristic maps of a CW complex, with the Euclidean unit disk.

Mathlib's radial homeomorphism `Homeomorph.unitBall : E ≃ₜ ball 0 1` of a real seminormed space onto
its open unit ball, followed by the inclusion of the open unit ball in the closed unit ball, is an
open embedding of `E` into the closed unit ball. It lets a chart valued in `E` be read as a chart
valued in the closed unit ball.

For `1 < R`, `OpenPartialHomeomorph.univBall 0 R` is the radial parametrization of the open ball
of radius `R`. The parameter `(√(R² - 1))⁻¹` is the radius whose sphere is carried onto the unit
sphere.

## Main declarations

* `ContinuousLinearEquiv.unitBallHomeomorph`: the rescaled homeomorphism.
* `ContinuousLinearEquiv.exists_nonneg_unitBallHomeomorph_eq_smul`: it keeps directions, sending
  `x` to a nonnegative multiple of `L x`.
* `ContinuousLinearEquiv.unitBallHomeomorph_apply_of_norm_map`: for a norm-preserving `L` it is `L`
  itself.
* `ContinuousLinearEquiv.image_unitBallHomeomorph_closedBall`,
  `ContinuousLinearEquiv.image_unitBallHomeomorph_ball` and
  `ContinuousLinearEquiv.image_unitBallHomeomorph_sphere`: it matches the closed unit balls, the
  open unit balls and the unit spheres.
* `ContinuousLinearEquiv.norm_unitBallHomeomorph_le_one_iff` and its variants: the same
  statements read pointwise on norms, for the homeomorphism and its inverse.
* `TauCeti.isOpenEmbedding_inclusion_comp_unitBall`: `E` embeds openly in its closed unit ball.
* `Homeomorph.unitBall_symm_apply_coe`: the inverse radial map in explicit coordinates.
* `OpenPartialHomeomorph.univBall_apply` and `OpenPartialHomeomorph.univBall_symm_apply`: the
  radial map onto a ball and its inverse, in explicit coordinates.
* `OpenPartialHomeomorph.isOpenEmbedding_univBall`, `OpenPartialHomeomorph.univBall_eq_center_iff`
  and `OpenPartialHomeomorph.univBall_mem_ball`: the radial map onto a ball is an open embedding
  into that ball sending only `0` to the centre.
* `OpenPartialHomeomorph.dist_univBall`, `OpenPartialHomeomorph.dist_univBall_lt_one_iff` and
  `OpenPartialHomeomorph.dist_univBall_eq_one_iff`: the radial displacement formula and its
  unit-ball and unit-sphere criteria about any centre, with `norm_univBall` and its variants at
  centre zero.
* `OpenPartialHomeomorph.univBall_image_ball` and
  `OpenPartialHomeomorph.univBall_image_sphere`: the ball and sphere of the radius given by
  `TauCeti.unitBallParameter` are carried onto the unit ball and sphere about any centre.
* `OpenPartialHomeomorph.univBall_unitBallParameter_smul`: the parameter multiple of a unit
  vector is sent to that vector.
* `TauCeti.unitBallParameter`, `TauCeti.unitBallParameter_def` and
  `TauCeti.unitBallParameter_sq_mul`: the parameter `(√(R² - 1))⁻¹` and its defining identities.
* `TauCeti.cubeHomeomorphClosedBall`: the cube `I^N` is the closed unit ball of the sup norm on
  `N → ℝ`, through `t ↦ 2 * t - 1` in every coordinate.
* `TauCeti.nonempty_homeomorph_cube_closedBall`: the closed unit ball of a real normed space of
  finite dimension `k` is homeomorphic to the cube `Iᵏ`.
* `TauCeti.sphereHomeomorphOfFinrankEq` and `TauCeti.closedBallHomeomorphOfFinrankEq`: the unit
  spheres, and the closed unit balls, of two finite-dimensional real normed spaces of the same
  dimension are homeomorphic.
* `TauCeti.nonempty_homeomorph_closedBall_of_convex`: a compact convex set with nonempty interior
  is homeomorphic to a closed ball of the same dimension.
* `TauCeti.nonempty_homeomorph_Icc_prod_closedBall`: a nondegenerate closed rectangle is
  homeomorphic to the closed unit ball of any two-dimensional real normed space.
-/

public section

noncomputable section

open Metric Set Topology

variable {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- The inverse of `unitBall` in explicit radial coordinates. -/
theorem Homeomorph.unitBall_symm_apply_coe (y : ball (0 : W) 1) :
    (Homeomorph.unitBall.symm y : W) = (Real.sqrt (1 - ‖y.val‖ ^ 2))⁻¹ • y.val :=
  -- Compose the explicit formulas as terms: the intermediate subtypes are the source and target
  -- of the partial homeomorphism rather than `ball 0 1`, so `simp` cannot chain the rewrites.
  (Homeomorph.unitBall_symm_apply y).trans
    ((OpenPartialHomeomorph.toHomeomorphSourceTarget_symm_apply_coe
      (OpenPartialHomeomorph.univUnitBall (E := W)) y).trans
      (OpenPartialHomeomorph.univUnitBall_symm_apply y.val))

variable {P : Type*} [PseudoMetricSpace P] [NormedAddTorsor W P]

/-- Mathlib's radial map `OpenPartialHomeomorph.univBall c r` of `W` onto the ball of radius
`r > 0` about `c`, in explicit coordinates: `x ↦ r x / √(1 + ‖x‖²) +ᵥ c`. -/
theorem OpenPartialHomeomorph.univBall_apply {r : ℝ} (hr : 0 < r) (c : P) (x : W) :
    univBall c r x = (r / √(1 + ‖x‖ ^ 2)) • x +ᵥ c := by
  rw [univBall, dite_eq_left_of_eq_true (eq_true hr)]
  -- `trans'` has no `apply` lemma: by definition it applies `univUnitBall`, then `unitBallBall`.
  change unitBallBall c r hr (univUnitBall x) = _
  rw [unitBallBall_apply, univUnitBall_apply, smul_smul, div_eq_mul_inv]

/-- The inverse of the radial map `OpenPartialHomeomorph.univBall c r` onto the ball of radius
`r > 0` about `c`, in explicit coordinates: `y ↦ (y -ᵥ c) / √(r² - dist y c ²)`. -/
theorem OpenPartialHomeomorph.univBall_symm_apply {r : ℝ} (hr : 0 < r) (c y : P) :
    (univBall c r).symm y = (√(r ^ 2 - dist y c ^ 2))⁻¹ • (y -ᵥ c) := by
  rw [univBall, dite_eq_left_of_eq_true (eq_true hr)]
  -- `trans'` has no `symm_apply` lemma: by definition its inverse applies the inverse of
  -- `unitBallBall`, then that of `univUnitBall`.
  change univUnitBall.symm ((unitBallBall c r hr).symm y) = _
  have hsq : √(r ^ 2 - dist y c ^ 2) = r * √(1 - ‖r⁻¹ • (y -ᵥ c)‖ ^ 2) := by
    have h : r ^ 2 - dist y c ^ 2 = r ^ 2 * (1 - ‖r⁻¹ • (y -ᵥ c)‖ ^ 2) := by
      simp [norm_smul, abs_of_pos hr, dist_eq_norm_vsub W]
      field_simp
    rw [h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  simp [unitBallBall_symm_apply, univUnitBall_symm_apply, smul_smul, hsq, mul_comm]

/-- Mathlib's radial map `OpenPartialHomeomorph.univBall c r` is an open embedding of `W`. -/
theorem OpenPartialHomeomorph.isOpenEmbedding_univBall (c : P) (r : ℝ) :
    IsOpenEmbedding (univBall c r : W → P) :=
  (univBall c r).isOpenEmbedding (univBall_source c r)

/-- Mathlib's radial map `OpenPartialHomeomorph.univBall c r` sends only `0` to the centre `c`. -/
@[simp]
theorem OpenPartialHomeomorph.univBall_eq_center_iff {c : P} {r : ℝ} {x : W} :
    univBall c r x = c ↔ x = 0 :=
  ⟨fun h ↦ (isOpenEmbedding_univBall c r).injective (h.trans (univBall_apply_zero c r).symm),
    fun h ↦ h ▸ univBall_apply_zero c r⟩

/-- Mathlib's radial map `OpenPartialHomeomorph.univBall c r` takes values in the ball of radius
`r > 0` about `c`. -/
theorem OpenPartialHomeomorph.univBall_mem_ball {r : ℝ} (hr : 0 < r) (c : P) (x : W) :
    univBall c r x ∈ ball c r := by
  rw [← univBall_target c hr]
  exact (univBall c r).map_source (by simp [univBall_source])

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial parameter `(√(R ^ 2 - 1))⁻¹`; it is zero when `|R| ≤ 1`. -/
def unitBallParameter (R : ℝ) : ℝ := (√(R ^ 2 - 1))⁻¹

/-- The radial parameter is the reciprocal square root of `R ^ 2 - 1`. -/
theorem unitBallParameter_def (R : ℝ) : unitBallParameter R = (√(R ^ 2 - 1))⁻¹ :=
  (rfl)

private theorem sq_sub_one_pos {R : ℝ} (hR : 1 < R) : 0 < R ^ 2 - 1 := by
  have h₁ : 0 < R - 1 := sub_pos.mpr hR
  have h₂ : 0 < R + 1 := by linarith
  nlinarith [mul_pos h₁ h₂]

/-- The radial parameter is positive when `1 < R`. -/
theorem unitBallParameter_pos {R : ℝ} (hR : 1 < R) : 0 < unitBallParameter R := by
  rw [unitBallParameter_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (sq_sub_one_pos hR))

private theorem unitBallParameter_mul_sqrt_aux {R : ℝ} (hR : 1 < R) :
    unitBallParameter R * √(R ^ 2 - 1) = 1 := by
  have hk : 0 < R ^ 2 - 1 := sq_sub_one_pos hR
  have hD : 0 < √(R ^ 2 - 1) := Real.sqrt_pos.mpr hk
  simpa only [unitBallParameter_def] using inv_mul_cancel₀ hD.ne'

/-- The squared radial parameter cancels `R ^ 2 - 1` when `1 < R`. -/
theorem unitBallParameter_sq_mul {R : ℝ} (hR : 1 < R) :
    (unitBallParameter R) ^ 2 * (R ^ 2 - 1) = 1 := by
  have hk : 0 < R ^ 2 - 1 := sq_sub_one_pos hR
  calc
    (unitBallParameter R) ^ 2 * (R ^ 2 - 1) =
        (unitBallParameter R) ^ 2 * (√(R ^ 2 - 1)) ^ 2 := by
      rw [Real.sq_sqrt hk.le]
    _ = (unitBallParameter R * √(R ^ 2 - 1)) ^ 2 := by
      rw [mul_pow]
    _ = 1 := by rw [unitBallParameter_mul_sqrt_aux hR, one_pow]

end TauCeti

namespace OpenPartialHomeomorph

/-- `univBall c r` rescales displacement from `c` by `s ↦ r * s / √(1+s²)`. -/
theorem dist_univBall {r : ℝ} (hr : 0 < r) (c : P) (x : W) :
    dist (univBall c r x) c = r * ‖x‖ / √(1 + ‖x‖ ^ 2) := by
  have hsum : 0 < 1 + ‖x‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)
  have hs : 0 < √(1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hsum
  have hRdiv : 0 ≤ r / √(1 + ‖x‖ ^ 2) := div_nonneg hr.le hs.le
  rw [OpenPartialHomeomorph.univBall_apply hr, dist_eq_norm_vsub W, vadd_vsub]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hRdiv]
  ring

/-- `univBall 0 r` rescales norms by `s ↦ r * s / √(1+s²)`. -/
theorem norm_univBall {r : ℝ} (hr : 0 < r) (x : W) :
    ‖univBall (0 : W) r x‖ = r * ‖x‖ / √(1 + ‖x‖ ^ 2) := by
  simpa only [dist_zero_right] using dist_univBall hr (0 : W) x

/-- For `1 < R`, the point `univBall c R x` lies in the open unit ball about `c` if and only if
`‖x‖ < unitBallParameter R`. -/
theorem dist_univBall_lt_one_iff {R : ℝ} (hR : 1 < R) (c : P) (x : W) :
    dist (univBall c R x) c < 1 ↔ ‖x‖ < TauCeti.unitBallParameter R := by
  rw [dist_univBall (zero_lt_one.trans hR), div_lt_one (by positivity),
    Real.lt_sqrt (mul_nonneg (zero_lt_one.trans hR).le (norm_nonneg x)),
    ← sq_lt_sq₀ (norm_nonneg x) (TauCeti.unitBallParameter_pos hR).le]
  constructor
  · intro h
    by_contra hn
    have hle : (TauCeti.unitBallParameter R) ^ 2 ≤ ‖x‖ ^ 2 := le_of_not_gt hn
    have hm := mul_le_mul_of_nonneg_right hle (TauCeti.sq_sub_one_pos hR).le
    nlinarith only [h, hm, TauCeti.unitBallParameter_sq_mul hR]
  · intro h
    have hm := mul_lt_mul_of_pos_right h (TauCeti.sq_sub_one_pos hR)
    nlinarith only [h, hm, TauCeti.unitBallParameter_sq_mul hR]

/-- For `1 < R`, the point `univBall 0 R x` lies in the open unit ball about the origin if and only
if `‖x‖ < unitBallParameter R`. -/
theorem norm_univBall_lt_one_iff {R : ℝ} (hR : 1 < R) (x : W) :
    ‖univBall (0 : W) R x‖ < 1 ↔ ‖x‖ < TauCeti.unitBallParameter R := by
  simpa only [dist_zero_right] using dist_univBall_lt_one_iff hR (0 : W) x

/-- For `1 < R`, the point `univBall c R x` lies on the unit sphere about `c` if and only if
`‖x‖ = unitBallParameter R`. -/
theorem dist_univBall_eq_one_iff {R : ℝ} (hR : 1 < R) (c : P) (x : W) :
    dist (univBall c R x) c = 1 ↔ ‖x‖ = TauCeti.unitBallParameter R := by
  have hRs : 0 ≤ R * ‖x‖ := mul_nonneg (zero_lt_one.trans hR).le (norm_nonneg x)
  rw [dist_univBall (zero_lt_one.trans hR), div_eq_one_iff_eq (by positivity),
    ← sq_eq_sq₀ hRs (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    ← sq_eq_sq₀ (norm_nonneg x) (TauCeti.unitBallParameter_pos hR).le]
  constructor
  · intro h
    apply mul_right_cancel₀ (TauCeti.sq_sub_one_pos hR).ne'
    nlinarith only [h, TauCeti.unitBallParameter_sq_mul hR]
  · intro h
    have hm := congrArg (fun z : ℝ => z * (R ^ 2 - 1)) h
    nlinarith only [hm, TauCeti.unitBallParameter_sq_mul hR]

/-- For `1 < R`, the point `univBall 0 R x` lies on the unit sphere about the origin if and only if
`‖x‖ = unitBallParameter R`. -/
theorem norm_univBall_eq_one_iff {R : ℝ} (hR : 1 < R) (x : W) :
    ‖univBall (0 : W) R x‖ = 1 ↔ ‖x‖ = TauCeti.unitBallParameter R := by
  simpa only [dist_zero_right] using dist_univBall_eq_one_iff hR (0 : W) x

/-- The radial parametrization maps the parameter ball to the unit ball about `c`. -/
theorem univBall_image_ball {R : ℝ} (hR : 1 < R) (c : P) :
    univBall c R '' ball (0 : W) (TauCeti.unitBallParameter R) = ball c 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball]
    exact (dist_univBall_lt_one_iff hR c x).mpr (mem_ball_zero_iff.mp hx)
  · intro hy
    have hyball : y ∈ ball c R := mem_ball.mpr ((mem_ball.mp hy).trans hR)
    let x := (univBall c R).symm y
    have hxy : univBall c R x = y := (univBall c R).right_inv (by
      rw [univBall_target c (zero_lt_one.trans hR)]
      exact hyball)
    refine ⟨x, mem_ball_zero_iff.mpr ?_, hxy⟩
    apply (dist_univBall_lt_one_iff hR c x).mp
    rw [hxy]
    exact mem_ball.mp hy

/-- The radial parametrization maps the parameter sphere to the unit sphere about `c`. -/
theorem univBall_image_sphere {R : ℝ} (hR : 1 < R) (c : P) :
    univBall c R '' sphere (0 : W) (TauCeti.unitBallParameter R) = sphere c 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_sphere]
    exact (dist_univBall_eq_one_iff hR c x).mpr (mem_sphere_zero_iff_norm.mp hx)
  · intro hy
    have hyball : y ∈ ball c R := mem_ball.mpr ((mem_sphere.mp hy).trans_lt hR)
    let x := (univBall c R).symm y
    have hxy : univBall c R x = y := (univBall c R).right_inv (by
      rw [univBall_target c (zero_lt_one.trans hR)]
      exact hyball)
    refine ⟨x, mem_sphere_zero_iff_norm.mpr ?_, hxy⟩
    apply (dist_univBall_eq_one_iff hR c x).mp
    rw [hxy]
    exact mem_sphere.mp hy

/-- The radial parametrization sends the parameter multiple of a unit vector to that vector. -/
theorem univBall_unitBallParameter_smul {R : ℝ} (hR : 1 < R) {u : W} (hu : ‖u‖ = 1) :
    univBall (0 : W) R (TauCeti.unitBallParameter R • u) = u := by
  have ha : 0 < TauCeti.unitBallParameter R := TauCeti.unitBallParameter_pos hR
  have hs : √(1 + (TauCeti.unitBallParameter R) ^ 2) = R * TauCeti.unitBallParameter R := by
    rw [← Real.sqrt_sq (mul_nonneg (zero_lt_one.trans hR).le ha.le)]
    congr 1
    nlinarith only [TauCeti.unitBallParameter_sq_mul hR]
  rw [OpenPartialHomeomorph.univBall_apply (zero_lt_one.trans hR)]
  simp only [vadd_eq_add, add_zero, norm_smul, Real.norm_of_nonneg ha.le, hu, mul_one,
    smul_smul, hs]
  rw [show R / (R * TauCeti.unitBallParameter R) * TauCeti.unitBallParameter R = 1 by
    field_simp, one_smul]

end OpenPartialHomeomorph

namespace ContinuousLinearEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (L : E ≃L[ℝ] F)

/-- The homeomorphism `E ≃ₜ F` obtained from a continuous linear equivalence `L : E ≃L[ℝ] F` by
rescaling each ray through the origin so that the image `L '' closedBall 0 1` of the closed unit
ball of `E` lands on the closed unit ball of `F` (`gaugeRescaleHomeomorph`). -/
def unitBallHomeomorph : E ≃ₜ F :=
  L.toHomeomorph.trans <| gaugeRescaleHomeomorph (L '' closedBall 0 1) (closedBall 0 1)
    ((convex_closedBall 0 1).linear_image L.toLinearMap)
    (by simpa using
      L.toHomeomorph.isOpenMap.image_mem_nhds (closedBall_mem_nhds (0 : E) one_pos))
    ((NormedSpace.isVonNBounded_closedBall ℝ E 1).image L.toContinuousLinearMap)
    (convex_closedBall 0 1) (closedBall_mem_nhds 0 one_pos)
    (NormedSpace.isVonNBounded_closedBall ℝ F 1)

lemma unitBallHomeomorph_apply (x : E) :
    L.unitBallHomeomorph x = gaugeRescale (L '' closedBall 0 1) (closedBall 0 1) (L x) :=
  (rfl)

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` keeps directions: it sends `x` to a nonnegative
multiple of `L x`, the ratio of the gauges of the two convex bodies at `L x`. -/
theorem exists_nonneg_unitBallHomeomorph_eq_smul (x : E) :
    ∃ r : ℝ, 0 ≤ r ∧ L.unitBallHomeomorph x = r • L x :=
  ⟨gauge (L '' closedBall 0 1) (L x) / gauge (closedBall 0 1) (L x),
    div_nonneg (gauge_nonneg _) (gauge_nonneg _),
    by rw [unitBallHomeomorph_apply, gaugeRescale_def]⟩

/-- If `L` preserves norms, it already carries the closed unit ball onto the closed unit ball, so no
rescaling is needed: `ContinuousLinearEquiv.unitBallHomeomorph L` is `L` itself. -/
theorem unitBallHomeomorph_apply_of_norm_map (hL : ∀ x, ‖L x‖ = ‖x‖) (x : E) :
    L.unitBallHomeomorph x = L x := by
  have himage : L '' closedBall 0 1 = closedBall 0 1 := by
    simpa using ({ L.toLinearEquiv with norm_map' := hL } : E ≃ₗᵢ[ℝ] F).image_closedBall 0 1
  rw [unitBallHomeomorph_apply, himage,
    gaugeRescale_self_apply (absorbent_nhds_zero (closedBall_mem_nhds 0 one_pos))
      (NormedSpace.isVonNBounded_closedBall ℝ _ 1)]

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` carries the closed unit ball onto the closed unit
ball. -/
@[simp]
theorem image_unitBallHomeomorph_closedBall :
    L.unitBallHomeomorph '' closedBall 0 1 = closedBall 0 1 := by
  have h := image_gaugeRescaleHomeomorph_closure
    (s := L '' closedBall 0 1) (t := closedBall (0 : F) 1)
    ((convex_closedBall 0 1).linear_image L.toLinearMap)
    (by simpa using
      L.toHomeomorph.isOpenMap.image_mem_nhds (closedBall_mem_nhds (0 : E) one_pos))
    ((NormedSpace.isVonNBounded_closedBall ℝ E 1).image L.toContinuousLinearMap)
    (convex_closedBall 0 1)
    (closedBall_mem_nhds (0 : F) one_pos) (NormedSpace.isVonNBounded_closedBall ℝ F 1)
  have hcl : IsClosed (L '' closedBall (0 : E) 1) :=
    L.toHomeomorph.isClosedMap _ isClosed_closedBall
  rw [hcl.closure_eq, closure_closedBall] at h
  rw [← h, image_image]
  -- `unitBallHomeomorph L` is by definition `L` followed by the gauge rescaling.
  rfl

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` carries the open unit ball onto the open unit
ball. -/
@[simp]
theorem image_unitBallHomeomorph_ball :
    L.unitBallHomeomorph '' ball 0 1 = ball 0 1 := by
  simpa only [interior_closedBall _ one_ne_zero, image_unitBallHomeomorph_closedBall] using
    L.unitBallHomeomorph.image_interior (closedBall 0 1)

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` carries the unit sphere onto the unit sphere. -/
@[simp]
theorem image_unitBallHomeomorph_sphere :
    L.unitBallHomeomorph '' sphere 0 1 = sphere 0 1 := by
  simpa only [frontier_closedBall _ one_ne_zero, image_unitBallHomeomorph_closedBall] using
    L.unitBallHomeomorph.image_frontier (closedBall 0 1)

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` preserves the condition `‖x‖ ≤ 1`. -/
@[simp]
theorem norm_unitBallHomeomorph_le_one_iff {x : E} :
    ‖L.unitBallHomeomorph x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  simpa using (L.unitBallHomeomorph.injective.mem_set_image.symm.trans
    (Set.ext_iff.1 L.image_unitBallHomeomorph_closedBall (L.unitBallHomeomorph x))).symm

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` preserves the condition `‖x‖ < 1`. -/
@[simp]
theorem norm_unitBallHomeomorph_lt_one_iff {x : E} :
    ‖L.unitBallHomeomorph x‖ < 1 ↔ ‖x‖ < 1 := by
  simpa using (L.unitBallHomeomorph.injective.mem_set_image.symm.trans
    (Set.ext_iff.1 L.image_unitBallHomeomorph_ball (L.unitBallHomeomorph x))).symm

/-- `ContinuousLinearEquiv.unitBallHomeomorph L` preserves the condition `‖x‖ = 1`. -/
@[simp]
theorem norm_unitBallHomeomorph_eq_one_iff {x : E} :
    ‖L.unitBallHomeomorph x‖ = 1 ↔ ‖x‖ = 1 := by
  simpa using (L.unitBallHomeomorph.injective.mem_set_image.symm.trans
    (Set.ext_iff.1 L.image_unitBallHomeomorph_sphere (L.unitBallHomeomorph x))).symm

/-- The inverse of `ContinuousLinearEquiv.unitBallHomeomorph L` preserves the condition
`‖y‖ ≤ 1`. -/
@[simp]
theorem norm_unitBallHomeomorph_symm_le_one_iff {y : F} :
    ‖L.unitBallHomeomorph.symm y‖ ≤ 1 ↔ ‖y‖ ≤ 1 := by
  simpa using (L.norm_unitBallHomeomorph_le_one_iff (x := L.unitBallHomeomorph.symm y)).symm

/-- The inverse of `ContinuousLinearEquiv.unitBallHomeomorph L` preserves the condition
`‖y‖ < 1`. -/
@[simp]
theorem norm_unitBallHomeomorph_symm_lt_one_iff {y : F} :
    ‖L.unitBallHomeomorph.symm y‖ < 1 ↔ ‖y‖ < 1 := by
  simpa using (L.norm_unitBallHomeomorph_lt_one_iff (x := L.unitBallHomeomorph.symm y)).symm

/-- The inverse of `ContinuousLinearEquiv.unitBallHomeomorph L` preserves the condition
`‖y‖ = 1`. -/
@[simp]
theorem norm_unitBallHomeomorph_symm_eq_one_iff {y : F} :
    ‖L.unitBallHomeomorph.symm y‖ = 1 ↔ ‖y‖ = 1 := by
  simpa using (L.norm_unitBallHomeomorph_eq_one_iff (x := L.unitBallHomeomorph.symm y)).symm

end ContinuousLinearEquiv

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial homeomorphism `Homeomorph.unitBall` of `E` onto its open unit ball, followed by the
inclusion of the open unit ball in the closed unit ball, is an open embedding of `E` into the
closed unit ball. -/
theorem isOpenEmbedding_inclusion_comp_unitBall :
    IsOpenEmbedding (inclusion (ball_subset_closedBall (x := (0 : E)) (ε := 1)) ∘
      Homeomorph.unitBall) :=
  (IsOpenEmbedding.inclusion _ (isOpen_ball.preimage continuous_subtypeVal)).comp
    Homeomorph.unitBall.isOpenEmbedding

section Cube

open unitInterval

variable (N : Type*) [Fintype N]

/-- The cube `I^N` is the closed unit ball of the sup norm on `N → ℝ`, through the affine
homeomorphism `t ↦ 2 * t - 1` of `I` onto `[-1, 1]` in every coordinate
(`TauCeti.coe_cubeHomeomorphClosedBall_apply`). -/
def cubeHomeomorphClosedBall : (N → I) ≃ₜ closedBall (0 : N → ℝ) 1 :=
  -- Apply the affine interval homeomorphism coordinatewise, then identify the product of
  -- intervals with the closed unit ball of the sup norm.
  let a : (N → I) ≃ₜ (N → Icc (-1 : ℝ) 1) :=
    Homeomorph.piCongrRight fun _ ↦ (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm
  let b : (N → Icc (-1 : ℝ) 1) ≃ₜ univ.pi (fun _ : N ↦ Icc (-1 : ℝ) 1) :=
    { toEquiv := (Equiv.Set.univPi _).symm
      continuous_toFun := (continuous_pi fun i ↦
        continuous_subtypeVal.comp (continuous_apply i)).subtype_mk _
      continuous_invFun := continuous_pi fun i ↦
        ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _ }
  have h : univ.pi (fun _ : N ↦ Icc (-1 : ℝ) 1) = closedBall (0 : N → ℝ) 1 := by
    simp [closedBall_pi _ zero_le_one, Real.closedBall_eq_Icc]
  a.trans <| b.trans <| Homeomorph.setCongr h

variable {N}

@[simp]
theorem coe_cubeHomeomorphClosedBall_apply (y : N → I) (i : N) :
    (cubeHomeomorphClosedBall N y : N → ℝ) i = 2 * (y i : ℝ) - 1 := by
  -- The last two homeomorphisms only forget the coordinatewise interval membership proofs.
  have h : (cubeHomeomorphClosedBall N y : N → ℝ) i =
      ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm (y i) : ℝ) :=
    rfl
  rw [h, iccHomeoI_symm_apply_coe]
  ring

@[simp]
theorem coe_cubeHomeomorphClosedBall_symm_apply (z : closedBall (0 : N → ℝ) 1) (i : N) :
    (((cubeHomeomorphClosedBall N).symm z i : I) : ℝ) = ((z : N → ℝ) i + 1) / 2 := by
  have h := coe_cubeHomeomorphClosedBall_apply ((cubeHomeomorphClosedBall N).symm z) i
  rw [Homeomorph.apply_symm_apply] at h
  linarith

/-- **The closed unit ball of a finite-dimensional real normed space is a cube.** The closed unit
ball of a real normed space of finite dimension `k` is homeomorphic to the cube `Iᵏ`. -/
theorem nonempty_homeomorph_cube_closedBall (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    Nonempty ((Fin (Module.finrank ℝ F) → I) ≃ₜ closedBall (0 : F) 1) := by
  set k := Module.finrank ℝ F
  let L : (Fin k → ℝ) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [k])
  exact ⟨(cubeHomeomorphClosedBall (Fin k)).trans <| (L.unitBallHomeomorph.image _).trans
    (Homeomorph.setCongr L.image_unitBallHomeomorph_closedBall)⟩

end Cube

section FinrankEq

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The unit spheres of two finite-dimensional real normed spaces of the same dimension are
homeomorphic, through `ContinuousLinearEquiv.unitBallHomeomorph` applied to
`ContinuousLinearEquiv.ofFinrankEq`. -/
def sphereHomeomorphOfFinrankEq (hEF : Module.finrank ℝ E = Module.finrank ℝ F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 :=
  let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hEF
  (L.unitBallHomeomorph.image _).trans (Homeomorph.setCongr L.image_unitBallHomeomorph_sphere)

/-- `TauCeti.sphereHomeomorphOfFinrankEq` is the restriction of
`ContinuousLinearEquiv.unitBallHomeomorph` to the unit sphere. -/
@[simp]
theorem coe_sphereHomeomorphOfFinrankEq_apply (hEF : Module.finrank ℝ E = Module.finrank ℝ F)
    (x : sphere (0 : E) 1) :
    (sphereHomeomorphOfFinrankEq hEF x : F) =
      (ContinuousLinearEquiv.ofFinrankEq hEF).unitBallHomeomorph x :=
  (rfl)

/-- The closed unit balls of two finite-dimensional real normed spaces of the same dimension are
homeomorphic, through `ContinuousLinearEquiv.unitBallHomeomorph` applied to
`ContinuousLinearEquiv.ofFinrankEq`. -/
def closedBallHomeomorphOfFinrankEq (hEF : Module.finrank ℝ E = Module.finrank ℝ F) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : F) 1 :=
  let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hEF
  (L.unitBallHomeomorph.image _).trans (Homeomorph.setCongr L.image_unitBallHomeomorph_closedBall)

/-- `TauCeti.closedBallHomeomorphOfFinrankEq` is the restriction of
`ContinuousLinearEquiv.unitBallHomeomorph` to the closed unit ball. -/
@[simp]
theorem coe_closedBallHomeomorphOfFinrankEq_apply
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) (x : closedBall (0 : E) 1) :
    (closedBallHomeomorphOfFinrankEq hEF x : F) =
      (ContinuousLinearEquiv.ofFinrankEq hEF).unitBallHomeomorph x :=
  (rfl)

/-- `TauCeti.closedBallHomeomorphOfFinrankEq` preserves the unit sphere. -/
theorem norm_closedBallHomeomorphOfFinrankEq_eq_one_iff
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) (x : closedBall (0 : E) 1) :
    ‖(closedBallHomeomorphOfFinrankEq hEF x : F)‖ = 1 ↔ ‖(x : E)‖ = 1 := by
  rw [coe_closedBallHomeomorphOfFinrankEq_apply,
    ContinuousLinearEquiv.norm_unitBallHomeomorph_eq_one_iff]

omit [FiniteDimensional ℝ E] in
/-- **Convex bodies are balls.** A compact convex set with nonempty interior in a real normed space
(which is then finite-dimensional, by Riesz's theorem) is homeomorphic to the closed unit ball of
any finite-dimensional real normed space of the same dimension. -/
theorem nonempty_homeomorph_closedBall_of_convex {s : Set E} (hc : Convex ℝ s)
    (hs : IsCompact s) (hn : (interior s).Nonempty)
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) :
    Nonempty (s ≃ₜ closedBall (0 : F) 1) := by
  -- a compact set with an interior point forces `E` to be finite-dimensional (Riesz)
  obtain ⟨x, hx⟩ := hn
  have : FiniteDimensional ℝ E :=
    .of_totallyBounded_nhds ℝ (mem_interior_iff_mem_nhds.mp hx) hs.totallyBounded
  obtain ⟨h, -, hcl, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc ⟨x, hx⟩ hs.isBounded
  rw [hs.isClosed.closure_eq] at hcl
  exact ⟨((h.image s).trans (Homeomorph.setCongr hcl)).trans
    (closedBallHomeomorphOfFinrankEq hEF)⟩

end FinrankEq

/-- A product of two nondegenerate closed real intervals is homeomorphic to the closed unit ball
of any two-dimensional real normed space. -/
theorem nonempty_homeomorph_Icc_prod_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hF : Module.finrank ℝ F = 2) :
    Nonempty ((Icc a b ×ˢ Icc c d) ≃ₜ closedBall (0 : F) 1) :=
  haveI : FiniteDimensional ℝ F := .of_finrank_pos (by omega)
  nonempty_homeomorph_closedBall_of_convex ((convex_Icc _ _).prod (convex_Icc _ _))
    (isCompact_Icc.prod isCompact_Icc)
    (by rw [interior_prod_eq, interior_Icc, interior_Icc]
        exact (nonempty_Ioo.mpr hab).prod (nonempty_Ioo.mpr hcd))
    (by simp [hF])

end TauCeti
