/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

/-- Mathlib's radial parametrization, with values in the open-ball subtype. -/
def univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) (x : E) : openBall c r :=
  ⟨OpenPartialHomeomorph.univBall c r x, by
    rw [mem_openBall, ← OpenPartialHomeomorph.univBall_target c hr]
    exact (OpenPartialHomeomorph.univBall c r).map_source (by
      rw [OpenPartialHomeomorph.univBall_source c r]; exact mem_univ x)⟩

@[simp] theorem coe_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) (x : E) :
    (univBallToOpenBall c hr x : E) = OpenPartialHomeomorph.univBall c r x := by
  rw [univBallToOpenBall]

/-- The radial parametrization covers the open-ball subtype. -/
theorem surjective_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) :
    Function.Surjective (univBallToOpenBall c hr) := by
  intro z
  have hz : (z : E) ∈ (openBall c r : Set E) := z.property
  refine ⟨(OpenPartialHomeomorph.univBall c r).symm z, Subtype.ext ?_⟩
  rw [coe_univBallToOpenBall]
  exact (OpenPartialHomeomorph.univBall c r).right_inv (by
    rw [OpenPartialHomeomorph.univBall_target c hr, ← mem_openBall]
    exact hz)

/-- The radial parametrization is a topological embedding. -/
theorem isEmbedding_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsEmbedding (univBallToOpenBall c hr) := by
  have hΘ : IsOpenEmbedding (OpenPartialHomeomorph.univBall c r) :=
    (OpenPartialHomeomorph.univBall c r).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source c r)
  exact hΘ.isEmbedding.codRestrict (openBall c r) (fun x => (univBallToOpenBall c hr x).property)

/-- The radial parametrization is an open embedding onto its bounded codomain. -/
theorem isOpenEmbedding_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (univBallToOpenBall c hr) :=
  (isEmbedding_univBallToOpenBall c hr).isOpenEmbedding_of_surjective
    (surjective_univBallToOpenBall c hr)

/-- The radial parameter `(√(R ^ 2 - 1))⁻¹`; it is zero when `R ≤ 1`. -/
def unitBallParameter (R : ℝ) : ℝ := (√(R ^ 2 - 1))⁻¹

private theorem sq_sub_one_pos {R : ℝ} (hR : 1 < R) : 0 < R ^ 2 - 1 := by
  have h₁ : 0 < R - 1 := sub_pos.mpr hR
  have h₂ : 0 < R + 1 := by linarith
  nlinarith [mul_pos h₁ h₂]

/-- The radial parameter is positive when `1 < R`. -/
theorem unitBallParameter_pos {R : ℝ} (hR : 1 < R) : 0 < unitBallParameter R := by
  rw [unitBallParameter]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (sq_sub_one_pos hR))

private theorem unitBallParameter_mul_sqrt_aux {R : ℝ} (hR : 1 < R) :
    unitBallParameter R * √(R ^ 2 - 1) = 1 := by
  have hk : 0 < R ^ 2 - 1 := sq_sub_one_pos hR
  have hD : 0 < √(R ^ 2 - 1) := Real.sqrt_pos.mpr hk
  simpa only [unitBallParameter] using inv_mul_cancel₀ hD.ne'

private theorem unitBallParameter_sq_mul_aux {R : ℝ} (hR : 1 < R) :
    (unitBallParameter R) ^ 2 * (R ^ 2 - 1) = 1 := by
  have hk : 0 < R ^ 2 - 1 := sq_sub_one_pos hR
  calc
    (unitBallParameter R) ^ 2 * (R ^ 2 - 1) =
        (unitBallParameter R) ^ 2 * (√(R ^ 2 - 1)) ^ 2 := by
      rw [Real.sq_sqrt hk.le]
    _ = (unitBallParameter R * √(R ^ 2 - 1)) ^ 2 := by
      rw [mul_pow]
    _ = 1 := by rw [unitBallParameter_mul_sqrt_aux hR, one_pow]

/-- `univBall 0 R` rescales norms by `s ↦ R * s / √(1+s²)`. -/
theorem norm_coe_univBallToOpenBall {R : ℝ} (hR : 0 < R) (x : E) :
    ‖(univBallToOpenBall 0 hR x : E)‖ = R * ‖x‖ / √(1 + ‖x‖ ^ 2) := by
  have hsum : 0 < 1 + ‖x‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)
  have hs : 0 < √(1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hsum
  have hRdiv : 0 ≤ R / √(1 + ‖x‖ ^ 2) := div_nonneg hR.le hs.le
  rw [coe_univBallToOpenBall, OpenPartialHomeomorph.univBall_apply hR]
  simp only [vadd_eq_add, add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hRdiv]
  ring

private theorem norm_univBallToOpenBall_common {R : ℝ} (hR : 1 < R) (x : E) :
    0 < R ∧ 0 < R ^ 2 - 1 ∧ 0 < √(1 + ‖x‖ ^ 2) ∧ 0 < unitBallParameter R ∧
      (unitBallParameter R) ^ 2 * (R ^ 2 - 1) = 1 ∧
      ‖(univBallToOpenBall 0 (zero_lt_one.trans hR) x : E)‖ =
        R * ‖x‖ / √(1 + ‖x‖ ^ 2) := by
  refine ⟨zero_lt_one.trans hR, sq_sub_one_pos hR, Real.sqrt_pos.mpr ?_,
    unitBallParameter_pos hR, unitBallParameter_sq_mul_aux hR,
    norm_coe_univBallToOpenBall (zero_lt_one.trans hR) x⟩
  exact add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)

/-- The norm of the radial parametrization at time `t` is
`R * (a * exp t) / √(1 + (a * exp t)^2)`, where `a = unitBallParameter R`. -/
theorem norm_univBallToOpenBall_exp_unitBallParameter_smul {R : ℝ} (hR : 1 < R)
    (q : sphere (0 : E) 1 × ℝ) :
    ‖(univBallToOpenBall (0 : E) (zero_lt_one.trans hR)
      ((unitBallParameter R * Real.exp q.2) • (q.1 : E)) : E)‖ =
      R * (unitBallParameter R * Real.exp q.2) /
        √(1 + (unitBallParameter R * Real.exp q.2) ^ 2) := by
  have hr : 0 ≤ unitBallParameter R * Real.exp q.2 :=
    (mul_pos (unitBallParameter_pos hR) (Real.exp_pos q.2)).le
  rw [norm_coe_univBallToOpenBall, norm_smul, Real.norm_of_nonneg hr,
    norm_eq_of_mem_sphere, mul_one]

/-- Points below the radial parameter map into the unit ball. -/
theorem norm_univBallToOpenBall_lt_one_iff {R : ℝ} (hR : 1 < R) (x : E) :
    ‖(univBallToOpenBall 0 (zero_lt_one.trans hR) x : E)‖ < 1 ↔
      ‖x‖ < unitBallParameter R := by
  obtain ⟨hR0, hk, hs, ha, hscale, hnorm⟩ := norm_univBallToOpenBall_common hR x
  rw [hnorm, div_lt_one hs,
    Real.lt_sqrt (mul_nonneg hR0.le (norm_nonneg x)),
    ← sq_lt_sq₀ (norm_nonneg x) ha.le]
  constructor
  · intro h
    by_contra hn
    have hle : (unitBallParameter R) ^ 2 ≤ ‖x‖ ^ 2 := le_of_not_gt hn
    have hm := mul_le_mul_of_nonneg_right hle hk.le
    nlinarith only [h, hm, hscale]
  · intro h
    have hm := mul_lt_mul_of_pos_right h hk
    nlinarith only [h, hm, hscale]

/-- The radial time is nonnegative when the parametrized radius is at least one, and conversely. -/
theorem time_nonneg_iff_one_le_norm_univBallToOpenBall {R : ℝ} (hR : 1 < R) (t : ℝ) :
    0 ≤ t ↔ 1 ≤ R * (unitBallParameter R * Real.exp t) /
      √(1 + (unitBallParameter R * Real.exp t) ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hprofile : ∀ s : ℝ, 0 ≤ s →
      (1 ≤ R * s / √(1 + s ^ 2) ↔ TauCeti.unitBallParameter R ≤ s) := by
    intro s hs
    have hnorm := TauCeti.norm_coe_univBallToOpenBall (E := ℝ) hR0 s
    have hlt := TauCeti.norm_univBallToOpenBall_lt_one_iff (E := ℝ) hR s
    simp only [Real.norm_eq_abs, abs_of_nonneg hs] at hnorm hlt
    rw [← hnorm]
    simpa only [not_lt] using not_congr hlt
  have ha : 0 < TauCeti.unitBallParameter R := TauCeti.unitBallParameter_pos hR
  have htime : TauCeti.unitBallParameter R ≤
      TauCeti.unitBallParameter R * Real.exp t ↔ 0 ≤ t :=
    (le_mul_iff_one_le_right ha).trans Real.one_le_exp_iff
  have hp := hprofile (TauCeti.unitBallParameter R * Real.exp t)
    (mul_nonneg ha.le (Real.exp_pos t).le)
  exact htime.symm.trans hp.symm

/-- Points on the radial-parameter sphere map to the unit sphere. -/
theorem norm_univBallToOpenBall_eq_one_iff {R : ℝ} (hR : 1 < R) (x : E) :
    ‖(univBallToOpenBall 0 (zero_lt_one.trans hR) x : E)‖ = 1 ↔
      ‖x‖ = unitBallParameter R := by
  obtain ⟨hR0, hk, hs, ha, hscale, hnorm⟩ := norm_univBallToOpenBall_common hR x
  have hRs : 0 ≤ R * ‖x‖ := mul_nonneg hR0.le (norm_nonneg x)
  rw [hnorm, div_eq_one_iff_eq hs.ne',
    ← sq_eq_sq₀ hRs (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    ← sq_eq_sq₀ (norm_nonneg x) ha.le]
  constructor
  · intro h
    apply mul_right_cancel₀ hk.ne'
    nlinarith only [h, hscale]
  · intro h
    have hm := congrArg (fun z : ℝ => z * (R ^ 2 - 1)) h
    nlinarith only [hm, hscale]

/-- The radial parametrization maps the parameter sphere to the unit sphere. -/
theorem univBallToOpenBall_image_sphere (hR : 1 < R) :
    univBallToOpenBall (0 : E) (zero_lt_one.trans hR) '' sphere 0 (unitBallParameter R) =
      Subtype.val ⁻¹' sphere 0 1 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_preimage, mem_sphere_zero_iff_norm]
    exact (TauCeti.norm_univBallToOpenBall_eq_one_iff hR x).mpr
      (mem_sphere_zero_iff_norm.mp hx)
  · intro hz
    obtain ⟨x, rfl⟩ := TauCeti.surjective_univBallToOpenBall
      (0 : E) (zero_lt_one.trans hR) z
    rw [Set.mem_preimage, mem_sphere_zero_iff_norm] at hz
    refine ⟨x, ?_, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr
      ((TauCeti.norm_univBallToOpenBall_eq_one_iff hR x).mp hz)

end TauCeti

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
