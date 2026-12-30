/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Geometry.Euclidean.PlaneProjection.Radon
import TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.Quadratic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Geometry.Euclidean.PlaneProjection.Length

/-!
# The `1`-capacity of a disk

A disk of radius `r` in the Euclidean plane, open or closed, has Riesz `1`-capacity `2 r / π`
(`TauCeti.capacity_one_ball`, `TauCeti.capacity_one_closedBall`).

The upper bound is Mattila's lower bound for the Favard length, since every projection of the disk
has length `2 r`. For `r > 0` the lower bound comes from the probability measure
`TauCeti.diskEquilibriumMeasure c r` on the disk of centre `c` and radius `r` with density
`(2 π r √(r ^ 2 - |x - c| ^ 2))⁻¹`. Its projection in every direction is the uniform distribution on
an interval of length `2 r` (`TauCeti.map_planeLineProj_diskEquilibriumMeasure`), because
`∫ (R ^ 2 - u ^ 2) ^ (-1 / 2) du = π` over `(-R, R)` whatever `R > 0` is. Its potential at a point
`x`, for the kernel `|x - y|⁻¹`, is the integral over the directions of the integrals of the density
over the lines through `x` (`Measurable.lintegral_mul_edist_rpow_neg_one`), so it is `π / (2 r)` at
every point of the closed disk, and so is the `1`-energy, the reciprocal of the upper bound.

For `r > 0` the disk therefore attains equality both in Mattila's inequality
(`TauCeti.setLIntegral_inv_volume_image_planeLineProj_le`) and in the bound for the Favard length
(`TauCeti.pi_sq_mul_capacity_le_setLIntegral_volume_image_planeLineProj`).

For `r ≤ 0` the measure `TauCeti.diskEquilibriumMeasure c r` and its projections are `0`.

## Main results

* `TauCeti.diskEquilibriumMeasure`: a measure on the disk, for `r > 0` a probability measure that
  attains the capacity.
* `TauCeti.map_planeLineProj_diskEquilibriumMeasure`: for `r > 0` its projections are uniform.
* `TauCeti.lintegral_edist_rpow_neg_one_diskEquilibriumMeasure`: its potential is `π / (2 r)` at
  every point of the closed disk.
* `TauCeti.energy_one_diskEquilibriumMeasure`: its `1`-energy is `π / (2 r)`.
* `TauCeti.capacity_one_ball`, `TauCeti.capacity_one_closedBall`: the `1`-capacity of a disk.
* `TauCeti.setLIntegral_volume_image_planeLineProj_closedBall`: the Favard length of a disk
  is `2 π r`.
* `TauCeti.planeRadon_indicator_ball`: the length of a chord of a disk.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 3.5.4.
* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972, Chapter II.
-/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Real

namespace TauCeti

/-- The density of `TauCeti.diskEquilibriumMeasure`. For `r ≥ 0` it vanishes outside the open disk,
where the square root is that of a nonpositive number. For `r < 0` it vanishes everywhere, since
`ENNReal.ofReal` sends the nonpositive number `(2 π r √(r ^ 2 - |x - c| ^ 2))⁻¹` to `0`. -/
private noncomputable def diskDensity (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * π * r * √(r ^ 2 - dist x c ^ 2))⁻¹

private theorem measurable_diskDensity (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Measurable (diskDensity c r) := by
  unfold diskDensity
  fun_prop

/-- The integral of the density over a line at distance less than `r` from the centre does not
depend on the line. -/
private theorem planeRadon_diskDensity (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (θ t : ℝ) :
    planeRadon (diskDensity c r) θ t =
      (ball (planeLineProj θ c) r).indicator (fun _ => ENNReal.ofReal (2 * r)⁻¹) t := by
  have hc : 0 ≤ (2 * π * r)⁻¹ := by positivity
  simp only [planeRadon_def, diskDensity, dist_sq_eq_planeLineProj θ _ c, planeLineProj_toLp,
    planeLineProj_add_pi_div_two_toLp, ← sub_sub, mul_inv _ (√_), ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  by_cases ht : t ∈ ball (planeLineProj θ c) r
  · have hs : 0 < r ^ 2 - (t - planeLineProj θ c) ^ 2 := by
      rw [sub_pos, sq_lt_sq, abs_of_pos hr]
      simpa only [mem_ball, Real.dist_eq] using ht
    rw [indicator_of_mem ht, lintegral_ofReal_inv_sqrt_sub_sq _ hs, ← ENNReal.ofReal_mul hc]
    congr 1
    field_simp
  · have hs : r ^ 2 - (t - planeLineProj θ c) ^ 2 ≤ 0 := by
      rw [sub_nonpos, sq_le_sq, abs_of_pos hr]
      simpa only [mem_ball, Real.dist_eq, not_lt] using ht
    have h0 (u : ℝ) : √(r ^ 2 - (t - planeLineProj θ c) ^ 2 -
        (u - planeLineProj (θ + π / 2) c) ^ 2) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (by linarith [sq_nonneg (u - planeLineProj (θ + π / 2) c)])
    simp only [h0, inv_zero, ENNReal.ofReal_zero, lintegral_zero, mul_zero, indicator_of_notMem ht]

/-- The measure on the disk of centre `c` and radius `r` in the plane with density
`(2 π r √(r ^ 2 - |x - c| ^ 2))⁻¹`. For `r > 0` it is a probability measure, and its inverse
`1`-energy is the `1`-capacity of the disk; for `r ≤ 0` it is `0`. -/
noncomputable def diskEquilibriumMeasure (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.withDensity fun x => ENNReal.ofReal (2 * π * r * √(r ^ 2 - dist x c ^ 2))⁻¹

theorem diskEquilibriumMeasure_def (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    diskEquilibriumMeasure c r =
      volume.withDensity fun x => ENNReal.ofReal (2 * π * r * √(r ^ 2 - dist x c ^ 2))⁻¹ := by
  rw [diskEquilibriumMeasure]

private theorem diskEquilibriumMeasure_eq_withDensity_diskDensity (c : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : diskEquilibriumMeasure c r = volume.withDensity (diskDensity c r) := by
  unfold diskDensity
  exact diskEquilibriumMeasure_def c r

/-- For `r ≤ 0` the disk of radius `r` is a point or empty, and the measure is `0`. -/
@[simp]
theorem diskEquilibriumMeasure_of_nonpos (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : r ≤ 0) :
    diskEquilibriumMeasure c r = 0 := by
  have h (x : EuclideanSpace ℝ (Fin 2)) :
      ENNReal.ofReal (2 * π * r * √(r ^ 2 - dist x c ^ 2))⁻¹ = 0 :=
    ENNReal.ofReal_of_nonpos (inv_nonpos.2 (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr) (Real.sqrt_nonneg _)))
  simp only [diskEquilibriumMeasure_def, h]
  exact withDensity_zero

/-- **The projections of the equilibrium measure of a disk are uniform**: for `r > 0` the projection
in the direction `θ` is the uniform distribution on the projection of the open disk, an interval of
length `2 r`. For `r ≤ 0` that projection is empty, and both sides are `0`. -/
theorem map_planeLineProj_diskEquilibriumMeasure (c : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    (diskEquilibriumMeasure c r).map (planeLineProj θ) =
      volume[|ball (planeLineProj θ c) r] := by
  rcases le_or_gt r 0 with hr | hr
  · simp [diskEquilibriumMeasure_of_nonpos c hr, ball_eq_empty.2 hr]
  have h : planeRadon (diskDensity c r) θ =
      (ball (planeLineProj θ c) r).indicator fun _ => ENNReal.ofReal (2 * r)⁻¹ :=
    funext (planeRadon_diskDensity c hr θ)
  rw [diskEquilibriumMeasure_eq_withDensity_diskDensity,
    (measurable_diskDensity c r).aemeasurable.map_planeLineProj_withDensity, h,
    withDensity_indicator measurableSet_ball, withDensity_const, ProbabilityTheory.cond,
    Real.volume_ball, ENNReal.ofReal_inv_of_pos (by positivity)]

/-- For `r > 0` the equilibrium measure of the disk is a probability measure. -/
theorem isProbabilityMeasure_diskEquilibriumMeasure (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) : IsProbabilityMeasure (diskEquilibriumMeasure c r) := by
  have hm : Measurable (planeLineProj 0) := (planeLineProj 0).measurable
  have : IsProbabilityMeasure ((diskEquilibriumMeasure c r).map (planeLineProj 0)) := by
    rw [map_planeLineProj_diskEquilibriumMeasure]
    exact cond_isProbabilityMeasure_of_finite (by simpa using hr) measure_ball_lt_top.ne
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).1 this

/-- The equilibrium measure is carried by the open disk. -/
@[simp]
theorem diskEquilibriumMeasure_compl_ball (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    diskEquilibriumMeasure c r (ball c r)ᶜ = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · simp [diskEquilibriumMeasure_of_nonpos c hr]
  rw [diskEquilibriumMeasure_def, withDensity_apply _ measurableSet_ball.compl,
    setLIntegral_eq_zero_iff measurableSet_ball.compl (by fun_prop)]
  refine .of_forall fun x hx => ?_
  have : r ^ 2 - dist x c ^ 2 ≤ 0 := by
    have : r ≤ dist x c := by simpa only [mem_compl_iff, mem_ball, not_lt] using hx
    rw [sub_nonpos]
    gcongr
  simp [Real.sqrt_eq_zero_of_nonpos this]

/-- **The equilibrium potential of a disk is constant**: at every point of the closed disk of
radius `r`, its boundary included, the potential of the equilibrium measure for the kernel
`|x - y|⁻¹` is `π / (2 r)`. For `r ≤ 0` both sides are `0`. -/
theorem lintegral_edist_rpow_neg_one_diskEquilibriumMeasure {c x : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hx : x ∈ closedBall c r) :
    ∫⁻ y, edist x y ^ (-1 : ℝ) ∂diskEquilibriumMeasure c r = ENNReal.ofReal (π / (2 * r)) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [diskEquilibriumMeasure_of_nonpos c hr, lintegral_zero_measure,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by linarith))]
  -- the line through `x` orthogonal to the direction `θ` meets the open disk for almost every `θ`
  have hθ : ∀ᵐ θ : ℝ, planeLineProj θ x ∈ ball (planeLineProj θ c) r := by
    obtain ⟨φ, hφ⟩ := exists_planeLineProj_eq_norm_mul_cos (x - c)
    filter_upwards [(measurePreserving_sub_right volume φ).quasiMeasurePreserving.ae
      (Real.ae_sin_ne 0)] with θ hsin
    have hcos : |Real.cos (θ - φ)| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one, Real.cos_sq']
      linarith [sq_pos_of_ne_zero hsin]
    rw [mem_ball, Real.dist_eq, ← map_sub, hφ, abs_mul, abs_norm, ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_right (mem_closedBall.1 hx) (abs_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right hr hcos)
  have hm := measurable_diskDensity c r
  calc ∫⁻ y, edist x y ^ (-1 : ℝ) ∂diskEquilibriumMeasure c r
      = ∫⁻ y, diskDensity c r y * edist x y ^ (-1 : ℝ) := by
        rw [diskEquilibriumMeasure_eq_withDensity_diskDensity]
        exact lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)
    _ = ∫⁻ _ in Ico 0 π, ENNReal.ofReal (2 * r)⁻¹ := by
        rw [hm.lintegral_mul_edist_rpow_neg_one]
        refine lintegral_congr_ae ((ae_restrict_of_ae hθ).mono fun θ h => ?_)
        exact (planeRadon_diskDensity c hr θ _).trans (indicator_of_mem h _)
    _ = ENNReal.ofReal (π / (2 * r)) := by
        rw [setLIntegral_const, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_eq_div]

/-- The equilibrium measure of a disk of radius `r` has `1`-energy `π / (2 r)`. For `r ≤ 0` both
sides are `0`. -/
@[simp]
theorem energy_one_diskEquilibriumMeasure (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    energy 1 (diskEquilibriumMeasure c r) = ENNReal.ofReal (π / (2 * r)) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [diskEquilibriumMeasure_of_nonpos c hr, energy_zero_measure,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by linarith))]
  have := isProbabilityMeasure_diskEquilibriumMeasure c hr
  have h : ∀ᵐ x ∂diskEquilibriumMeasure c r, x ∈ ball c r := diskEquilibriumMeasure_compl_ball c r
  rw [energy_def, lintegral_congr_ae (h.mono fun x hx =>
    lintegral_edist_rpow_neg_one_diskEquilibriumMeasure (ball_subset_closedBall hx)),
    lintegral_const, measure_univ, mul_one]

/-- The Favard length of a disk of radius `r` is `2 π r`. -/
theorem setLIntegral_volume_image_planeLineProj_closedBall (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ∫⁻ θ in Ico 0 π, volume (planeLineProj θ '' closedBall c r) = ENNReal.ofReal (2 * π * r) := by
  simp only [image_planeLineProj_closedBall, Real.volume_closedBall, setLIntegral_const,
    Real.volume_Ico, sub_zero]
  rw [← ENNReal.ofReal_mul' Real.pi_pos.le, mul_right_comm]

/-- The integral over the directions of the reciprocal lengths of the projections of a disk of
radius `r > 0` is `π / (2 r)`. -/
theorem setLIntegral_inv_volume_image_planeLineProj_closedBall (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ θ in Ico 0 π, (volume (planeLineProj θ '' closedBall c r))⁻¹ =
      ENNReal.ofReal (π / (2 * r)) := by
  simp only [image_planeLineProj_closedBall, Real.volume_closedBall, setLIntegral_const,
    Real.volume_Ico, sub_zero]
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    inv_mul_eq_div]

/-- The chord cut out of the disk of centre `c` and radius `r ≥ 0` by the line
`planeLineProj θ x = t` has length `2 √(r ^ 2 - (t - planeLineProj θ c) ^ 2)`. -/
theorem planeRadon_indicator_ball (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ t : ℝ) :
    planeRadon ((ball c r).indicator 1) θ t =
      ENNReal.ofReal (2 * √(r ^ 2 - (t - planeLineProj θ c) ^ 2)) := by
  have hpre : (fun u : ℝ => (!₂[t * Real.cos θ - u * Real.sin θ,
      t * Real.sin θ + u * Real.cos θ] : EuclideanSpace ℝ (Fin 2))) ⁻¹' ball c r =
        ball (planeLineProj (θ + π / 2) c) (√(r ^ 2 - (t - planeLineProj θ c) ^ 2)) := by
    ext u
    rw [mem_preimage, mem_ball, mem_ball, ← sq_lt_sq₀ dist_nonneg hr, dist_sq_eq_planeLineProj θ,
      planeLineProj_toLp, planeLineProj_add_pi_div_two_toLp, Real.dist_eq,
      Real.lt_sqrt (abs_nonneg _), sq_abs, lt_sub_iff_add_lt']
  rw [planeRadon_def, Pi.one_def, lintegral_indicator_const_comp (by fun_prop) measurableSet_ball,
    one_mul, hpre, Real.volume_ball]

/-- The `1`-capacity of a disk is at most `2 r / π`, by Mattila's lower bound for the Favard
length. -/
private theorem capacity_one_closedBall_le (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    capacity 1 (closedBall c r) ≤ ENNReal.ofReal (2 * r / π) := by
  have h := pi_sq_mul_capacity_le_setLIntegral_volume_image_planeLineProj (closedBall c r)
  rw [setLIntegral_volume_image_planeLineProj_closedBall] at h
  have hπ : ENNReal.ofReal (π ^ 2) ≠ 0 := by simp
  refine (ENNReal.mul_le_mul_iff_right hπ ENNReal.ofReal_ne_top).1 (h.trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **The `1`-capacity of an open disk** of radius `r` in the plane is `2 r / π`. -/
@[simp]
theorem capacity_one_ball (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    capacity 1 (ball c r) = ENNReal.ofReal (2 * r / π) := by
  refine le_antisymm ((capacity_mono ball_subset_closedBall).trans
    (capacity_one_closedBall_le c r)) ?_
  rcases le_or_gt r 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) Real.pi_pos.le)]
    exact zero_le
  have := isProbabilityMeasure_diskEquilibriumMeasure c hr
  have h := inv_energy_le_capacity (s := 1) _ (diskEquilibriumMeasure_compl_ball c r)
  rwa [energy_one_diskEquilibriumMeasure, ← ENNReal.ofReal_inv_of_pos (by positivity),
    inv_div] at h

/-- **The `1`-capacity of a closed disk** of radius `r` in the plane is `2 r / π`. -/
@[simp]
theorem capacity_one_closedBall (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    capacity 1 (closedBall c r) = ENNReal.ofReal (2 * r / π) :=
  le_antisymm (capacity_one_closedBall_le c r)
    ((capacity_one_ball c r).symm.trans_le (capacity_mono ball_subset_closedBall))

end TauCeti
