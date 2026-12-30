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
import TauCeti.Geometry.Euclidean.PlaneProjection.Length

/-!
# The `1`-capacity of a disk

A disk of radius `r` in the Euclidean plane, open or closed, has Riesz `1`-capacity `2 r / π`
(`TauCeti.capacity_one_ball`, `TauCeti.capacity_one_closedBall`).

The upper bound is Mattila's lower bound for the Favard length, since every projection of the disk
has length `2 r`. The lower bound comes from the measure `TauCeti.diskEquilibriumMeasure c r` on the
disk of centre `c` and radius `r` with density `(2 π r √(r ^ 2 - |x - c| ^ 2))⁻¹`. Its projection in
every direction is the uniform distribution on an interval of length `2 r`
(`TauCeti.map_planeLineProj_diskEquilibriumMeasure`), because `∫ (R ^ 2 - u ^ 2) ^ (-1 / 2) du = π`
over `(-R, R)` whatever `R > 0` is. So its `1`-energy, which is determined by the projections
(`TauCeti.energy_one_withDensity`), is `π / (2 r)`, the reciprocal of the upper bound.

The disk therefore attains equality both in Mattila's inequality
(`TauCeti.setLIntegral_inv_volume_image_planeLineProj_le`) and in the bound for the Favard length
(`TauCeti.pi_sq_mul_capacity_le_setLIntegral_volume_image_planeLineProj`).

## Main results

* `TauCeti.diskEquilibriumMeasure`: a probability measure on the disk that attains the capacity.
* `TauCeti.map_planeLineProj_diskEquilibriumMeasure`: its projections are uniform.
* `TauCeti.energy_one_diskEquilibriumMeasure`: its `1`-energy is `π / (2 r)`.
* `TauCeti.capacity_one_ball`, `TauCeti.capacity_one_closedBall`: the `1`-capacity of a disk.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 3.5.4.
* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972, Chapter II.
-/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Real

namespace TauCeti

/-- `∫ (s - (u - b) ^ 2) ^ (-1 / 2) du` over the interval on which `(u - b) ^ 2 < s` is `π`,
whatever `s > 0` is. Outside that interval the integrand vanishes. -/
private theorem lintegral_ofReal_inv_sqrt_sub_sq (b : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ u, ENNReal.ofReal (√(s - (u - b) ^ 2))⁻¹ = ENNReal.ofReal π := by
  have hR : 0 < √s := Real.sqrt_pos.2 hs
  rw [← lintegral_Ioo_one_div_sqrt_mul_sub_mul_sub (show b - √s < b + √s by linarith),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun u => ?_
  have hu : (u - (b - √s)) * (b + √s - u) = s - (u - b) ^ 2 := by
    linear_combination Real.sq_sqrt hs.le
  by_cases h : u ∈ Ioo (b - √s) (b + √s)
  · rw [indicator_of_mem h, hu, one_div]
  · have h0 : s - (u - b) ^ 2 ≤ 0 := by
      rw [sub_nonpos, ← Real.sqrt_le_sqrt_iff (sq_nonneg _), Real.sqrt_sq_eq_abs]
      exact not_lt.1 fun hlt => h ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
    rw [indicator_of_notMem h, Real.sqrt_eq_zero_of_nonpos h0, inv_zero, ENNReal.ofReal_zero]

/-- The density of `TauCeti.diskEquilibriumMeasure`. It vanishes outside the open disk, where the
square root is that of a nonpositive number. -/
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
  have hd (u : ℝ) : r ^ 2 - dist
      !₂[t * Real.cos θ - u * Real.sin θ, t * Real.sin θ + u * Real.cos θ] c ^ 2 =
      (r ^ 2 - (t - planeLineProj θ c) ^ 2) - (u - planeLineProj (θ + π / 2) c) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, planeLineProj_apply,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination (c 0 ^ 2 + c 1 ^ 2 - t ^ 2 - u ^ 2) * Real.sin_sq_add_cos_sq θ
  have hc : 0 ≤ (2 * π * r)⁻¹ := by positivity
  simp only [planeRadon_def, diskDensity, hd, mul_inv _ (√_), ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  by_cases ht : t ∈ ball (planeLineProj θ c) r
  · have hs : 0 < r ^ 2 - (t - planeLineProj θ c) ^ 2 := by
      rw [sub_pos, sq_lt_sq, abs_of_pos hr]
      exact ht
    rw [indicator_of_mem ht, lintegral_ofReal_inv_sqrt_sub_sq _ hs, ← ENNReal.ofReal_mul hc]
    congr 1
    field_simp
  · have hs : r ^ 2 - (t - planeLineProj θ c) ^ 2 ≤ 0 := by
      rw [sub_nonpos, sq_le_sq, abs_of_pos hr]
      exact not_lt.1 ht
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

private theorem diskEquilibriumMeasure_eq (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    diskEquilibriumMeasure c r = volume.withDensity (diskDensity c r) := by
  rw [diskEquilibriumMeasure]
  rfl

/-- For `r ≤ 0` the disk of radius `r` is a point or empty, and the measure is `0`. -/
theorem diskEquilibriumMeasure_of_nonpos (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : r ≤ 0) :
    diskEquilibriumMeasure c r = 0 := by
  have h (x : EuclideanSpace ℝ (Fin 2)) :
      ENNReal.ofReal (2 * π * r * √(r ^ 2 - dist x c ^ 2))⁻¹ = 0 :=
    ENNReal.ofReal_of_nonpos (inv_nonpos.2 (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr) (Real.sqrt_nonneg _)))
  simp only [diskEquilibriumMeasure_def, h]
  exact withDensity_zero

/-- **The projections of the equilibrium measure of a disk are uniform**: the projection in the
direction `θ` is the uniform distribution on the projection of the disk, an interval of
length `2 r`. -/
theorem map_planeLineProj_diskEquilibriumMeasure (c : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    (diskEquilibriumMeasure c r).map (planeLineProj θ) =
      volume[|ball (planeLineProj θ c) r] := by
  rcases le_or_gt r 0 with hr | hr
  · simp [diskEquilibriumMeasure_of_nonpos c hr, ball_eq_empty.2 hr]
  have h : planeRadon (diskDensity c r) θ =
      (ball (planeLineProj θ c) r).indicator fun _ => ENNReal.ofReal (2 * r)⁻¹ :=
    funext (planeRadon_diskDensity c hr θ)
  rw [diskEquilibriumMeasure_eq,
    map_planeLineProj_withDensity (measurable_diskDensity c r).aemeasurable, h,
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
    have : r ≤ dist x c := not_lt.1 hx
    rw [sub_nonpos]
    gcongr
  simp [Real.sqrt_eq_zero_of_nonpos this]

/-- The equilibrium measure of a disk of radius `r > 0` has `1`-energy `π / (2 r)`. -/
theorem energy_one_diskEquilibriumMeasure (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    energy 1 (diskEquilibriumMeasure c r) = ENNReal.ofReal (π / (2 * r)) := by
  have h (θ : ℝ) : ∫⁻ t, planeRadon (diskDensity c r) θ t ^ 2 = ENNReal.ofReal (2 * r)⁻¹ := by
    have h2 (t : ℝ) : planeRadon (diskDensity c r) θ t ^ 2 =
        (ball (planeLineProj θ c) r).indicator (fun _ => ENNReal.ofReal (2 * r)⁻¹ ^ 2) t := by
      rw [planeRadon_diskDensity c hr]
      exact congrFun (indicator_comp_of_zero (g := (· ^ 2)) (zero_pow two_ne_zero)) t |>.symm
    simp only [h2]
    rw [lintegral_indicator_const measurableSet_ball, Real.volume_ball,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [diskEquilibriumMeasure_eq, energy_one_withDensity (measurable_diskDensity c r).aemeasurable]
  simp only [h]
  rw [setLIntegral_const, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The `1`-capacity of a disk is at most `2 r / π`, by Mattila's lower bound for the Favard
length. -/
private theorem capacity_one_closedBall_le (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    capacity 1 (closedBall c r) ≤ ENNReal.ofReal (2 * r / π) := by
  have h := pi_sq_mul_capacity_le_setLIntegral_volume_image_planeLineProj (closedBall c r)
  simp only [image_planeLineProj_closedBall, Real.volume_closedBall, setLIntegral_const,
    Real.volume_Ico, sub_zero] at h
  have hπ : ENNReal.ofReal (π ^ 2) ≠ 0 := by simp
  refine (ENNReal.mul_le_mul_iff_right hπ ENNReal.ofReal_ne_top).1 (h.trans_eq ?_)
  rw [mul_comm (ENNReal.ofReal (2 * r)), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **The `1`-capacity of an open disk** of radius `r` in the plane is `2 r / π`. -/
theorem capacity_one_ball (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    capacity 1 (ball c r) = ENNReal.ofReal (2 * r / π) := by
  refine le_antisymm ((capacity_mono ball_subset_closedBall).trans
    (capacity_one_closedBall_le c r)) ?_
  rcases le_or_gt r 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) Real.pi_pos.le)]
    exact zero_le
  have := isProbabilityMeasure_diskEquilibriumMeasure c hr
  have h := inv_energy_le_capacity (s := 1) _ (diskEquilibriumMeasure_compl_ball c r)
  rwa [energy_one_diskEquilibriumMeasure c hr, ← ENNReal.ofReal_inv_of_pos (by positivity),
    inv_div] at h

/-- **The `1`-capacity of a closed disk** of radius `r` in the plane is `2 r / π`. -/
theorem capacity_one_closedBall (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    capacity 1 (closedBall c r) = ENNReal.ofReal (2 * r / π) :=
  le_antisymm (capacity_one_closedBall_le c r)
    ((capacity_one_ball c r).symm.trans_le (capacity_mono ball_subset_closedBall))

end TauCeti
