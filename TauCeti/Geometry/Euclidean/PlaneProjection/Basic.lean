/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Normed.Operator.Rotation.Basic

/-!
# Projections of the plane onto lines through the origin

For an angle `θ`, `TauCeti.planeLineProj θ` is the orthogonal projection of the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` onto the line through the origin in the direction `(cos θ, sin θ)`,
with the line identified with `ℝ`: it is the inner product with `(cos θ, sin θ)`, so
`planeLineProj θ x = cos θ * x 0 + sin θ * x 1`. These are the projections of the projection
theorems of Marstrand, Kaufman and Mattila, which describe the dimension and the length of
`planeLineProj θ '' A` for almost every `θ`.

## Main results

* `TauCeti.planeLineProj_apply`: the coordinate formula.
* `TauCeti.norm_planeLineProj`, `TauCeti.lipschitzWith_planeLineProj`: each projection is a
  linear map of norm `1`, hence `1`-Lipschitz.
* `TauCeti.toLp_planeLineProj_planeLineProj_add_pi_div_two`, `TauCeti.planeLineProj_toLp` and
  `TauCeti.planeLineProj_add_pi_div_two_toLp`: the projections in the directions `θ` and `θ + π / 2`
  are coordinates on the plane, and `TauCeti.dist_sq_eq_planeLineProj` is the distance in them.
* `TauCeti.dimH_image_planeLineProj_le`: `dimH (planeLineProj θ '' A) ≤ min (dimH A) 1`.
* `TauCeti.planeLineProj_polar`, `TauCeti.exists_planeLineProj_eq_norm_mul_cos`: in polar
  coordinates, the projection of `r (cos φ, sin φ)` in direction `θ` is `r cos (θ - φ)`.
* `TauCeti.image_planeLineProj_closedBall`, `TauCeti.image_planeLineProj_ball`: the projection of a
  disk is the interval of the same radius about the projection of its centre.
* `TauCeti.planeLineProj_add_pi`: `planeLineProj (θ + π) = -planeLineProj θ`, so the images in
  the directions `θ` and `θ + π` are reflections of each other and have the same Hausdorff
  dimension and length (`TauCeti.dimH_image_planeLineProj_add_pi`,
  `TauCeti.volume_image_planeLineProj_add_pi`).

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Section 3.5.
* M. Hochman, *Lectures on fractal geometry and dynamics*, notes of 27 June 2012, Section 7.1.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise Real

namespace TauCeti

/-- The orthogonal projection of the Euclidean plane onto the line through the origin in the
direction `(cos θ, sin θ)`, the line being identified with `ℝ`: the inner product with
`(cos θ, sin θ)`. -/
noncomputable def planeLineProj (θ : ℝ) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  innerSL ℝ !₂[Real.cos θ, Real.sin θ]

@[simp]
theorem planeLineProj_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeLineProj θ x = Real.cos θ * x 0 + Real.sin θ * x 1 := by
  simp [planeLineProj, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem planeLineProj_zero_apply (x : EuclideanSpace ℝ (Fin 2)) : planeLineProj 0 x = x 0 := by
  simp

theorem planeLineProj_pi_div_two_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeLineProj (π / 2) x = x 1 := by
  simp

/-- The projection depends continuously on the direction and the point jointly. -/
@[fun_prop]
theorem continuous_planeLineProj :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeLineProj p.1 p.2 := by
  simp only [planeLineProj_apply]
  fun_prop

@[simp]
theorem norm_planeLineProj (θ : ℝ) : ‖planeLineProj θ‖ = 1 := by
  rw [planeLineProj, innerSL_apply_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

theorem lipschitzWith_planeLineProj (θ : ℝ) : LipschitzWith 1 (planeLineProj θ) := by
  have h : ‖planeLineProj θ‖₊ = 1 := NNReal.eq (norm_planeLineProj θ)
  simpa [h] using (planeLineProj θ).lipschitzWith

/-- Projecting onto a line does not increase the Hausdorff dimension, which is moreover at most
`1`, the dimension of the line. -/
theorem dimH_image_planeLineProj_le (θ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    dimH (planeLineProj θ '' A) ≤ min (dimH A) 1 :=
  le_min ((lipschitzWith_planeLineProj θ).dimH_image_le A)
    ((dimH_mono (subset_univ _)).trans Real.dimH_univ.le)

/-- The projections in the directions `θ` and `θ + π / 2` are the coordinates of the rotated
point. -/
private theorem rotation_eq_planeLineProj (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ContinuousLinearMap.rotation θ (x 0, x 1) =
      (planeLineProj θ x, planeLineProj (θ + π / 2) x) := by
  simp [ContinuousLinearMap.rotation_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- A point of the plane is recovered from its projections in two orthogonal directions. -/
theorem toLp_planeLineProj_planeLineProj_add_pi_div_two (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    !₂[planeLineProj θ x * Real.cos θ - planeLineProj (θ + π / 2) x * Real.sin θ,
      planeLineProj θ x * Real.sin θ + planeLineProj (θ + π / 2) x * Real.cos θ] = x := by
  have h := ContinuousLinearMap.rotation_neg_rotation_cancel_apply θ (x 0, x 1)
  rw [rotation_eq_planeLineProj, ContinuousLinearMap.rotation_apply, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · simpa [mul_comm, sub_eq_add_neg] using h.1
  · simpa [mul_comm] using h.2

/-- The point with coordinates `t` and `u` along the directions `θ` and `θ + π / 2` has these
projections. -/
private theorem planeLineProj_toLp_prodMk (θ t u : ℝ) :
    (planeLineProj θ !₂[t * Real.cos θ - u * Real.sin θ, t * Real.sin θ + u * Real.cos θ],
      planeLineProj (θ + π / 2)
        !₂[t * Real.cos θ - u * Real.sin θ, t * Real.sin θ + u * Real.cos θ]) = (t, u) := by
  have h := ContinuousLinearMap.rotation_neg_rotation_cancel_apply (-θ) (t, u)
  rw [neg_neg] at h
  rw [← rotation_eq_planeLineProj]
  convert h using 2
  simp [ContinuousLinearMap.rotation_apply, mul_comm, sub_eq_add_neg]

/-- The point with coordinates `t` and `u` along the directions `θ` and `θ + π / 2` projects to `t`
in the direction `θ`. -/
theorem planeLineProj_toLp (θ t u : ℝ) : planeLineProj θ
    !₂[t * Real.cos θ - u * Real.sin θ, t * Real.sin θ + u * Real.cos θ] = t :=
  congrArg Prod.fst (planeLineProj_toLp_prodMk θ t u)

/-- The point with coordinates `t` and `u` along the directions `θ` and `θ + π / 2` projects to `u`
in the direction `θ + π / 2`. -/
theorem planeLineProj_add_pi_div_two_toLp (θ t u : ℝ) : planeLineProj (θ + π / 2)
    !₂[t * Real.cos θ - u * Real.sin θ, t * Real.sin θ + u * Real.cos θ] = u :=
  congrArg Prod.snd (planeLineProj_toLp_prodMk θ t u)

/-- The squared distance of two points in terms of their projections in two orthogonal
directions. -/
theorem dist_sq_eq_planeLineProj (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (planeLineProj θ x - planeLineProj θ y) ^ 2 +
      (planeLineProj (θ + π / 2) x - planeLineProj (θ + π / 2) y) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, planeLineProj_apply, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  linear_combination -((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Every `t` is the projection of a point whose distance from a given point `c` is the distance of
`t` from the projection of `c`. -/
private theorem exists_planeLineProj_eq_dist_eq (θ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ∃ x, planeLineProj θ x = t ∧ dist x c = dist t (planeLineProj θ c) := by
  have he : planeLineProj θ !₂[Real.cos θ, Real.sin θ] = 1 := by simp [← sq]
  have hn : ‖(!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simpa only [planeLineProj, innerSL_apply_norm] using norm_planeLineProj θ
  refine ⟨c + (t - planeLineProj θ c) • !₂[Real.cos θ, Real.sin θ], ?_, ?_⟩
  · rw [map_add, map_smul, he, smul_eq_mul, mul_one, add_sub_cancel]
  · rw [dist_self_add_left, norm_smul, hn, mul_one, ← dist_eq_norm]

/-- The projection of a closed disk is the closed interval of the same radius about the projection
of its centre. -/
theorem image_planeLineProj_closedBall (θ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    planeLineProj θ '' Metric.closedBall c r = Metric.closedBall (planeLineProj θ c) r := by
  refine Subset.antisymm ?_ fun t ht => ?_
  · simpa only [NNReal.coe_one, one_mul] using
      ((lipschitzWith_planeLineProj θ).mapsTo_closedBall c r).image_subset
  · obtain ⟨x, rfl, hd⟩ := exists_planeLineProj_eq_dist_eq θ c t
    exact mem_image_of_mem _ (hd.trans_le ht)

/-- The projection of an open disk is the open interval of the same radius about the projection of
its centre. -/
theorem image_planeLineProj_ball (θ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    planeLineProj θ '' Metric.ball c r = Metric.ball (planeLineProj θ c) r := by
  refine Subset.antisymm ?_ fun t ht => ?_
  · simpa only [NNReal.coe_one, one_mul] using
      ((lipschitzWith_planeLineProj θ).mapsTo_ball one_ne_zero c r).image_subset
  · obtain ⟨x, rfl, hd⟩ := exists_planeLineProj_eq_dist_eq θ c t
    exact mem_image_of_mem _ (hd.trans_lt ht)

/-- In polar coordinates, the projection of `r (cos φ, sin φ)` in the direction `θ` is
`r cos (θ - φ)`. -/
theorem planeLineProj_polar (θ r φ : ℝ) :
    planeLineProj θ !₂[r * Real.cos φ, r * Real.sin φ] = r * Real.cos (θ - φ) := by
  rw [planeLineProj_apply, Real.cos_sub]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Every point of the plane is `‖x‖ (cos φ, sin φ)` for some angle `φ`, so its projection in the
direction `θ` is `‖x‖ cos (θ - φ)`. -/
theorem exists_planeLineProj_eq_norm_mul_cos (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : ℝ, ∀ θ, planeLineProj θ x = ‖x‖ * Real.cos (θ - φ) := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, z, sq]
  refine ⟨z.arg, fun θ => ?_⟩
  rw [planeLineProj_apply, Real.cos_sub, ← hz]
  linear_combination (Real.cos θ) * (Complex.norm_mul_cos_arg z).symm +
    (Real.sin θ) * (Complex.norm_mul_sin_arg z).symm

theorem planeLineProj_add_pi (θ : ℝ) : planeLineProj (θ + π) = -planeLineProj θ := by
  ext x
  simp only [planeLineProj_apply, Real.cos_add_pi, Real.sin_add_pi, neg_apply]
  ring

/-- The image in the direction `θ + π` is the reflection of the image in the direction `θ`. -/
theorem image_planeLineProj_add_pi (θ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    planeLineProj (θ + π) '' A = -(planeLineProj θ '' A) := by
  rw [planeLineProj_add_pi, ← image_neg_eq_neg, image_image]
  simp

theorem dimH_image_planeLineProj_add_pi (θ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    dimH (planeLineProj (θ + π) '' A) = dimH (planeLineProj θ '' A) := by
  rw [image_planeLineProj_add_pi, ← image_neg_eq_neg, isometry_neg.dimH_image]

theorem volume_image_planeLineProj_add_pi (θ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    volume (planeLineProj (θ + π) '' A) = volume (planeLineProj θ '' A) := by
  rw [image_planeLineProj_add_pi, Measure.measure_neg]

end TauCeti
