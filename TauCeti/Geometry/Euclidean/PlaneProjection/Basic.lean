/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Haar.Unique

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
* `TauCeti.continuous_planeLineProj`, `TauCeti.measurable_planeLineProj`: the projection is
  jointly continuous in the direction and the point, and measurable in the point.
* `TauCeti.norm_planeLineProj`, `TauCeti.lipschitzWith_planeLineProj`: each projection is a
  linear map of norm `1`, hence `1`-Lipschitz.
* `TauCeti.dimH_image_planeLineProj_le`: `dimH (planeLineProj θ '' A) ≤ min (dimH A) 1`.
* `TauCeti.planeLineProj_polar`, `TauCeti.exists_planeLineProj_eq_norm_mul_cos`: in polar
  coordinates, the projection of `r (cos φ, sin φ)` in direction `θ` is `r cos (θ - φ)`.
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

/-- The projection in a fixed direction is measurable. -/
@[fun_prop]
theorem measurable_planeLineProj (θ : ℝ) : Measurable (planeLineProj θ) :=
  (planeLineProj θ).continuous.measurable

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
