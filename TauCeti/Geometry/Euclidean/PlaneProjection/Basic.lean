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

/-!
# Projections of the plane onto lines through the origin

For an angle `θ`, `TauCeti.planeProj θ` is the orthogonal projection of the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` onto the line through the origin in the direction `(cos θ, sin θ)`,
with the line identified with `ℝ`: it is the inner product with `(cos θ, sin θ)`, so
`planeProj θ x = cos θ * x 0 + sin θ * x 1`. These are the projections of the projection
theorems of Marstrand, Kaufman and Mattila, which describe the dimension and the length of
`planeProj θ '' A` for almost every `θ`.

## Main results

* `TauCeti.planeProj_apply`: the coordinate formula.
* `TauCeti.norm_planeProj`, `TauCeti.lipschitzWith_planeProj`: each projection is a linear map
  of norm `1`, hence `1`-Lipschitz.
* `TauCeti.dimH_image_planeProj_le`: `dimH (planeProj θ '' A) ≤ min (dimH A) 1`.
* `TauCeti.planeProj_polar`, `TauCeti.exists_planeProj_eq_norm_mul_cos`: in polar coordinates,
  the projection of `r (cos φ, sin φ)` in direction `θ` is `r cos (θ - φ)`.
* `TauCeti.planeProj_add_pi`: `planeProj (θ + π) = -planeProj θ`, so the images in the directions
  `θ` and `θ + π` are reflections of each other and have the same Hausdorff dimension and length
  (`TauCeti.dimH_image_planeProj_add_pi`, `TauCeti.volume_image_planeProj_add_pi`).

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
noncomputable def planeProj (θ : ℝ) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  innerSL ℝ !₂[Real.cos θ, Real.sin θ]

@[simp]
theorem planeProj_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeProj θ x = Real.cos θ * x 0 + Real.sin θ * x 1 := by
  simp [planeProj, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem planeProj_zero_apply (x : EuclideanSpace ℝ (Fin 2)) : planeProj 0 x = x 0 := by
  simp

theorem planeProj_pi_div_two_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeProj (π / 2) x = x 1 := by
  simp

/-- The projection depends continuously on the direction and the point jointly. -/
@[fun_prop]
theorem continuous_planeProj :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeProj p.1 p.2 := by
  simp only [planeProj_apply]
  fun_prop

@[simp]
theorem norm_planeProj (θ : ℝ) : ‖planeProj θ‖ = 1 := by
  rw [planeProj, innerSL_apply_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

theorem lipschitzWith_planeProj (θ : ℝ) : LipschitzWith 1 (planeProj θ) := by
  have h : ‖planeProj θ‖₊ = 1 := NNReal.eq (norm_planeProj θ)
  simpa [h] using (planeProj θ).lipschitzWith

/-- Projecting onto a line does not increase the Hausdorff dimension, which is moreover at most
`1`, the dimension of the line. -/
theorem dimH_image_planeProj_le (θ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    dimH (planeProj θ '' A) ≤ min (dimH A) 1 :=
  le_min ((lipschitzWith_planeProj θ).dimH_image_le A)
    ((dimH_mono (subset_univ _)).trans Real.dimH_univ.le)

/-- In polar coordinates, the projection of `r (cos φ, sin φ)` in the direction `θ` is
`r cos (θ - φ)`. -/
theorem planeProj_polar (θ r φ : ℝ) :
    planeProj θ !₂[r * Real.cos φ, r * Real.sin φ] = r * Real.cos (θ - φ) := by
  rw [planeProj_apply, Real.cos_sub]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Every point of the plane is `‖x‖ (cos φ, sin φ)` for some angle `φ`, so its projection in the
direction `θ` is `‖x‖ cos (θ - φ)`. -/
theorem exists_planeProj_eq_norm_mul_cos (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : ℝ, ∀ θ, planeProj θ x = ‖x‖ * Real.cos (θ - φ) := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, z, sq]
  refine ⟨z.arg, fun θ => ?_⟩
  rw [planeProj_apply, Real.cos_sub, ← hz]
  linear_combination (Real.cos θ) * (Complex.norm_mul_cos_arg z).symm +
    (Real.sin θ) * (Complex.norm_mul_sin_arg z).symm

theorem planeProj_add_pi (θ : ℝ) : planeProj (θ + π) = -planeProj θ := by
  ext x
  simp only [planeProj_apply, Real.cos_add_pi, Real.sin_add_pi, neg_apply]
  ring

/-- The image in the direction `θ + π` is the reflection of the image in the direction `θ`. -/
theorem image_planeProj_add_pi (θ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    planeProj (θ + π) '' A = -(planeProj θ '' A) := by
  rw [planeProj_add_pi, ← image_neg_eq_neg, image_image]
  simp

theorem dimH_image_planeProj_add_pi (θ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    dimH (planeProj (θ + π) '' A) = dimH (planeProj θ '' A) := by
  rw [image_planeProj_add_pi, ← image_neg_eq_neg, isometry_neg.dimH_image]

theorem volume_image_planeProj_add_pi (θ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    volume (planeProj (θ + π) '' A) = volume (planeProj θ '' A) := by
  rw [image_planeProj_add_pi, Measure.measure_neg]

end TauCeti
