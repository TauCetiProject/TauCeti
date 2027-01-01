/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Sphere
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Boundary

/-!
# Stabilization by the twice-stopped plane

We compute the stop at infinity of the product of a radial relative skeleton with the
real axis in the complex plane, as in Ganatra, Pardon and Shende, *Sectorial descent
for wrapped Fukaya categories*, (1.9). On the max-norm section the resulting stop has
a cylindrical part over the original unit directions and two caps. Even for an empty
original stop the caps contribute their vertices.
-/

public section

open Set Metric

namespace TauCeti.Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the max-norm unit sphere, either factor can supply the unit direction. -/
theorem productStop_eq_union_faces {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set E) (t : Set F) :
    productStop s t =
      (sphere 0 1 ∩ s) ×ˢ (closedBall 0 1 ∩ relativeSkeleton t) ∪
      (closedBall 0 1 ∩ relativeSkeleton s) ×ˢ (sphere 0 1 ∩ t) := by
  rw [productStop_def, sphere_prod, union_inter_distrib_right, prod_inter_prod,
    prod_inter_prod]
  simp only [Prod.fst_zero, Prod.snd_zero, sphere_inter_relativeSkeleton]

/-- The radial skeleton of the plane stopped at the two real ends is the real axis. -/
@[simp]
theorem relativeSkeleton_realEnds :
    relativeSkeleton ({1, -1} : Set ℂ) = range Complex.ofReal := by
  rw [← relativeLiouvilleSkeleton_dilation_sphere_inter (c := 1) zero_lt_one,
    sphere_inter_realEnds, relativeLiouvilleSkeleton_dilation_realAxis zero_lt_one]

/-- The ideal boundary of the real axis consists of its two ends. -/
@[simp]
theorem boundaryDirections_realAxis {c : ℝ} (hc : 0 < c) :
    boundaryDirections hc (range Complex.ofReal) = {1, -1} := by
  rw [← relativeSkeleton_realEnds, boundaryDirections_relativeSkeleton, sphere_inter_realEnds]

/-- Stabilizing by the real axis amounts to taking the product stop with its two ends. -/
@[simp]
theorem boundaryDirections_prod_realAxis {c : ℝ} (hc : 0 < c) (s : Set E) :
    boundaryDirections hc (relativeSkeleton s ×ˢ range Complex.ofReal) =
      productStop s ({1, -1} : Set ℂ) := by
  rw [← relativeSkeleton_realEnds, boundaryDirections_prod_relativeSkeleton]

/-- Stabilizing by the real axis on the left gives the product stop with its two ends
as the left factor. -/
@[simp]
theorem boundaryDirections_realAxis_prod {c : ℝ} (hc : 0 < c) (s : Set E) :
    boundaryDirections hc (range Complex.ofReal ×ˢ relativeSkeleton s) =
      productStop ({1, -1} : Set ℂ) s := by
  rw [← relativeSkeleton_realEnds, boundaryDirections_prod_relativeSkeleton]

/-- The ideal boundary of the product of two real axes is the product stop of their ends. -/
@[simp]
theorem boundaryDirections_realAxis_prod_realAxis {c : ℝ} (hc : 0 < c) :
    boundaryDirections hc (range Complex.ofReal ×ˢ range Complex.ofReal) =
      productStop ({1, -1} : Set ℂ) ({1, -1} : Set ℂ) := by
  rw [← relativeSkeleton_realEnds, boundaryDirections_prod_relativeSkeleton]

/-- The cylinder and the two caps of the stabilized stop in the max-norm section.
The caps meet the cylinder at its two ends. -/
theorem productStop_realAxis_eq_union (s : Set E) :
    productStop s ({1, -1} : Set ℂ) =
      (sphere 0 1 ∩ s) ×ˢ (Complex.ofReal '' Icc (-1) 1) ∪
      (closedBall 0 1 ∩ relativeSkeleton s) ×ˢ {1, -1} := by
  have h : closedBall 0 1 ∩ range Complex.ofReal = Complex.ofReal '' Icc (-1) 1 := by
    rw [← image_preimage_eq_inter_range, ← Real.closedBall_zero_eq_Icc]
    congr 1
    simpa only [Complex.ofReal_zero] using Complex.isometry_ofReal.preimage_closedBall 0 1
  rw [productStop_eq_union_faces, relativeSkeleton_realEnds, sphere_inter_realEnds, h]

end TauCeti.Radial
