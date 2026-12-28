/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Radial.ProductStop

/-!
# Stabilization of a radial stop

For the plane stopped at the two ends of the real axis, the max norm section of the
product consists of a cylinder over the original unit directions and two copies of
the truncated relative skeleton. The cylinder meets these caps at heights ±1.
This computes the stabilization in Ganatra–Pardon–Shende, *Sectorial descent for
wrapped Fukaya categories*, (1.9), in the radial model.
-/

public section

open Set Metric

namespace TauCeti.Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Split a product stop according to which coordinate attains the maximum norm.
The two pieces overlap where both coordinates have norm one. -/
theorem productStop_eq_union (s : Set E) (t : Set F) :
    productStop s t =
      (sphere 0 1 ∩ s) ×ˢ (closedBall 0 1 ∩ relativeSkeleton t) ∪
      (closedBall 0 1 ∩ relativeSkeleton s) ×ˢ (sphere 0 1 ∩ t) := by
  rw [productStop_def, sphere_prod, union_inter_distrib_right, prod_inter_prod,
    prod_inter_prod]
  simp

/-- The two real ends of the complex plane generate the full real axis. -/
theorem relativeSkeleton_realEnds :
    relativeSkeleton ({1, -1} : Set ℂ) = range Complex.ofReal := by
  have h : sphere (0 : ℂ) 1 ∩ {1, -1} = {1, -1} := by
    exact inter_eq_right.mpr (by simp [insert_subset_iff])
  rw [← relativeLiouvilleSkeleton_dilation_sphere_inter one_pos, h,
    relativeLiouvilleSkeleton_dilation_realAxis one_pos]

/-- Stabilization attaches a copy of the closed unit truncation of the cone at
each end of the cylinder over the unit directions of the stop. -/
theorem productStop_realEnds (s : Set E) :
    productStop s ({1, -1} : Set ℂ) =
      (sphere 0 1 ∩ s) ×ˢ (Complex.ofReal '' Icc (-1) 1) ∪
      (closedBall 0 1 ∩ relativeSkeleton s) ×ˢ {1, -1} := by
  have h : closedBall (0 : ℂ) 1 ∩ range Complex.ofReal = Complex.ofReal '' Icc (-1) 1 := by
    ext z
    constructor
    · rintro ⟨hz, r, rfl⟩
      exact ⟨r, by simpa [abs_le] using hz, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨by simpa [abs_le] using hr, ⟨r, rfl⟩⟩
  rw [productStop_eq_union, relativeSkeleton_realEnds, h,
    inter_eq_right.mpr (show ({1, -1} : Set ℂ) ⊆ sphere 0 1 by simp [insert_subset_iff])]

end TauCeti.Radial
