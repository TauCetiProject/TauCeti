/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import TauCeti.Analysis.Complex.UpperHalfPlane.Bisector.Geometry
import TauCeti.MeasureTheory.Group.IsometricSMul

/-!
# Uniqueness of projective lifts for countable hyperbolic quotients

Two projective real isometries inducing the same map to the orbit quotient of a countable
subgroup differ by left multiplication by one element of that subgroup. Torsion and
orientation-reversing transformations are allowed. Distinct isometries may agree on an entire
geodesic, but this agreement set has zero hyperbolic area, so countably many such sets cannot
cover the upper half-plane.
-/

public section

open MeasureTheory UpperHalfPlane
open scoped MatrixGroups

namespace Subgroup

/-- Projective real isometries with the same projection to a countable subgroup's orbit space
differ by left multiplication by one subgroup element, independently of the point. -/
theorem exists_eq_mul_of_quotient_smul_eq (Δ : Subgroup PGL(2, ℝ)) [Countable Δ]
    (a b : PGL(2, ℝ))
    (h : ∀ z : ℍ, (⟦b • z⟧ : MulAction.orbitRel.Quotient Δ ℍ) = ⟦a • z⟧) :
    ∃ δ : Δ, b = (δ : PGL(2, ℝ)) * a := by
  apply (volume : Measure ℍ).exists_eq_of_frequently_smul_eq
    (fun _ _ hpq ↦ TauCeti.UpperHalfPlane.volume_setOf_dist_eq_dist hpq)
    (fun δ : Δ ↦ (δ : PGL(2, ℝ)) * a)
  apply Filter.Frequently.of_forall
  intro z
  obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (h z))
  exact ⟨δ, by simpa only [mul_smul, Subgroup.smul_def] using hδ.symm⟩

end Subgroup
