/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Convexity, interior and measure of closed simplices

A closed simplex is convex (`Affine.Simplex.convex_closedInterior`). In a finite-dimensional real
normed space it has nonempty interior exactly when its vertices span the whole space
(`Affine.Simplex.interior_closedInterior_nonempty_iff_affineSpan_eq_top`), in particular when it is
full-dimensional (`Affine.Simplex.interior_closedInterior_nonempty`).

For a simplex of positive dimension, the closed simplex minus the open simplex is the union of the
closed facets, each contained in a proper affine subspace, so it is null for every additive Haar
measure (`Affine.Simplex.addHaar_closedInterior_sdiff_interior`). Hence the open and closed
simplices agree almost everywhere (`Affine.Simplex.interior_ae_eq_closedInterior`).
-/

public section

open Set MeasureTheory Module

namespace Affine.Simplex

variable {n : ℕ}

/-- A closed simplex is convex. -/
theorem convex_closedInterior {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (s : Simplex 𝕜 V n) : Convex 𝕜 s.closedInterior := by
  rw [← s.convexHull_eq_closedInterior]
  exact convex_convexHull 𝕜 _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A closed simplex has nonempty interior exactly when its vertices span the whole space. -/
theorem interior_closedInterior_nonempty_iff_affineSpan_eq_top (s : Simplex ℝ E n) :
    (interior s.closedInterior).Nonempty ↔ affineSpan ℝ (range s.points) = ⊤ := by
  rw [← s.convexHull_eq_closedInterior, interior_convexHull_nonempty_iff_affineSpan_eq_top]

/-- A full-dimensional closed simplex has nonempty interior. -/
theorem interior_closedInterior_nonempty (s : Simplex ℝ E n) (hrank : finrank ℝ E = n) :
    (interior s.closedInterior).Nonempty :=
  s.interior_closedInterior_nonempty_iff_affineSpan_eq_top.mpr (s.affineSpan_eq_top hrank)

variable [MeasurableSpace E] [BorelSpace E]

/-- The closed facets of a simplex of positive dimension, which make up the closed simplex minus
the open simplex, form a null set for any additive Haar measure. -/
theorem addHaar_closedInterior_sdiff_interior [NeZero n] (μ : Measure E) [μ.IsAddHaarMeasure]
    (s : Simplex ℝ E n) : μ (s.closedInterior \ s.interior) = 0 := by
  rw [s.closedInterior_sdiff_interior]
  refine measure_iUnion_null fun i => measure_mono_null
    (s.faceOpposite i).closedInterior_subset_affineSpan
    (Measure.addHaar_affineSubspace μ _ fun htop => s.points_notMem_affineSpan_faceOpposite i ?_)
  rw [htop]
  exact AffineSubspace.mem_top ℝ E _

/-- The open and closed simplices of positive dimension agree almost everywhere for any additive
Haar measure. -/
theorem interior_ae_eq_closedInterior [NeZero n] {μ : Measure E} [μ.IsAddHaarMeasure]
    (s : Simplex ℝ E n) : s.interior =ᵐ[μ] s.closedInterior := by
  rw [ae_eq_set]
  exact ⟨by simp [sdiff_eq_empty.mpr s.interior_subset_closedInterior],
    s.addHaar_closedInterior_sdiff_interior μ⟩

end Affine.Simplex
