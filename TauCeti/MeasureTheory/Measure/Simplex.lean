/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Affine.Simplex
public import TauCeti.MeasureTheory.Measure.Hausdorff
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Topology

/-!
# Hausdorff measure of a simplex

A closed simplex has finite Hausdorff measure in its intrinsic dimension and above
(`Affine.Simplex.hausdorffMeasure_closedInterior_lt_top`), even in an infinite-dimensional space.
-/

public section

namespace Affine.Simplex

open Set MeasureTheory Measure
open scoped ENNReal

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- A closed `n`-simplex in a real normed affine space has finite `s`-dimensional Hausdorff
measure for every `s ≥ n`. -/
theorem hausdorffMeasure_closedInterior_lt_top [MeasurableSpace P] [BorelSpace P] {n : ℕ}
    (K : Simplex ℝ P n) {s : ℝ} (hs : n ≤ s) : μH[s] K.closedInterior < ∞ := by
  -- The closed simplex is an isometric image of a bounded subset of the `n`-dimensional direction
  -- `W` of its affine span.
  let W := vectorSpan ℝ (range K.points)
  have hW : Module.finrank ℝ W = n := K.independent.finrank_vectorSpan (Fintype.card_fin _)
  let f : W → P := fun w ↦ (w : V) +ᵥ K.points 0
  have hf : Isometry f := Isometry.of_dist_eq fun w w' ↦ by
    simp [f, Subtype.dist_eq]
  have himage : f '' (f ⁻¹' K.closedInterior) = K.closedInterior :=
    image_preimage_eq_of_subset fun x hx ↦
      ⟨⟨x -ᵥ K.points 0, vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
        (K.closedInterior_subset_affineSpan hx) (mem_affineSpan ℝ (mem_range_self 0))⟩,
        vsub_vadd x (K.points 0)⟩
  borelize ↥W
  have hlt := (hf.lipschitzWith.lipschitzOnWith (s := f ⁻¹' K.closedInterior)
    ).hausdorffMeasure_image_lt_top
      (hf.antilipschitzWith.isBounded_preimage K.isCompact_closedInterior.isBounded)
  rw [himage, hW] at hlt
  exact (hausdorffMeasure_mono hs _).trans_lt hlt

end Affine.Simplex
