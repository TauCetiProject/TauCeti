/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Normed.Affine.Simplex
public import TauCeti.MeasureTheory.Measure.Hausdorff
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Topology
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Hausdorff measure of a simplex

A closed simplex has finite Hausdorff measure in its intrinsic dimension and above
(`Affine.Simplex.hausdorffMeasure_closedInterior_lt_top`), even in an infinite-dimensional space.
Two distinct closed facets meet in a null set for the Hausdorff measure of the facet dimension, as
they share only a face of one dimension less, or no point if the simplex is a segment
(`Affine.Simplex.euclideanHausdorffMeasure_inter_closedInterior_faceOpposite_eq_zero`).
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

/-- Two distinct closed facets of a simplex meet in a set that is null for the Hausdorff measure
of the facet dimension. -/
theorem euclideanHausdorffMeasure_inter_closedInterior_faceOpposite_eq_zero [MeasurableSpace P]
    [BorelSpace P] {n : ℕ} (K : Simplex ℝ P (n + 1)) {i j : Fin (n + 2)} (hij : i ≠ j) :
    μHE[n] ((K.faceOpposite i).closedInterior ∩ (K.faceOpposite j).closedInterior) = 0 := by
  classical
  obtain _ | n := n
  · -- The facets of a segment are its endpoints, which are distinct.
    simp only [closedInterior_eq_singleton, faceOpposite_point_eq_point_rev]
    rw [singleton_inter_eq_empty.2 fun h ↦ hij (Fin.rev_injective (K.independent.injective h)),
      measure_empty]
  -- Both omitted vertices have weight zero, so the intersection lies in the common n-face.
  have hc : ({i, j}ᶜ : Finset (Fin (n + 3))).card = n + 1 := by
    simp [Finset.card_compl, hij]
  have hsub : (K.faceOpposite i).closedInterior ∩ (K.faceOpposite j).closedInterior ⊆
      (K.face hc).closedInterior := by
    rintro x ⟨hi, hj⟩
    obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (K.closedInterior_subset_affineSpan
        (K.closedInterior_faceOpposite_subset_closedInterior i hi))
    simp only [faceOpposite, affineCombination_mem_closedInterior_face_iff_nonneg _ _ hw,
      Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_not] at hi hj ⊢
    grind
  apply Measure.euclideanHausdorffMeasure_eq_zero_iff.mpr
  refine measure_mono_null hsub ?_
  refine (Measure.hausdorffMeasure_zero_or_top (d₁ := n) ?_ _).resolve_right
    ((K.face hc).hausdorffMeasure_closedInterior_lt_top le_rfl).ne
  exact_mod_cast Nat.lt_succ_self n

end Affine.Simplex
