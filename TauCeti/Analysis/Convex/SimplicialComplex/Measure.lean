/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Data.Set.PowersetCard

/-!
# The measure of the underlying space of a simplicial complex

Let `K` be a geometric simplicial complex with finitely many faces in a real space `E` of dimension
`d`. A face with at most `d` vertices is a null set, and two different faces meet in a null set. So
the measure of the underlying space of `K` is the sum of the measures of the faces with `d + 1`
vertices. The complex need not be pure.

## Main statement

* `Geometry.SimplicialComplex.addHaar_space`: the measure of the underlying space of a finite
  complex is the sum of the measures of its faces with `d + 1` vertices.
-/

public section

open MeasureTheory Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The measure of a triangulated set.** In a real space of dimension `d`, the measure of the
underlying space of a complex with finitely many faces is the sum of the measures of its faces with
`d + 1` vertices. -/
theorem Geometry.SimplicialComplex.addHaar_space {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ K.space = ∑ s ∈ hK.toFinset with s.card = finrank ℝ E + 1, μ (convexHull ℝ (s : Set E)) := by
  classical
  have hnull {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card ≠ finrank ℝ E + 1) :
      μ (convexHull ℝ (s : Set E)) = 0 := by
    have h := SimplicialComplex.finrank_direction_affineSpan_add_one hs
    have hle := (affineSpan ℝ (s : Set E)).direction.finrank_le
    exact s.addHaar_convexHull_eq_zero_of_card_le (by omega) μ
  have hspace : K.space = ⋃ s ∈ hK.toFinset, convexHull ℝ (s : Set E) := by
    simp [SimplicialComplex.space]
  rw [hspace, measure_biUnion_finset₀ _ fun s _ ↦ (convex_convexHull ℝ _).nullMeasurableSet μ,
    Finset.sum_filter_of_ne fun s hs h ↦ ?_]
  · exact not_not.1 fun hcard ↦ h (hnull (hK.mem_toFinset.1 hs) hcard)
  -- Two different faces meet in the convex hull of at most `d` points.
  intro s hs t ht hst
  rw [Finset.mem_coe, hK.mem_toFinset] at hs ht
  by_cases hcs : s.card = finrank ℝ E + 1
  · by_cases hct : t.card = finrank ℝ E + 1
    · have hlt : (s ∩ t).card < finrank ℝ E + 1 := Set.powersetCard.card_inter_lt_of_ne
        (s := ⟨s, Set.powersetCard.mem_iff.2 hcs⟩) (t := ⟨t, Set.powersetCard.mem_iff.2 hct⟩)
        fun h ↦ hst (congrArg Subtype.val h)
      rw [Function.onFun, AEDisjoint, K.convexHull_inter_convexHull hs ht, ← Finset.coe_inter]
      exact (s ∩ t).addHaar_convexHull_eq_zero_of_card_le (by omega) μ
    · exact measure_mono_null Set.inter_subset_right (hnull ht hct)
  · exact measure_mono_null Set.inter_subset_left (hnull hs hcs)
