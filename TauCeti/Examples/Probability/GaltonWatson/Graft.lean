/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Graft
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.GaltonWatson.SubtreeIndependence

/-!
# Examples: grafting on BGW trees and on Kesten's tree

Worked values for the probabilities of the sets `𝕋(t, x)` of trees that agree with a finite plane
tree `t` off the subtree at a vertex `x`.

* Grafting at the root of any tree imposes nothing: `𝕋(t, [])` has probability `1` for the BGW tree,
  and for Kesten's tree when `0 < m < ∞`.
* The star with `k + 1` leaves, grafted at its first leaf: the BGW tree lies in `𝕋(t, x)` with
  probability `ν {k + 1} * ν {0} ^ k`, and so does Kesten's tree when `m = 1`.
* Critical binary branching, `ν = ½ δ₀ + ½ δ₂`, and the cherry grafted at its first leaf: Kesten's
  tree lies in `𝕋(t, x)` with probability `1/4`.
-/

public section

open MeasureTheory Measure TauCeti TauCeti.PlaneTree
open scoped ENNReal

namespace TauCeti.Examples.Graft

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

-- At the root, `𝕋(t, x)` is the set of all trees and the size-biasing factor is `1`.
example (t : PlaneTree Unit) : bgwLaw ν (t.toLocallyFinite.graftSet []) = 1 := by
  simp

example (hm : offspringMean ν ≠ 0) (hm' : offspringMean ν ≠ ∞) (t : PlaneTree Unit) :
    kestenLaw ν (t.toLocallyFinite.graftSet []) = 1 := by
  rw [kestenLaw_graftSet hm hm' (by simp)]
  simp

/-- The star with `k + 1` leaves, grafted at its first leaf: the root has `k + 1` children, and the
`k` other leaves have none. -/
theorem bgwLaw_graftSet_star (k : ℕ) :
    bgwLaw ν ((node () (List.replicate (k + 1) (leaf ()))).toLocallyFinite.graftSet [1]) =
      ν {k + 1} * ν {0} ^ k := by
  -- the vertices that do not extend `[1]` are the root and the leaves `[2], …, [k + 1]`
  have hV : {u ∈ (node () (List.replicate (k + 1) (leaf ()))).vertices.toFinset | ¬[1] <+: u} =
      insert [] ((Finset.range k).image fun i ↦ [i + 2]) := by
    ext u
    simp only [Finset.mem_filter, List.mem_toFinset, mem_vertices_node_replicate_leaf,
      Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨rfl | ⟨_ | i, hi, rfl⟩, hu⟩
      · exact .inl rfl
      · simp at hu
      · exact .inr ⟨i, by omega, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · simp
      · exact ⟨.inr ⟨i + 1, by omega, rfl⟩, by simp⟩
  have hdeg (i : ℕ) (hi : i ∈ Finset.range k) :
      (node () (List.replicate (k + 1) (leaf ()))).degreeAt [i + 2] = 0 := by
    simp [Finset.mem_range.1 hi]
  rw [bgwLaw_graftSet, hV, Finset.prod_insert (by simp),
    Finset.prod_image (by simp), Finset.prod_congr rfl fun i hi ↦ by rw [hdeg i hi]]
  simp

-- For a critical offspring law, Kesten's tree gives the same probability to this set.
example (hm : offspringMean ν = 1) (k : ℕ) :
    kestenLaw ν ((node () (List.replicate (k + 1) (leaf ()))).toLocallyFinite.graftSet [1]) =
      ν {k + 1} * ν {0} ^ k := by
  rw [kestenLaw_graftSet (by simp [hm]) (by simp [hm]) (by simp [List.replicate_succ]),
    bgwLaw_graftSet_star, hm]
  simp

-- With offspring law `½ δ₀ + ½ δ₂`, the root of Kesten's tree has two children, the spine passes
-- through the first one with probability `½`, and the second one is then a leaf with
-- probability `½`.
example :
    kestenLaw ((2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 2)
      ((node () [leaf (), leaf ()]).toLocallyFinite.graftSet [1]) = 2⁻¹ * 2⁻¹ := by
  have := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul ENNReal.inv_two_add_inv_two
    (dirac 0) (dirac 2)
  have hm : offspringMean ((2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 2) = 1 := by
    simp [ENNReal.inv_mul_cancel]
  rw [kestenLaw_graftSet (by simp [hm]) (by simp [hm]) (by simp), hm]
  have h := bgwLaw_graftSet_star (ν := (2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 2) 1
  simpa [List.replicate_succ] using h

end TauCeti.Examples.Graft
