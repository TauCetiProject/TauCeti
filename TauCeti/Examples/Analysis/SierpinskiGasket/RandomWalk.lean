/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Basic
public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.CrossingLaw
import TauCeti.Examples.Analysis.SierpinskiGasket.Resistance
import TauCeti.Examples.Analysis.SierpinskiGasket.SampledRightHandSide

/-!
# Examples: disjoint hits on the Sierpiński gasket

Two paths on the level graphs of the Sierpiński gasket, watched at their successive disjoint hits of
the three corners `p₀, p₁, p₂`:

* on the triangle, the path `p₀, p₁, p₀, p₂, p₀, p₁, …` moves to a different corner at every step
  and its disjoint hits are `0, 1, 2, …`;
* on the graph of level `1`, with `qᵢ` the midpoint of the side opposite `pᵢ`, the path that goes
  `p₀, q₁, p₀, q₁, q₀, p₁` and then alternates between `q₀` and `p₁` has the disjoint hits `0`,
  `5` and no further ones. The return to `p₀` at time `2` and those to `p₁` from time `7` on are
  visits to the corners but not disjoint hits, because the path returns to the last corner reached.

The file ends with the first masses of the crossing law.

## References

* M. T. Barlow, *Diffusions on fractals*, in *Lectures on probability theory and statistics*
  (Saint-Flour, 1995), Lecture Notes in Mathematics 1690, Springer, 1998, §2.
-/

public section

noncomputable section

open TauCeti.Probability TauCeti.SierpinskiGasket
open TauCeti.Examples.SierpinskiGasketResistance (midpointVertex coe_midpointVertex)
open TauCeti.Examples.SierpinskiGasketSampledRightHandSide
  (sideMidpoint sideMidpoint_notMem_vertices_zero)

namespace TauCeti.Examples.SierpinskiGasketRandomWalk

/-! ### A path on the triangle -/

/-- The path `p₀, p₁, p₀, p₂, p₀, p₁, …` of period `4` on the triangle. -/
def trianglePath (k : ℕ) : ↥(vertices 0) :=
  cornerVertex 0 (![0, 1, 0, 2] (Fin.ofNat 4 k))

-- The disjoint hits of the corners by this path are the times `0, 1, 2, …`.
example (k : ℕ) : disjointHits (levelSet 0 0) trianglePath k = k := by
  refine disjointHits_eq_natCast (fun k ↦ by simp) (fun k h ↦ ?_) k
  have hk : Fin.ofNat 4 (k + 1) = Fin.ofNat 4 k + 1 := by
    ext
    simp [Fin.val_add]
  have h' : ![(0 : Fin 3), 1, 0, 2] (Fin.ofNat 4 k + 1) = ![0, 1, 0, 2] (Fin.ofNat 4 k) := by
    rw [← hk]
    have h₀ := congrArg Subtype.val h
    simp only [trianglePath, coe_cornerVertex] at h₀
    exact corner_injective h₀
  generalize Fin.ofNat 4 k = i at h'
  revert i
  decide

/-! ### A path on the graph of level `1` -/

/-- The path on the graph of level `1` that goes `p₀, q₁, p₀, q₁, q₀, p₁` and then alternates
between `q₀` and `p₁`. -/
def levelOnePath : ℕ → ↥(vertices 1)
  | 0 => cornerVertex 1 0
  | 1 => midpointVertex 0 1
  | 2 => cornerVertex 1 0
  | 3 => midpointVertex 0 1
  | 4 => midpointVertex 0 0
  | k + 5 => if Even k then cornerVertex 1 1 else midpointVertex 0 0

-- Every step of the path is an edge of the graph of level `1`.
example (k : ℕ) : (levelOnePath (k + 1) : Plane) ∈ neighbors 1 (levelOnePath k) := by
  have h (i : Fin 3) := neighbors_succ_wordMap_midpoint (m := 0) Fin.elim0 i
  have e : (1 : Fin 3) + 1 = 2 ∧ (1 : Fin 3) + 2 = 0 := by decide
  -- The neighbours of `q₀` are `p₁, p₂, q₁, q₂`, and those of `q₁` are `p₂, p₀, q₂, q₀`.
  have hq₀ := h 0
  have hq₁ := h 1
  simp only [List.ofFn_zero, IFS.wordMap_nil, id_eq, zero_add] at hq₀
  simp only [List.ofFn_zero, IFS.wordMap_nil, id_eq, zero_add, e.1, e.2] at hq₁
  have h₀ : s(midpoint ℝ (corner 1) (corner 2), corner 1) ∈ edges 1 :=
    mem_neighbors.1 (by rw [hq₀]; simp)
  have h₁ (y : Plane) (hy : y = corner 0 ∨ y = midpoint ℝ (corner 1) (corner 2)) :
      s(midpoint ℝ (corner 2) (corner 0), y) ∈ edges 1 :=
    mem_neighbors.1 (by
      rw [hq₁]
      rcases hy with rfl | rfl <;> simp)
  match k with
  | 0 | 2 => rw [mem_neighbors_comm]; simpa [levelOnePath] using h₁ _ (.inl rfl)
  | 1 => simpa [levelOnePath] using h₁ _ (.inl rfl)
  | 3 => simpa [levelOnePath] using h₁ _ (.inr rfl)
  | 4 => simpa [levelOnePath] using h₀
  | k + 5 =>
    by_cases hk : Even k
    · rw [mem_neighbors_comm]
      simpa [levelOnePath, hk, Nat.even_add_one] using h₀
    · simpa [levelOnePath, hk, Nat.even_add_one] using h₀

/-- The first disjoint hit is at time `0`, at the corner `p₀`. -/
theorem disjointHits_levelOnePath_zero : disjointHits (levelSet 0 1) levelOnePath 0 = (0 : ℕ) := by
  rw [disjointHits_zero, Nat.cast_withTop]
  exact Function.hittingAfter_eq_start (by simp [levelOnePath])

/-- The second disjoint hit is at time `5`, at the corner `p₁`: the return to `p₀` at time `2` does
not count. -/
theorem disjointHits_levelOnePath_one : disjointHits (levelSet 0 1) levelOnePath 1 = (5 : ℕ) := by
  refine disjointHits_succ_eq_natCast_iff.2 ⟨0, by norm_num, disjointHits_levelOnePath_zero,
    by simp [levelOnePath], ?_, fun r ⟨h0, h5⟩ hr ↦ ?_⟩
  · simp [levelOnePath, Subtype.ext_iff, corner_injective.eq_iff]
  · interval_cases r
    · exact absurd (by simpa [levelOnePath, sideMidpoint] using hr)
        (sideMidpoint_notMem_vertices_zero 1)
    · rfl
    · exact absurd (by simpa [levelOnePath, sideMidpoint] using hr)
        (sideMidpoint_notMem_vertices_zero 1)
    · exact absurd (by simpa [levelOnePath, sideMidpoint] using hr)
        (sideMidpoint_notMem_vertices_zero 0)

/-- There is no third disjoint hit: from time `5` on the only corner that the path visits is
`p₁`. -/
theorem disjointHits_levelOnePath_add_two (k : ℕ) :
    disjointHits (levelSet 0 1) levelOnePath (k + 2) = ⊤ := by
  have h2 : disjointHits (levelSet 0 1) levelOnePath 2 = ⊤ := by
    rw [disjointHits_succ_of_eq disjointHits_levelOnePath_one, Function.hittingAfter_eq_top_iff]
    intro t ht ⟨htA, hne⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_succ_le ht)
    by_cases hj : Even j
    · exact hne (by simp [levelOnePath, hj])
    · exact sideMidpoint_notMem_vertices_zero 0
        (by simpa [levelOnePath, sideMidpoint, hj] using htA)
  exact top_le_iff.1 (h2 ▸ monotone_disjointHits _ _ (Nat.le_add_left 2 k))

-- The skeleton starts with `p₀, p₁`, and the first duration is `5`.
example : skeleton (levelSet 0 1) levelOnePath 0 = cornerVertex 1 0 := by
  rw [skeleton_of_eq disjointHits_levelOnePath_zero, levelOnePath]

example : skeleton (levelSet 0 1) levelOnePath 1 = cornerVertex 1 1 := by
  rw [skeleton_of_eq disjointHits_levelOnePath_one]
  simp [levelOnePath]

example : durations (levelSet 0 1) levelOnePath 0 = 5 := by
  rw [durations_of_eq disjointHits_levelOnePath_zero disjointHits_levelOnePath_one, Nat.sub_zero]

-- The path is at a corner at time `2`, which is not a disjoint hit.
example : levelOnePath 2 ∈ levelSet 0 1 ∧
    ∀ k, disjointHits (levelSet 0 1) levelOnePath k ≠ (2 : ℕ) := by
  refine ⟨by simp [levelOnePath], fun k ↦ ?_⟩
  match k with
  | 0 => simp [disjointHits_levelOnePath_zero, -disjointHits_zero]
  | 1 => simp [disjointHits_levelOnePath_one]
  | k + 2 => simp [disjointHits_levelOnePath_add_two]

/-! ### The first masses of the crossing law -/

example : crossingLaw {0} = 0 := crossingLaw_singleton_of_lt_two (by norm_num)

example : crossingLaw {1} = 0 := crossingLaw_singleton_of_lt_two (by norm_num)

example : crossingLaw.real {2} = 1 / 4 := by
  simp [MeasureTheory.measureReal_def, crossingLaw_singleton_add_two 0]

example : crossingLaw.real {3} = 3 / 16 := by
  rw [MeasureTheory.measureReal_def, crossingLaw_singleton_add_two 1,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num

example : crossingLaw.real {4} = 9 / 64 := by
  rw [MeasureTheory.measureReal_def, crossingLaw_singleton_add_two 2,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num

end TauCeti.Examples.SierpinskiGasketRandomWalk
