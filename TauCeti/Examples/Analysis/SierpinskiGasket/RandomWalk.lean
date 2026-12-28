/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Basic
public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.CrossingLaw
import TauCeti.Analysis.SierpinskiGasket.Renormalisation
import TauCeti.Examples.Analysis.SierpinskiGasket.Resistance

/-!
# The random walks on the level graphs of the Sierpiński gasket: worked values

Worked values of the simple random walk on the level graphs of the Sierpiński gasket and of its
crossing-time law `ν`, and two paths on these graphs watched at their successive disjoint hits of
the three corners `p₀, p₁, p₂`.

* *Transition probabilities.* From a corner the walk moves to each of its two neighbours with
  probability `1/2` (`walk_cornerVertex_apply_singleton`), and from any other vertex to each of its
  four neighbours with probability `1/4` (`walk_apply_singleton_of_notMem_vertices_zero`).
* *The crossing-time law.* `ν {0} = ν {1} = 0`, `ν {2} = 1/4`, `ν {3} = 3/16` and `ν {4} = 9/64`
  (`crossingLaw_real_singleton_values`): a crossing of the level-one graph takes at least two
  steps, and takes exactly two with probability `1/4`.
* *The generating function.* `Ψ(0) = 0` and `Ψ(1) = 1` (`pgf_crossingLaw_zero`,
  `pgf_crossingLaw_one`).
* *A path on the triangle.* The path `p₀, p₁, p₀, p₂, p₀, p₁, …` (`trianglePath`) moves to a
  different corner at every step and its disjoint hits are `0, 1, 2, …`.
* *A path on the graph of level `1`.* With `qᵢ` the midpoint of the side opposite `pᵢ`, the path
  that goes `p₀, q₁, p₀, q₁, q₀, p₁` and then alternates between `q₀` and `p₁` (`levelOnePath`) has
  the disjoint hits `0`, `5` and no further ones. The return to `p₀` at time `2` and those to `p₁`
  from time `7` on are visits to the corners but not disjoint hits, because the path returns to the
  last corner reached.

## References

* M. T. Barlow, *Diffusions on fractals*, Lectures on probability theory and statistics
  (Saint-Flour, 1995), Lecture Notes in Math. 1690, Springer, 1998, §2.
-/

public section

noncomputable section

open MeasureTheory TauCeti.SierpinskiGasket TauCeti.Probability
open TauCeti.Examples.SierpinskiGasketResistance (midpointVertex coe_midpointVertex)

namespace TauCeti.Examples.SierpinskiGasketRandomWalk

/-! ### Transition probabilities and the crossing-time law -/

/-- From a corner, the walk moves to each of its two neighbours with probability `1/2`. -/
theorem walk_cornerVertex_apply_singleton (n : ℕ) (i : Fin 3) {y : ↥(vertices n)}
    (hy : s(corner i, (y : Plane)) ∈ edges n) :
    (levelNetwork n).walk (cornerVertex n i) {y} = 2⁻¹ := by
  rw [levelNetwork_walk_apply_singleton]
  simp [hy, card_neighbors_corner]

/-- From a vertex other than the three corners, the walk moves to each of its four neighbours with
probability `1/4`. -/
theorem walk_apply_singleton_of_notMem_vertices_zero {n : ℕ} {x y : ↥(vertices n)}
    (hx : (x : Plane) ∉ vertices 0) (hy : s((x : Plane), y) ∈ edges n) :
    (levelNetwork n).walk x {y} = 4⁻¹ := by
  rw [levelNetwork_walk_apply_singleton]
  simp [hy, card_neighbors_of_notMem_vertices_zero x.property hx]

/-- The first masses of the crossing-time law: `ν {0} = ν {1} = 0`, `ν {2} = 1/4`,
`ν {3} = 3/16` and `ν {4} = 9/64`. -/
theorem crossingLaw_real_singleton_values :
    crossingLaw.real {0} = 0 ∧ crossingLaw.real {1} = 0 ∧ crossingLaw.real {2} = 1 / 4 ∧
      crossingLaw.real {3} = 3 / 16 ∧ crossingLaw.real {4} = 9 / 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [measureReal_def]
  · simp [measureReal_def]
  · rw [crossingLaw_real_singleton_add_two 0]
    norm_num
  · rw [crossingLaw_real_singleton_add_two 1]
    norm_num
  · rw [crossingLaw_real_singleton_add_two 2]
    norm_num

/-- The generating function of the crossing-time law vanishes at `0`: `ν {0} = 0`. -/
theorem pgf_crossingLaw_zero : pgf id crossingLaw 0 = 0 := by
  rw [pgf_crossingLaw (by norm_num)]
  norm_num

/-- The generating function of the crossing-time law is `1` at `1`: `ν` is a probability
measure. -/
theorem pgf_crossingLaw_one : pgf id crossingLaw 1 = 1 := by
  rw [pgf_crossingLaw (by norm_num)]
  norm_num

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

end TauCeti.Examples.SierpinskiGasketRandomWalk
