/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Regularity.Partition.Energy
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Regularity.Energy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Regression examples: the size-weighted energy of a graph partition

These examples compute `SimpleGraph.weightedEnergy` on three-vertex graphs, through public
statements only, and check its two conventions: every ordered pair of parts is summed, the diagonal
blocks included, and the density of a part with itself is normalized by `|A|²`.

* The path `0 - 1 - 2`, which is `K_{2,1}` with the parts `{0, 2}` and `{1}`, has weighted energy
  `4 / 9` over this bipartition: the two off-diagonal blocks have density `1` and weight `2 / 9`,
  and the diagonal blocks have density `0`. Its partition into singletons also has energy `4 / 9`,
  as monotonicity under refinement allows. Mathlib's unweighted `Finpartition.energy`, which sums
  the squared densities over the ordered pairs of distinct parts and divides by the square of the
  number of parts, drops from `1 / 2` to `4 / 9` under the same refinement, so it is not monotone
  under arbitrary refinement.
* The triangle `K₃` has energy `4 / 9` over the partition into one part, whose density is `6 / 9`,
  and energy `2 / 3` over the partition into singletons, the proportion of ordered pairs of
  vertices that are adjacent. Summed over the nine ordered pairs of vertices, the densities between
  the parts through them differ by `4` between the two partitions, against the bound `3 √2` that
  `SimpleGraph.sum_sum_abs_edgeDensity_part_sub_le` derives from the energy gap `2 / 9`.
-/

open Finset SimpleGraph

public section

namespace TauCeti.Examples.WeightedEnergy

/-! ### The path on three vertices -/

/-- The bipartition of the path `0 - 1 - 2` into the side `{0, 2}` and the middle vertex `{1}`,
the two sides of `K_{2,1}`. -/
def pathBipartition : Finpartition (univ : Finset (Fin 3)) where
  parts := {{0, 2}, {1}}
  supIndep := (Finset.supIndep_pair (by decide)).2 (by decide)
  sup_parts := by decide
  bot_notMem := by decide

-- The size-weighted energy of the path over the bipartition `{0, 2}`, `{1}`.
example : (pathGraph 3).weightedEnergy pathBipartition = 4 / 9 := by
  rw [weightedEnergy_def]
  have hne : ({0, 2} : Finset (Fin 3)) ≠ {1} := by decide
  simp only [pathBipartition, sum_pair hne, edgeDensity_def, Fintype.card_fin]
  -- Natural-number counts by evaluation, then rational arithmetic by `norm_num`.
  have hAA : #((pathGraph 3).interedges {0, 2} {0, 2}) = 0 := by decide
  have hAB : #((pathGraph 3).interedges {0, 2} {1}) = 2 := by decide
  have hBA : #((pathGraph 3).interedges {1} {0, 2}) = 2 := by decide
  have hBB : #((pathGraph 3).interedges {1} {1}) = 0 := by decide
  have hA : #({0, 2} : Finset (Fin 3)) = 2 := by decide
  rw [hAA, hAB, hBA, hBB, hA, card_singleton]
  norm_num

-- The size-weighted energy of the path over the partition into singletons.
example : (pathGraph 3).weightedEnergy ⊥ = 4 / 9 := by
  rw [weightedEnergy_eq_sum_part]
  simp only [Fin.sum_univ_three, Finpartition.part_bot (mem_univ _), edgeDensity_def,
    card_singleton, Fintype.card_fin]
  have h : ∀ a b : Fin 3, #((pathGraph 3).interedges {a} {b}) =
      if (pathGraph 3).Adj a b then 1 else 0 := by
    decide
  simp only [h]
  norm_num [pathGraph_adj]

-- Mathlib's unweighted energy of the path over the bipartition averages the two off-diagonal
-- squared densities over the `2²` ordered pairs of parts.
example : pathBipartition.energy (pathGraph 3) = 1 / 2 := by
  have hoff : pathBipartition.parts.offDiag = {({0, 2}, {1}), ({1}, {0, 2})} := by decide
  have hne : ({0, 2} : Finset (Fin 3)) ≠ {1} := by decide
  rw [Finpartition.energy, hoff, sum_pair (by decide)]
  simp only [pathBipartition, card_pair hne, edgeDensity_def]
  have hAB : #((pathGraph 3).interedges {0, 2} {1}) = 2 := by decide
  have hBA : #((pathGraph 3).interedges {1} {0, 2}) = 2 := by decide
  rw [hAB, hBA, card_pair (by decide), card_singleton]
  norm_num

-- Refining the bipartition into singletons lowers Mathlib's unweighted energy to `4 / 9`: four of
-- the six ordered pairs of distinct singletons are adjacent.
example : (⊥ : Finpartition (univ : Finset (Fin 3))).energy (pathGraph 3) = 4 / 9 := by
  have hoff : (⊥ : Finpartition (univ : Finset (Fin 3))).parts.offDiag =
      {({0}, {1}), ({0}, {2}), ({1}, {0}), ({1}, {2}), ({2}, {0}), ({2}, {1})} := by decide
  rw [Finpartition.energy, Finpartition.card_bot, card_univ, Fintype.card_fin, hoff]
  norm_num [edgeDensity_def, pathGraph_adj]

/-! ### The triangle -/

/-- The partition of the triangle into one part has energy `(6 / 9)² = 4 / 9`. -/
theorem weightedEnergy_top_triangle : (⊤ : SimpleGraph (Fin 3)).weightedEnergy ⊤ = 4 / 9 := by
  rw [weightedEnergy_def, Finpartition.parts_top univ_nonempty.ne_empty]
  simp only [sum_singleton, edgeDensity_def, card_univ, Fintype.card_fin]
  have h : #((⊤ : SimpleGraph (Fin 3)).interedges univ univ) = 6 := by decide
  rw [h]
  norm_num

/-- The partition of the triangle into singletons has energy `6 / 9`: each of the six ordered
pairs of distinct vertices contributes `1 / 9`, and the three diagonal pairs contribute `0`. -/
theorem weightedEnergy_bot_triangle : (⊤ : SimpleGraph (Fin 3)).weightedEnergy ⊥ = 2 / 3 := by
  rw [weightedEnergy_eq_sum_part]
  norm_num [Fin.sum_univ_three, Finpartition.part_bot (mem_univ _), edgeDensity_def]

/-- Summed over the nine ordered pairs of vertices of the triangle, the densities between the
singletons through them differ by `4` from the density `6 / 9` of the partition into one part:
by `1 / 3` on each of the six pairs of distinct vertices, and by `2 / 3` on each of the three
diagonal pairs. -/
theorem sum_sum_abs_edgeDensity_part_sub_triangle :
    ∑ x : Fin 3, ∑ y : Fin 3,
      |((⊤ : SimpleGraph (Fin 3)).edgeDensity ((⊥ : Finpartition univ).part x)
          ((⊥ : Finpartition univ).part y) : ℝ) -
        (⊤ : SimpleGraph (Fin 3)).edgeDensity ((⊤ : Finpartition univ).part x)
          ((⊤ : Finpartition univ).part y)| = 4 := by
  have h : #((⊤ : SimpleGraph (Fin 3)).interedges univ univ) = 6 := by decide
  norm_num [Fin.sum_univ_three, Finpartition.part_bot (mem_univ _),
    Finpartition.part_top (mem_univ _), edgeDensity_def, h]

-- The energy gap `2 / 3 - 4 / 9 = 2 / 9` bounds the summed deviation by `√(2 / 9) · 3² = 3 √2`,
-- which the actual deviation `4` nearly attains.
example : (4 : ℝ) ≤ √(2 / 9) * 3 ^ 2 := by
  have h := (⊤ : SimpleGraph (Fin 3)).sum_sum_abs_edgeDensity_part_sub_le
    (bot_le : (⊥ : Finpartition (univ : Finset (Fin 3))) ≤ ⊤) (ε := 2 / 9)
    (by rw [weightedEnergy_bot_triangle, weightedEnergy_top_triangle]; norm_num)
  rwa [sum_sum_abs_edgeDensity_part_sub_triangle, Fintype.card_fin, Nat.cast_ofNat] at h

end TauCeti.Examples.WeightedEnergy
