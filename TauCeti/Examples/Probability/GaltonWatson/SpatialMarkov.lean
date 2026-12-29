/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.SpatialMarkov
import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Graft
import TauCeti.Examples.Probability.GaltonWatson.ConditionedOffspring
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: size-conditioned trees agreeing with a given tree off a subtree

Worked cases of `TauCeti.PlaneTree.simplyGeneratedLaw_range_graft` and
`MeasureTheory.Measure.tendsto_sizeConditionedLaw_range_graft_of_offspringMean_eq_one`. The grafts
of the cherry at its first leaf are the plane trees whose root has two children, the second one
being a leaf.

* The uniform plane tree with `k + 3` vertices is such a tree with probability
  `catalan k / catalan (k + 2)`. For four vertices this is `1 / 5`.
* For geometric offspring of parameter `½`, a critical law, the probability converges to
  `ν {2} ν {0} = 1 / 16`.
* The limit also holds for a critical law of infinite variance.
* For the offspring law `½ δ₀ + ½ δ₁`, of mean `½`, the root of the tree conditioned to have `n ≥ 2`
  vertices has one child with probability `1`, and not `ν {1} = ½` in the limit. So the hypothesis
  that the mean is `1` cannot be dropped.
* For the offspring law `δ₁`, of mean `1`, every size-conditioned law is zero, and the root has one
  child with probability `0`, and not `ν {1} = 1` in the limit. So this law has to be excluded.
* The formula for the probability of a set of grafts fails at an address that is not a vertex.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their
  local limits*, arXiv:1506.05571v3, §3.1.2, p. 15.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open unitInterval (half)
open scoped ENNReal Topology

namespace TauCeti.Examples.SpatialMarkov

open PlaneTree ConditionedOffspring
open GaltonWatsonLocalLimit
  (offspringMean_geometricMeasure_half offspringSpan_geometricMeasure_half)

/-- The plane tree with three vertices whose root has two children. -/
abbrev cherry : PlaneTree Unit := node () [leaf (), leaf ()]

/-- The vertices of the cherry that do not extend its first leaf are the root and the second
leaf. -/
theorem degreesOffSubtree_cherry : cherry.degreesOffSubtree [1] = [2, 0] := by
  simp

/-- The plane tree with two vertices. -/
abbrev edge : PlaneTree Unit := node () [leaf ()]

/-- The only vertex of the edge that does not extend its leaf is the root. -/
theorem degreesOffSubtree_edge : edge.degreesOffSubtree [1] = [1] := by
  simp

/-! ### Uniform plane trees -/

/-- The root of the uniform plane tree with `k + 3` vertices has two children, the second one being
a leaf, with probability `catalan k / catalan (k + 2)`. -/
theorem simplyGeneratedLaw_one_range_graft_cherry (k : ℕ) :
    simplyGeneratedLaw (fun _ ↦ 1) (2 + (k + 1)) (Set.range (cherry.graft [1])) =
      catalan k / catalan (k + 2) := by
  have h := simplyGeneratedLaw_range_graft (fun _ ↦ 1) (t := cherry) (x := [1]) (by simp) (k + 1)
  rw [degreesOffSubtree_cherry, partitionFunction_one (by omega),
    partitionFunction_one (by simp; omega)] at h
  simpa [show 2 + (k + 1) - 1 = k + 2 by omega] using h

-- Among the five plane trees with four vertices, one has this shape.
example : simplyGeneratedLaw (fun _ ↦ 1) 4 (Set.range (cherry.graft [1])) = 5⁻¹ := by
  simpa [catalan_three] using simplyGeneratedLaw_one_range_graft_cherry 1

/-! ### Critical offspring laws -/

-- Geometric offspring of parameter `½`: the limit is `ν {2} ν {0} = 1 / 8 * 1 / 2`.
example : Tendsto (fun j : ℕ ↦ (geometricMeasure half).sizeConditionedLaw (j + 1)
    (Set.range (cherry.graft [1]))) atTop (𝓝 (2⁻¹ ^ 3 * 2⁻¹)) := by
  have h := tendsto_sizeConditionedLaw_range_graft_of_offspringMean_eq_one
    (geometricMeasure half) (t := cherry) (x := [1]) offspringMean_geometricMeasure_half
    (by
      rw [Probability.geometricMeasure_half_singleton]
      exact (pow_lt_one₀ zero_le ENNReal.one_half_lt_one two_ne_zero).ne)
    (by simp)
  simpa [degreesOffSubtree_cherry, Probability.geometricMeasure_half_singleton,
    offspringSpan_geometricMeasure_half] using h

-- A critical law of infinite variance.
example : Tendsto (fun j : ℕ ↦ heavyLaw.sizeConditionedLaw (j + 1)
    (Set.range (cherry.graft [1]))) atTop (𝓝 (heavyLaw {2} * heavyLaw {0})) := by
  simpa [degreesOffSubtree_cherry] using
    tendsto_sizeConditionedLaw_range_graft_of_offspringMean_eq_one heavyLaw (t := cherry)
      (x := [1]) offspringMean_heavyLaw (by simp) (by simp)

/-! ### The hypotheses on the offspring law -/

/-- For the offspring law `½ δ₀ + ½ δ₁`, the tree conditioned to have `m + 2` vertices is a path, so
its root has one child with probability `1`, whereas `ν {1} = ½`. -/
example (m : ℕ) : (bernoulliMeasure (1 : ℕ) 0 half).sizeConditionedLaw (1 + (m + 1))
    (Set.range (edge.graft [1])) = 1 := by
  have hν (k : ℕ) (hk : 2 ≤ k) : bernoulliMeasure (1 : ℕ) 0 half {k} = 0 := by
    have h0 : 0 ≠ k := by omega
    have h1 : 1 ≠ k := by omega
    simp [bernoulliMeasure_def, h0, h1]
  have h := sizeConditionedLaw_range_graft_eq_bgwLaw_div (bernoulliMeasure (1 : ℕ) 0 half)
    (t := edge) (x := [1]) (by simp) (m + 1)
  rw [degreesOffSubtree_edge, bgwLaw_vertexCount_of_forall_two_le _ hν (by omega),
    bgwLaw_vertexCount_of_forall_two_le _ hν (by simp)] at h
  refine h.trans ?_
  have h0 : bernoulliMeasure (1 : ℕ) 0 half {0} = 2⁻¹ := by simp
  have h1 : bernoulliMeasure (1 : ℕ) 0 half {1} = 2⁻¹ := by simp
  simp only [h0, h1, List.map_cons, List.map_nil, List.prod_singleton, List.length_singleton,
    Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  rw [← pow_succ', ← pow_succ']
  exact ENNReal.div_self (by simp) (by simp)

/-- For the offspring law `δ₁`, no finite tree has positive probability, so the root of the
conditioned tree has one child with probability `0`, whereas `ν {1} = 1`. -/
example (n : ℕ) : (dirac 1).offspringMean = 1 ∧
    (dirac 1).sizeConditionedLaw n (Set.range (edge.graft [1])) = 0 := by
  refine ⟨by simp, ?_⟩
  rw [sizeConditionedLaw_def, (simplyGeneratedLaw_eq_zero_iff _ n).2
    (.inl (partitionFunction_eq_zero_of_apply_zero_eq_zero (by simp) n)), _root_.zero_apply]

/-! ### Addresses that are not vertices -/

-- At the address `[3]`, which is not a vertex of the cherry, the only graft of the cherry is the
-- cherry itself. It does not have `3 + 1` vertices, but the formula would give the value `1 / 5`.
example : simplyGeneratedLaw (fun _ ↦ 1) ((cherry.degreesOffSubtree [3]).length + 1)
      (Set.range (cherry.graft [3])) = 0 ∧
    ((cherry.degreesOffSubtree [3]).map fun _ ↦ (1 : ℝ≥0∞)).prod *
      partitionFunction (fun _ ↦ 1) 1 /
        partitionFunction (fun _ ↦ 1) ((cherry.degreesOffSubtree [3]).length + 1) = 5⁻¹ := by
  have hx : [3] ∉ cherry.vertices := by simp
  rw [range_graft_of_notMem hx, degreesOffSubtree_of_notMem hx, partitionFunction_one le_rfl,
    partitionFunction_one (by simp)]
  simp [catalan_three]

end TauCeti.Examples.SpatialMarkov
