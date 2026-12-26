/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Labelling
public import TauCeti.Probability.GaltonWatson.ConditionedTree

/-!
# The uniform rooted labelled tree as a conditioned Poisson tree

Take the Bienaymé–Galton–Watson tree with Poisson offspring of any positive mean, conditioned to
have `n` vertices. Label its vertices uniformly at random by a set `V` with `n` elements, and forget
the order of the children. The result is a uniform rooted tree on the vertex set `V`: each of the
`n ^ (n - 1)` pairs of a root and a tree on `V` has the same probability (Janson, Example 9.2).
Indeed, a rooted tree in which `v` has `k v` children comes from `∏ v, (k v)!` labelled plane trees,
and this number cancels the Poisson weights `∏ v, 1 / (k v)!`.

Other offspring laws give other laws on rooted labelled trees. With geometric offspring, where the
conditioned plane tree is uniform, the probability of a rooted tree is proportional to
`∏ v, (k v)!`.

## Main results

* `TauCeti.Probability.bind_labelledGraphLaw_sizeConditionedLaw_poissonMeasure`: the labelled
  conditioned Poisson tree is uniform on the rooted trees on `V`.
* `TauCeti.Probability.bind_labelledGraphLaw_sizeConditionedLaw_poissonMeasure_singleton`: each
  rooted tree on `V` has probability `1 / n ^ (n - 1)`.
* `TauCeti.Probability.bind_labelledGraphLaw_sizeConditionedLaw_geometricMeasure_singleton`: with
  geometric offspring it has probability `(∏ v, (k v)!) / (n! * catalan (n - 1))`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Examples 9.1 and 9.2, pp. 26–27.
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.Combinatorics.PoissonCayley`: an earlier
  Lean formalization for Poisson offspring of mean `1` (theorem
  `conditionedPoissonRootedCayleyLaw_eq_uniformRooted`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace TauCeti.Probability

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **The uniform rooted labelled tree** (Janson, Example 9.2). Label the vertices of the Poisson
tree of mean `c ≠ 0` conditioned to have `|V|` vertices uniformly by `V`, and forget the order of
the children. The result, a pair of a root and a graph, is uniform on the rooted trees on `V`. When
`V` is empty, both sides are the zero measure. -/
theorem bind_labelledGraphLaw_sizeConditionedLaw_poissonMeasure {c : ℝ≥0} (hc : c ≠ 0) :
    ((poissonMeasure c).sizeConditionedLaw (Fintype.card V)).bind (PlaneTree.labelledGraphLaw V) =
      uniformOn {x : V × SimpleGraph V | x.2.IsTree} := by
  rw [sizeConditionedLaw_poissonMeasure hc,
    PlaneTree.bind_labelledGraphLaw_simplyGeneratedLaw_inv_factorial]

/-- Label the vertices of the Poisson tree of mean `c ≠ 0` conditioned to have `n = |V|` vertices
uniformly by `V`, and forget the order of the children. Every rooted tree on `V` is obtained with
probability `1 / n ^ (n - 1)`. -/
theorem bind_labelledGraphLaw_sizeConditionedLaw_poissonMeasure_singleton {c : ℝ≥0} (hc : c ≠ 0)
    (r : V) {G : SimpleGraph V} (hG : G.IsTree) :
    ((poissonMeasure c).sizeConditionedLaw (Fintype.card V)).bind (PlaneTree.labelledGraphLaw V)
      {(r, G)} = ((Fintype.card V : ℝ≥0∞) ^ (Fintype.card V - 1))⁻¹ := by
  rw [sizeConditionedLaw_poissonMeasure hc,
    PlaneTree.bind_labelledGraphLaw_simplyGeneratedLaw_inv_factorial_singleton r hG]

/-- Label the vertices of the geometric tree of parameter `0 < p < 1` conditioned to have `n = |V|`
vertices uniformly by `V`, and forget the order of the children. The result is the tree `G` rooted
at `r` with probability `(∏ v, (k v)!) / (n! * catalan (n - 1))`, where `k v` is the number of
children of `v`. -/
theorem bind_labelledGraphLaw_sizeConditionedLaw_geometricMeasure_singleton {p : unitInterval}
    (hp : p ≠ 0) (hp' : p ≠ 1) (r : V) {G : SimpleGraph V} (hG : G.IsTree) :
    ((geometricMeasure p).sizeConditionedLaw (Fintype.card V)).bind (PlaneTree.labelledGraphLaw V)
      {(r, G)} = ((∏ v, (G.childCount r v)! : ℕ) : ℝ≥0∞) /
        ((Fintype.card V)! * catalan (Fintype.card V - 1)) := by
  have : Nonempty V := ⟨r⟩
  rw [sizeConditionedLaw_geometricMeasure hp hp',
    PlaneTree.bind_labelledGraphLaw_simplyGeneratedLaw_singleton, ite_eq_left hG,
    PlaneTree.partitionFunction_one Fintype.card_pos]
  simp

end TauCeti.Probability
