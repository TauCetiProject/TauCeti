/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.CayleyTree
import TauCeti.Examples.Combinatorics.Tree.Plane.Graph.Labelling

/-!
# Examples: the uniform rooted labelled tree

Worked cases of the uniformly labelled conditioned tree on three vertices. The rooted trees on
`{0, 1, 2}` are the three cherries, whose root has two children, and the six paths rooted at an
end.

* With Poisson offspring of positive mean, each of the nine rooted trees has probability `1/9`.
* With geometric offspring of parameter `0 < p < 1`, a cherry has probability `1/6` and a path
  rooted at an end `1/12`. So the labelled conditioned tree is not uniform for every offspring law.
* With Poisson offspring of mean `0`, the conditioned law on three vertices is zero, so the
  hypothesis that the mean is not `0` is needed.
* On one vertex the labelled tree is that vertex, and on no vertex the law is zero.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Examples 9.1 and 9.2, pp. 26–27.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability TauCeti.Examples.PlaneTreeLabelling
open scoped ENNReal NNReal Nat

namespace TauCeti.Examples.CayleyTree

/-! ### Poisson offspring -/

-- With Poisson offspring of positive mean each rooted tree has probability `1/9`.
example {c : ℝ≥0} (hc : c ≠ 0) (r : Fin 3) {G : SimpleGraph (Fin 3)} (hG : G.IsTree) :
    ((poissonMeasure c).sizeConditionedLaw 3).bind (PlaneTree.labelledGraphLaw (Fin 3)) {(r, G)} =
      9⁻¹ := by
  have h := bind_labelledGraphLaw_sizeConditionedLaw_poissonMeasure_singleton hc r hG
  rw [Fintype.card_fin] at h
  rw [h]
  norm_num

-- With Poisson offspring of mean `0` the conditioned law on three vertices is zero.
example : ((poissonMeasure 0).sizeConditionedLaw 3).bind (PlaneTree.labelledGraphLaw (Fin 3)) =
    0 := by
  rw [sizeConditionedLaw_poissonMeasure_zero (by norm_num), Measure.bind_zero_left]

/-! ### Geometric offspring -/

/-- With geometric offspring of parameter `0 < p < 1`, the probability of the tree `G` on
`{0, 1, 2}` rooted at `r` is `(∏ v, (k v)!) / 12`, where `k v` is the number of children of `v`. -/
theorem bind_labelledGraphLaw_sizeConditionedLaw_geometricMeasure_fin_three {p : unitInterval}
    (hp : p ≠ 0) (hp' : p ≠ 1) (r : Fin 3) {G : SimpleGraph (Fin 3)} (hG : G.IsTree) :
    ((geometricMeasure p).sizeConditionedLaw 3).bind (PlaneTree.labelledGraphLaw (Fin 3))
      {(r, G)} = ((∏ v, (G.childCount r v)! : ℕ) : ℝ≥0∞) / 12 := by
  have h := bind_labelledGraphLaw_sizeConditionedLaw_geometricMeasure_singleton hp hp' r hG
  rw [Fintype.card_fin] at h
  rw [h]
  norm_num [catalan_two, Nat.factorial]

-- The cherry has probability `1/6`.
example {p : unitInterval} (hp : p ≠ 0) (hp' : p ≠ 1) :
    ((geometricMeasure p).sizeConditionedLaw 3).bind (PlaneTree.labelledGraphLaw (Fin 3))
      {(0, parentGraph 0 cherryParent)} = 6⁻¹ := by
  rw [bind_labelledGraphLaw_sizeConditionedLaw_geometricMeasure_fin_three hp hp' _
    isArborescence_cherryParent.isTree_parentGraph, prod_factorial_childCount_cherry]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num

-- The path rooted at an end has probability `1/12`.
example {p : unitInterval} (hp : p ≠ 0) (hp' : p ≠ 1) :
    ((geometricMeasure p).sizeConditionedLaw 3).bind (PlaneTree.labelledGraphLaw (Fin 3))
      {(0, parentGraph 0 pathParent)} = 12⁻¹ := by
  rw [bind_labelledGraphLaw_sizeConditionedLaw_geometricMeasure_fin_three hp hp' _
    isArborescence_pathParent.isTree_parentGraph, prod_factorial_childCount_path, Nat.cast_one,
    one_div]

/-! ### One vertex and no vertex -/

-- On one vertex the labelled tree is that vertex.
example {c : ℝ≥0} (hc : c ≠ 0) :
    ((poissonMeasure c).sizeConditionedLaw 1).bind (PlaneTree.labelledGraphLaw (Fin 1)) {(0, ⊥)} =
      1 := by
  have h := bind_labelledGraphLaw_sizeConditionedLaw_poissonMeasure_singleton hc (0 : Fin 1)
    (G := ⊥) .of_subsingleton
  simpa using h

-- On an empty vertex set the law is zero, as there is no tree without a vertex.
example (ν : Measure ℕ) :
    (ν.sizeConditionedLaw 0).bind (PlaneTree.labelledGraphLaw (Fin 0)) = 0 := by
  rw [Measure.sizeConditionedLaw_zero, Measure.bind_zero_left]

end TauCeti.Examples.CayleyTree
