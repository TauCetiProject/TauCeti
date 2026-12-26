/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.PlaneTree
public import TauCeti.Probability.GaltonWatson.ConditionedTree
import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.RandomWalk.Endpoints

/-!
# Examples: the simple random walk and the contours of plane trees

* For geometric offspring of any parameter `0 < p < 1`, the contour function of the
  Bienaymé–Galton–Watson tree conditioned to have `n + 1` vertices has the law of the interpolation
  of the simple random walk conditioned to be at `-1` for the first time at time `2 * n + 1`.
* For `n = 2` there are two trees, with contours `0, 1, 2, 1, 0` and `0, 1, 0, 1, 0`, and the
  conditioned walk is at `2` at time `2` with probability `1 / 2`.
* It is not enough to condition the walk to be at `-1` at time `2 * n + 1`: for `n = 1` its first
  step is then `-1` with positive probability, while a contour is nonnegative: the walk is at `-1`
  at both times `1` and `3` with probability `1 / 4`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability TauCeti.PlaneTree
open scoped unitInterval

namespace TauCeti.Examples.RandomWalkPlaneTree

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- The contour function of the tree with geometric offspring conditioned to have `n + 1` vertices.
Its law does not depend on the parameter `p`. -/
example (h : IsSimpleRandomWalk P ξ) {p : I} (hp : p ≠ 0) (hp' : p ≠ 1) (n : ℕ) :
    HasLaw (fun ω ↦ interpolate (2 * n) fun k ↦ ((partialSum ξ k ω : ℤ) : ℝ))
      (((geometricMeasure p).sizeConditionedLaw (n + 1)).map PlaneTree.contourFunction)
      (P[|{ω | (∀ j < 2 * n + 1, 0 ≤ partialSum ξ j ω) ∧ partialSum ξ (2 * n + 1) ω = -1}]) := by
  rw [sizeConditionedLaw_geometric_eq_uniformOn hp hp']
  exact h.hasLaw_interpolate_partialSum_cond_firstPassage n

/-- Given that the walk is at `-1` for the first time at time `5`, it is at `2` at time `2` with
probability `1 / 2`: of the two trees with three vertices, the path and the cherry, only the path
has a vertex at height `2`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P[|{ω | (∀ j < 5, 0 ≤ partialSum ξ j ω) ∧ partialSum ξ 5 ω = -1}]
      {ω | partialSum ξ 2 ω = 2} = 1 / 2 := by
  classical
  set path : PlaneTree Unit := node () [node () [leaf ()]] with hpath
  set cherry : PlaneTree Unit := node () [leaf (), leaf ()] with hcherry
  have hne : path ≠ cherry := by simp [hpath, hcherry]
  have htrees : {t : PlaneTree Unit | t.size = 3} =
      ↑({path, cherry} : Finset (PlaneTree Unit)) := by
    have hcard : {t : PlaneTree Unit | t.size = 3}.ncard = 2 :=
      (Nat.card_coe_set_eq _).symm.trans
        ((PlaneTree.card_planeTree_size (by norm_num)).trans catalan_two)
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_of_ncard_ne_zero (by omega))).symm
    · simp [Set.insert_subset_iff, hpath, hcherry]
    · rw [hcard, Set.ncard_coe_finset, Finset.card_pair hne]
  have hlaw := (h.hasLaw_partialSum_cond_firstPassage 2).measure_eq
    (p := fun f ↦ f 2 = 2) .of_discrete
  rw [Measure.map_apply .of_discrete .of_discrete, htrees] at hlaw
  refine hlaw.trans ?_
  rw [Finset.uniformOn_coe_finset_eq_uniformOfFinset {path, cherry}, Measure.uniformOfFinset_apply,
    Finset.card_pair hne]
  simp [Finset.filter_insert, Finset.filter_singleton, hpath, hcherry]

/-- The walk is at `-1` at both times `1` and `3` with probability `1 / 4`. So conditioning only on
the position `-1` at time `3` does not give a contour, which is nonnegative. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | partialSum ξ 1 ω = -1 ∧ partialSum ξ 3 ω = -1} = 1 / 4 := by
  have hsteps := h.measure_steps_mem_eq_card 3 {v | v 0 = -1 ∧ v 0 + v 1 + v 2 = -1}
  have hcard : (Finset.univ.filter fun ε : Fin 3 → ℤˣ ↦
      (fun i ↦ (ε i : ℤ)) ∈ {v : Fin 3 → ℤ | v 0 = -1 ∧ v 0 + v 1 + v 2 = -1}).card = 2 := by
    decide
  rw [hcard] at hsteps
  simp only [partialSum_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  refine hsteps.trans ?_
  rw [ENNReal.div_eq_div_iff] <;> norm_num

end TauCeti.Examples.RandomWalkPlaneTree
