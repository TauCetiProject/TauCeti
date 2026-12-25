/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Examples.Probability.GaltonWatson.ConditionedTree.Basic
public import TauCeti.Probability.Distributions.Poisson.SizeBias
public import TauCeti.Probability.GaltonWatson.KestenTree.Basic
import TauCeti.Examples.Probability.GaltonWatson.SubtreeIndependence
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.ProductMeasure
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: Kesten's tree

Worked values for the law `MeasureTheory.Measure.kestenLaw ν` of Kesten's tree.

* One child per vertex, `ν = δ₁`: Kesten's tree is the ray, like the BGW tree.
* Two children per vertex, `ν = δ₂`: Kesten's tree is the complete binary tree, which has more than
  one infinite line of descent.
* Degenerate means: `kestenLaw ν` is zero for `ν = δ₀`, and for every `ν` of infinite mean.
* Critical binary branching, `ν = ½ δ₀ + ½ δ₂`, which is `GaltonWatsonConditionedTree.binary`: the
  truncation at height `1` is the cherry almost surely, twice its probability for the BGW tree, and
  it is never the one-vertex tree. The spine leaves the root through its first child and the other
  child is a leaf with probability `¼`.
* The supercritical law `ν = ½ δ₁ + ½ δ₂`, of mean `3/2`: the root has one child with probability
  `1/3`, and not `1/2` as in the BGW tree. This tree never dies out, so conditioning it to survive
  does not give Kesten's tree.
* Poisson offspring of mean `r > 0`: the root has one plus a Poisson number of children, and so do
  all the vertices of the spine, independently.
* Geometric offspring with parameter `p ∈ (0, 1)`: the numbers of children of a spine vertex to the
  left and to the right of the spine are independent and geometric with parameter `p`. For the
  critical parameter `p = ½` this is Janson's Example 9.1. These pairs are independent along the
  spine.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), Example 9.1.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.PlaneTree
open scoped ENNReal NNReal

namespace TauCeti.Examples.KestenTree

/-! ### Deterministic offspring and degenerate means -/

-- With one child per vertex, Kesten's tree and the BGW tree are both the ray.
example :
    kestenLaw (dirac 1) = dirac (prune fun _ ↦ 1) ∧ kestenLaw (dirac 1) = bgwLaw (dirac 1) := by
  simp

-- With no children there is no size-biased law, and `kestenLaw` is zero.
example : kestenLaw (dirac 0) = 0 :=
  kestenLaw_eq_zero_iff.2 (.inl (by simp))

-- With infinite mean `kestenLaw` is zero.
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (h : offspringMean ν = ∞) : kestenLaw ν = 0 :=
  kestenLaw_eq_zero_iff.2 (.inr h)

-- With two children per vertex, of mean `2`, Kesten's tree is the complete binary tree, which has
-- several rays. So the assumption `m ≤ 1` of `ae_existsUnique_isRay_kestenLaw` cannot be dropped.
example : ¬∀ᵐ T ∂kestenLaw (dirac 2), ∃! r, T.IsRay r := by
  rw [kestenLaw_dirac two_ne_zero, ae_dirac_eq, Filter.eventually_pure]
  intro h
  have := LocallyFiniteTree.subsingleton_setOf_isRay_iff_forall_isFinite.1
    (LocallyFiniteTree.subsingleton_setOf_isRay_iff.2 (.inr h)) [1] [2] rfl (by simp)
  simp at this

/-! ### Binary branching -/

section Binary

open GaltonWatsonConditionedTree (binary offspringMean_binary)

/-- With offspring law `½ δ₀ + ½ δ₂`, the truncation of Kesten's tree at height `1` is the cherry
`node [leaf, leaf]` almost surely: size biasing doubles its probability `½` for the BGW tree. -/
theorem kestenLaw_binary_truncate_one :
    kestenLaw binary {T : LocallyFiniteTree | T.truncate 1 = node () [node () [], node () []]} =
      1 := by
  rw [kestenLaw_truncate (by simp [offspringMean_binary]) (by simp [offspringMean_binary]),
    GaltonWatsonSubtreeIndependence.bgwLaw_truncate_one, offspringMean_binary]
  norm_num [ENNReal.mul_inv_cancel]

-- The one-vertex tree has no vertex at depth `1`, so it is never the truncation at height `1`.
example : kestenLaw binary {T : LocallyFiniteTree | T.truncate 1 = leaf ()} = 0 := by
  rw [kestenLaw_truncate (by simp [offspringMean_binary]) (by simp [offspringMean_binary]),
    generationSize_eq_zero_of_height_lt (by simp)]
  simp

-- With offspring law `½ δ₀ + ½ δ₂`, the first step of the spine is `(2, 1)` with probability `½`,
-- and the subtree at the other child of the root is independently a leaf with probability `½`.
example :
    spinalLaw binary {x | x.1 0 = (2, 1) ∧
      LocallyFiniteTree.child (prune (spinalDegrees x.1 x.2)) 2 = (leaf ()).toLocallyFinite} =
      2⁻¹ * 2⁻¹ := by
  have hoff : (Finset.Icc 1 2).erase 1 = {2} := by decide
  have h := spinalLaw_setOf_forall_eq_and_foldl_child_mem (offspringMean_binary ▸ one_ne_zero)
    (offspringMean_binary ▸ ENNReal.one_ne_top) 1 (fun _ ↦ (2, 1))
    fun _ _ ↦ {(leaf ()).toLocallyFinite}
  simpa [hoff, offspringMean_binary, bgwLaw_singleton, spineStepLaw_singleton] using h

end Binary

/-! ### A supercritical law -/

section OneOrTwo

/-- The offspring law `½ δ₁ + ½ δ₂`, a Bernoulli law on `{1, 2}`. -/
noncomputable abbrev oneOrTwo : Measure ℕ := bernoulliMeasure 1 2 unitInterval.half

/-- The mean of `½ δ₁ + ½ δ₂` is `3/2`. -/
theorem offspringMean_oneOrTwo : offspringMean oneOrTwo = 3 / 2 := by
  rw [offspringMean_def, TauCeti.Probability.lintegral_bernoulliMeasure, unitInterval.symm_half,
    unitInterval.toNNReal_half, ← smul_add, ENNReal.div_eq_inv_mul]
  norm_num [ENNReal.smul_def]

/-- With offspring law `½ δ₁ + ½ δ₂`, the root of Kesten's tree has one child with probability
`1 · ½ / (3/2) = 1/3`. -/
theorem map_rootDegree_kestenLaw_oneOrTwo_singleton_one :
    (kestenLaw oneOrTwo).map LocallyFiniteTree.rootDegree {1} = 3⁻¹ := by
  rw [map_rootDegree_kestenLaw, ← map_fst_spineStepLaw, map_fst_spineStepLaw_singleton,
    offspringMean_oneOrTwo]
  simp [ENNReal.div_eq_inv_mul, ENNReal.mul_inv, mul_right_comm, ENNReal.mul_inv_cancel]

end OneOrTwo

/-! ### Poisson and geometric offspring -/

-- With Poisson offspring of mean `r > 0`, the root has one plus a Poisson number of children.
example {r : ℝ≥0} (hr : r ≠ 0) :
    (kestenLaw (poissonMeasure r)).map LocallyFiniteTree.rootDegree =
      (poissonMeasure r).map Nat.succ := by
  rw [map_rootDegree_kestenLaw, TauCeti.Probability.weighted_poissonMeasure, ite_eq_right hr]

-- The numbers of children along the spine are independent, each one plus a Poisson number.
example {r : ℝ≥0} (hr : r ≠ 0) :
    (infinitePi fun _ : ℕ ↦ spineStepLaw (poissonMeasure r)).map (fun s n ↦ (s n).1) =
      infinitePi fun _ : ℕ ↦ (poissonMeasure r).map Nat.succ := by
  have h : (spineStepLaw (poissonMeasure r)).map Prod.fst = (poissonMeasure r).map Nat.succ := by
    rw [map_fst_spineStepLaw, TauCeti.Probability.weighted_poissonMeasure, ite_eq_right hr]
  rw [TauCeti.MeasureTheory.Measure.infinitePi_map_pi' _ fun _ ↦ measurable_fst, h]

-- At the critical parameter `½`, the numbers of children to the left and to the right of the spine
-- are independent and geometric with parameter `½`.
example {p : unitInterval} (hp : (p : ℝ) = 1 / 2) :
    (spineStepLaw (geometricMeasure p)).map (fun q ↦ (q.2 - 1, q.1 - q.2)) =
      (geometricMeasure p).prod (geometricMeasure p) :=
  map_left_right_spineStepLaw_geometricMeasure (by rintro rfl; norm_num at hp)
    (by rintro rfl; norm_num at hp)

-- For every `p ∈ (0, 1)`, the numbers of children on the two sides of the spine at its successive
-- vertices are all independent and geometric with parameter `p`.
example {p : unitInterval} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    (infinitePi fun _ : ℕ ↦ spineStepLaw (geometricMeasure p)).map
        (fun s n ↦ ((s n).2 - 1, (s n).1 - (s n).2)) =
      infinitePi fun _ : ℕ ↦ (geometricMeasure p).prod (geometricMeasure p) := by
  have hf : Measurable fun q : ℕ × ℕ ↦ (q.2 - 1, q.1 - q.2) := measurable_of_countable _
  rw [TauCeti.MeasureTheory.Measure.infinitePi_map_pi' _ fun _ ↦ hf,
    map_left_right_spineStepLaw_geometricMeasure hp0 hp1]

end TauCeti.Examples.KestenTree
