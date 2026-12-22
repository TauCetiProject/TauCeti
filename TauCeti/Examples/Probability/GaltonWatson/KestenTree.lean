/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Distributions.Poisson.SizeBias
public import TauCeti.Probability.GaltonWatson.KestenTree
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Examples: Kesten's tree

Worked values for the law `MeasureTheory.Measure.kestenLaw ν` of Kesten's tree.

* One child per vertex, `ν = δ₁`: Kesten's tree is the ray, like the BGW tree.
* Degenerate means: `kestenLaw ν` is zero for `ν = δ₀`, and for every `ν` of infinite mean.
* Critical binary branching, `ν = ½ δ₀ + ½ δ₂`: the truncation at height `1` is the cherry almost
  surely, twice its probability for the BGW tree, and it is never the one-vertex tree.
* The supercritical law `ν = ½ δ₁ + ½ δ₂`, of mean `3/2`: the root has one child with probability
  `1/3`, and not `1/2` as in the BGW tree. This tree never dies out, so conditioning it to survive
  does not give Kesten's tree.
* Poisson offspring of mean `r > 0`: the root has one plus a Poisson number of children.
* Geometric offspring with parameter `p ∈ (0, 1)`: the numbers of children of a spine vertex to the
  left and to the right of the spine are independent and geometric with parameter `p`. For the
  critical parameter `p = ½` this is Janson's Example 9.1.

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

/-! ### Binary branching -/

section Binary

/-- The mean of a fair mixture of two point masses. -/
private theorem offspringMean_half_dirac (a b : ℕ) :
    offspringMean ((2 : ℝ≥0∞)⁻¹ • dirac a + (2 : ℝ≥0∞)⁻¹ • dirac b) = 2⁻¹ * a + 2⁻¹ * b := by
  simp [offspringMean_def, lintegral_add_measure, lintegral_smul_measure]

-- With offspring law `½ δ₀ + ½ δ₂`, the truncation of Kesten's tree at height `1` is the cherry
-- `node [leaf, leaf]` almost surely: size biasing doubles its probability `½` for the BGW tree.
example :
    kestenLaw ((2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 2)
      {T : LocallyFiniteTree | T.truncate 1 = node () [node () [], node () []]} = 1 := by
  have := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul ENNReal.inv_two_add_inv_two
    (dirac 0) (dirac 2)
  have hm := offspringMean_half_dirac 0 2
  norm_num [ENNReal.inv_mul_cancel] at hm
  rw [kestenLaw_truncate (by simp [hm]) (by simp [hm]), bgwLaw_truncate _ (by simp), hm]
  norm_num [ENNReal.mul_inv_cancel]

-- The one-vertex tree has no vertex at depth `1`, so it is never the truncation at height `1`.
example :
    kestenLaw ((2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 2)
      {T : LocallyFiniteTree | T.truncate 1 = leaf ()} = 0 := by
  have := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul ENNReal.inv_two_add_inv_two
    (dirac 0) (dirac 2)
  have hm := offspringMean_half_dirac 0 2
  norm_num [ENNReal.inv_mul_cancel] at hm
  rw [kestenLaw_truncate (by simp [hm]) (by simp [hm]),
    generationSize_eq_zero_of_height_lt (by simp)]
  simp

-- With offspring law `½ δ₁ + ½ δ₂`, of mean `3/2`, the root of Kesten's tree has one child with
-- probability `1 · ½ / (3/2) = 1/3`.
example :
    (kestenLaw ((2 : ℝ≥0∞)⁻¹ • dirac 1 + (2 : ℝ≥0∞)⁻¹ • dirac 2)).map LocallyFiniteTree.rootDegree
      {1} = 3⁻¹ := by
  have := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul ENNReal.inv_two_add_inv_two
    (dirac 1) (dirac 2)
  rw [map_rootDegree_kestenLaw, ← map_fst_spineStepLaw, map_fst_spineStepLaw_singleton,
    offspringMean_half_dirac]
  have h : (2 : ℝ≥0∞)⁻¹ * (1 : ℕ) + 2⁻¹ * (2 : ℕ) = 2⁻¹ * 3 := by
    rw [← mul_add]
    norm_num
  rw [h]
  simp [ENNReal.div_eq_inv_mul, ENNReal.mul_inv, mul_right_comm, ENNReal.mul_inv_cancel]

end Binary

/-! ### Poisson and geometric offspring -/

-- With Poisson offspring of mean `r > 0`, the root has one plus a Poisson number of children.
example {r : ℝ≥0} (hr : r ≠ 0) :
    (kestenLaw (poissonMeasure r)).map LocallyFiniteTree.rootDegree =
      (poissonMeasure r).map Nat.succ := by
  rw [map_rootDegree_kestenLaw, TauCeti.Probability.weighted_poissonMeasure, ite_eq_right hr]

/-- With geometric offspring of parameter `p ∈ (0, 1)`, a spine step `(k, j)` leaves `j - 1`
children to the left of the spine and `k - j` to its right, and these two numbers are independent
and geometric with parameter `p`. For `p = 0` and `p = 1` the offspring law is `δ₀`, and there is
no spine step. -/
theorem map_left_right_spineStepLaw_geometricMeasure {p : unitInterval} (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) :
    (spineStepLaw (geometricMeasure p)).map (fun q ↦ (q.2 - 1, q.1 - q.2)) =
      (geometricMeasure p).prod (geometricMeasure p) := by
  have hpos : 0 < (p : ℝ) := unitInterval.pos_iff_ne_zero.2 hp0
  have hlt : 0 < 1 - (p : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hp1)
  have hm : offspringMean (geometricMeasure p) = ENNReal.ofReal ((1 - (p : ℝ)) / p) := by
    rw [offspringMean_def, TauCeti.Probability.lintegral_cast_geometricMeasure]
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  have hpre : (fun q : ℕ × ℕ ↦ (q.2 - 1, q.1 - q.2)) ⁻¹' {(a, b)}
      =ᵐ[spineStepLaw (geometricMeasure p)] ({(a + b + 1, a + 1)} : Set (ℕ × ℕ)) := by
    filter_upwards [ae_spineStepLaw (geometricMeasure p)] with q hq
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
    omega
  have hleft : (spineStepLaw (geometricMeasure p)).map (fun q ↦ (q.2 - 1, q.1 - q.2)) {(a, b)} =
      geometricMeasure p {a + b + 1} / offspringMean (geometricMeasure p) := by
    rw [map_apply (measurable_of_countable _) (measurableSet_singleton _), measure_congr hpre,
      spineStepLaw_singleton, ite_eq_left (by omega)]
  have hright : (geometricMeasure p).prod (geometricMeasure p) {(a, b)} =
      geometricMeasure p {a} * geometricMeasure p {b} := by
    rw [← Set.singleton_prod_singleton, prod_prod]
  rw [hleft, hright, hm]
  simp only [geometricMeasure_singleton hp0]
  rw [← ENNReal.ofReal_div_of_pos (div_pos hlt hpos),
    ← ENNReal.ofReal_mul (geometricMeasure_nonneg p a)]
  congr 1
  field_simp
  ring

-- At the critical parameter `½`, the numbers of children to the left and to the right of the spine
-- are independent and geometric with parameter `½`.
example {p : unitInterval} (hp : (p : ℝ) = 1 / 2) :
    (spineStepLaw (geometricMeasure p)).map (fun q ↦ (q.2 - 1, q.1 - q.2)) =
      (geometricMeasure p).prod (geometricMeasure p) :=
  map_left_right_spineStepLaw_geometricMeasure (by rintro rfl; norm_num at hp)
    (by rintro rfl; norm_num at hp)

end TauCeti.Examples.KestenTree
