/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Tree.SphericallySymmetric
public import TauCeti.Combinatorics.Tree.Comb
public import TauCeti.MeasureTheory.MeasurableSpace.List

import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecificLimits.NatSqrt
import TauCeti.Data.Nat.Interval

/-!
# Worked examples: biased random walks on trees

For `0 < λ`, Lyons's theorem decides the `λ`-biased random walk on a tree `T` unless `λ = br T`. At
this critical value both behaviours occur, here on two trees of branching number `2` at `λ = 2`.

* On the binary tree the walk is recurrent.
* On the tree `squareDepthTree`, in which a vertex of depth `n` has four children if `n + 1` is a
  perfect square and two otherwise, the walk is transient. The generation `n` has
  `2 ^ (n + ⌊√n⌋)` vertices, and the resistance from the root to infinity is `5`.

Away from the critical value:

* On the binary tree the resistance from the root to infinity is `3` at `λ = 3 / 2` and `1` at
  `λ = 1`, and the walk is recurrent at `λ = 3`.
* On the ray, whose branching number is `1`, the resistance from the root to infinity is `1` at
  `λ = 1 / 2`.
* On the comb the walk is recurrent at `λ = 6 / 5`, although the generations grow at the rate
  `√2 > 6 / 5`.
* On the tree with one vertex the walk is recurrent for every `λ > 0`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 3.5 and Exercise 3.5.
-/

public section

open Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.LocallyFiniteTree

/-! ### The critical value: a recurrent walk -/

/-- **A recurrent walk at the critical value**: the binary tree has branching number `2`, and its
`2`-biased walk is recurrent. -/
theorem branchingNumber_eq_and_isRecurrent_walk_biasedNetwork_prune_two
    (x : {u : List ℕ // (prune fun _ ↦ 2).IsVertex u}) :
    (prune fun _ ↦ 2).branchingNumber = 2 ∧
      ((prune fun _ ↦ 2).biasedNetwork 2).walk.IsRecurrent x := by
  refine ⟨by simp, not_not.1 fun h ↦ ?_⟩
  simpa using
    (isTransient_walk_biasedNetwork_prune_const_iff two_pos x).1 (Kernel.isTransient_iff.2 h)

/-! ### The critical value: a transient walk -/

/-- The tree in which a vertex of depth `n` has four children if `n + 1` is a perfect square, and
two children otherwise. -/
def squareDepthTree : LocallyFiniteTree :=
  prune fun u ↦ if IsSquare (u.length + 1) then 4 else 2

/-- Unfolding `TauCeti.LocallyFiniteTree.squareDepthTree`. -/
theorem squareDepthTree_def :
    squareDepthTree = prune fun u ↦ if IsSquare (u.length + 1) then 4 else 2 := (rfl)

/-- A vertex `u` of `squareDepthTree` has four children if its depth plus one is a perfect square,
and two children otherwise. -/
@[simp]
theorem val_squareDepthTree {u : List ℕ} (hu : squareDepthTree.IsVertex u) :
    squareDepthTree.val u = if IsSquare (u.length + 1) then 4 else 2 := by
  rw [squareDepthTree_def] at hu ⊢
  rw [val_prune_apply, ite_eq_left (isVertex_prune.1 hu)]

/-- The root of `squareDepthTree` has four children. -/
@[simp]
theorem rootDegree_squareDepthTree : squareDepthTree.rootDegree = 4 := by
  simp [squareDepthTree_def]

/-- The tree `squareDepthTree` is spherically symmetric. -/
@[simp]
theorem isSphericallySymmetric_squareDepthTree : squareDepthTree.IsSphericallySymmetric :=
  isSphericallySymmetric_prune_comp_length fun n ↦ if IsSquare (n + 1) then 4 else 2

/-- The generation `n` of `squareDepthTree` has `2 ^ (n + ⌊√n⌋)` vertices. -/
@[simp]
theorem generationSize_squareDepthTree (n : ℕ) :
    squareDepthTree.generationSize n = 2 ^ (n + n.sqrt) := by
  rw [squareDepthTree_def,
    generationSize_prune_comp_length fun n ↦ if IsSquare (n + 1) then 4 else 2]
  -- There are `⌊√n⌋` perfect squares in `[1, n]`, and each contributes one more factor `2`.
  rw [← Finset.prod_Icc_one_eq_prod_range (fun i ↦ if IsSquare i then 4 else 2) n, pow_add,
    Finset.prod_congr rfl fun i _ ↦
      show (if IsSquare i then 4 else 2) = 2 * if IsSquare i then 2 else 1 by split_ifs <;> rfl,
    Finset.prod_mul_distrib, ← Finset.prod_filter]
  simp [Nat.card_Icc_filter_isSquare]

/-- The tree `squareDepthTree` is infinite. -/
@[simp]
theorem not_isFinite_squareDepthTree : ¬squareDepthTree.IsFinite := by
  simp [isFinite_iff_exists_generationSize_eq_zero]

/-- The tree `squareDepthTree` has branching number `2`. -/
@[simp]
theorem branchingNumber_squareDepthTree : squareDepthTree.branchingNumber = 2 := by
  rw [isSphericallySymmetric_squareDepthTree.branchingNumber_eq_lowerGrowth, lowerGrowth_def]
  -- The exponent of `2` is `(n + ⌊√n⌋) / n`.
  have hexp : Tendsto (fun n : ℕ ↦ ((n + n.sqrt : ℕ) : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have h1 : Tendsto (fun n : ℕ ↦ (n.sqrt : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) h0
      calc (n.sqrt : ℝ) * (n : ℝ)⁻¹ ≤ √(n : ℝ) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right Real.nat_sqrt_le_real_sqrt (by positivity)
        _ = (√(n : ℝ))⁻¹ := by rw [← div_eq_mul_inv, Real.sqrt_div_self]
    refine (by simpa using h1.const_add 1 : Tendsto _ _ (𝓝 (1 : ℝ))).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    push_cast
    field_simp
  have hcont := ENNReal.continuous_const_rpow 2 two_ne_zero ENNReal.ofNat_ne_top
  rw [← ENNReal.rpow_one 2]
  refine (((hcont.tendsto _).comp hexp).congr fun n ↦ ?_).liminf_eq
  rw [Function.comp_apply, ENNReal.rpow_mul, ENNReal.rpow_natCast, generationSize_squareDepthTree,
    Nat.cast_pow, Nat.cast_ofNat]

/-- At the critical value `λ = 2`, the resistance of `squareDepthTree` from the root to infinity is
`5`. -/
@[simp]
theorem resistanceToInfty_biasedNetwork_squareDepthTree :
    (squareDepthTree.biasedNetwork 2).resistanceToInfty ⟨[], isVertex_nil⟩ = 5 := by
  rw [isSphericallySymmetric_squareDepthTree.resistanceToInfty_biasedNetwork
    not_isFinite_squareDepthTree]
  have hterm (n : ℕ) : ((2 : ℝ≥0) : ℝ≥0∞) ^ (n + 1) / squareDepthTree.generationSize (n + 1) =
      2⁻¹ ^ (n + 1).sqrt := by
    simpa [pow_add _ (n + 1), ENNReal.inv_pow] using
      ENNReal.mul_div_mul_left 1 (2 ^ (n + 1).sqrt) (c := 2 ^ (n + 1)) (by simp) (by finiteness)
  -- The series over all `n ≥ 0` has the sum `(1 + 1 / 2) / (1 - 1 / 2) ^ 2 = 1 + 5`.
  have h := ENNReal.tsum_pow_natSqrt 2⁻¹
  rw [tsum_eq_zero_add' CompleteLattice.summable, Nat.sqrt_zero, pow_zero,
    ENNReal.one_sub_inv_two] at h
  have h6 : (1 + 2⁻¹ : ℝ≥0∞) / 2⁻¹ ^ 2 = 1 + 5 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by simp) (by simp)) (by finiteness),
      ENNReal.toReal_div, ENNReal.toReal_add] <;> norm_num
  rw [tsum_congr hterm]
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (h.trans h6)

/-- **A transient walk at the critical value**: the tree `squareDepthTree` has branching number `2`,
and its `2`-biased walk is transient. -/
theorem branchingNumber_eq_and_isTransient_walk_biasedNetwork_squareDepthTree
    (x : {u : List ℕ // squareDepthTree.IsVertex u}) :
    squareDepthTree.branchingNumber = 2 ∧ (squareDepthTree.biasedNetwork 2).walk.IsTransient x := by
  refine ⟨by simp, (isTransient_walk_biasedNetwork_iff_resistanceToInfty_lt_top two_pos
    not_isFinite_squareDepthTree x).2 ?_⟩
  rw [resistanceToInfty_biasedNetwork_squareDepthTree]
  finiteness

/-! ### Away from the critical value -/

/-- The `3 / 2`-biased network of the binary tree has resistance `3`. -/
example : ((prune fun _ ↦ 2).biasedNetwork (3 / 2)).resistanceToInfty ⟨[], isVertex_nil⟩ = 3 := by
  rw [resistanceToInfty_biasedNetwork_prune_const two_ne_zero]
  have h : (2 : ℝ≥0) - 3 / 2 = 1 / 2 := by
    rw [tsub_eq_iff_eq_add_of_le] <;> norm_num
    rw [div_le_iff₀] <;> norm_num
  rw [Nat.cast_ofNat, ← ENNReal.coe_ofNat (n := 2), ← ENNReal.coe_sub, h, ← ENNReal.coe_div] <;>
    norm_num

/-- The binary tree with unit conductances has resistance `1`. -/
example : ((prune fun _ ↦ 2).biasedNetwork 1).resistanceToInfty ⟨[], isVertex_nil⟩ = 1 := by
  rw [resistanceToInfty_biasedNetwork_prune_const two_ne_zero]
  have h : (2 : ℝ≥0∞) - 1 = 1 :=
    ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top one_add_one_eq_two.symm
  simp [h]

/-- The `3`-biased walk on the binary tree is recurrent. -/
example [MeasurableSpace {u : List ℕ // (prune fun _ ↦ 2).IsVertex u}]
    [DiscreteMeasurableSpace {u : List ℕ // (prune fun _ ↦ 2).IsVertex u}]
    (x : {u : List ℕ // (prune fun _ ↦ 2).IsVertex u}) :
    ((prune fun _ ↦ 2).biasedNetwork 3).walk.IsRecurrent x :=
  isRecurrent_walk_biasedNetwork_of_branchingNumber_lt (by simp; norm_num) x

/-- The `1 / 2`-biased network of the ray has resistance `1`. -/
example : ((prune fun _ ↦ 1).biasedNetwork (1 / 2)).resistanceToInfty ⟨[], isVertex_nil⟩ = 1 := by
  rw [resistanceToInfty_biasedNetwork_prune_const one_ne_zero]
  simp [ENNReal.div_self]

/-- The `6 / 5`-biased walk on the comb is recurrent, although the comb grows at the rate
`√2 > 6 / 5`. -/
example [MeasurableSpace {u : List ℕ // comb.IsVertex u}]
    [DiscreteMeasurableSpace {u : List ℕ // comb.IsVertex u}]
    (x : {u : List ℕ // comb.IsVertex u}) :
    (comb.biasedNetwork (6 / 5)).walk.IsRecurrent x ∧
      ((6 / 5 : ℝ≥0) : ℝ≥0∞) < comb.lowerGrowth := by
  refine ⟨isRecurrent_walk_biasedNetwork_of_branchingNumber_lt ?_ x, ?_⟩
  · rw [branchingNumber_comb, ENNReal.one_lt_coe_iff, lt_div_iff₀] <;> norm_num
  · rw [lowerGrowth_comb, one_div, ENNReal.lt_rpow_inv_iff two_pos, ENNReal.rpow_two]
    norm_cast
    rw [← NNReal.coe_lt_coe]
    norm_num

/-- On the tree with one vertex the walk is recurrent for every `λ > 0`. -/
example [MeasurableSpace {u : List ℕ // (prune fun _ ↦ 0).IsVertex u}]
    [DiscreteMeasurableSpace {u : List ℕ // (prune fun _ ↦ 0).IsVertex u}] {lam : ℝ≥0}
    (hlam : 0 < lam) (x : {u : List ℕ // (prune fun _ ↦ 0).IsVertex u}) :
    ((prune fun _ ↦ 0).biasedNetwork lam).walk.IsRecurrent x :=
  isRecurrent_walk_biasedNetwork_of_branchingNumber_lt (by simpa) x

end TauCeti.LocallyFiniteTree
