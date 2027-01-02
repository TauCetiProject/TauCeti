/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Tree.SphericallySymmetric
public import TauCeti.Combinatorics.Tree.Comb

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Worked examples: biased random walks on trees

Lyons's theorem decides the `λ`-biased random walk on a tree `T` for `λ ≠ br T`. At the critical
value `λ = br T` both behaviours occur, here on two trees of branching number `2` at `λ = 2`.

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

/-- The binary tree has branching number `2`, and its `2`-biased walk is recurrent. -/
example [MeasurableSpace {u : List ℕ // (prune fun _ ↦ 2).IsVertex u}]
    [DiscreteMeasurableSpace {u : List ℕ // (prune fun _ ↦ 2).IsVertex u}]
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

/-- The tree `squareDepthTree` is spherically symmetric. -/
theorem isSphericallySymmetric_squareDepthTree : squareDepthTree.IsSphericallySymmetric :=
  isSphericallySymmetric_prune_comp_length fun n ↦ if IsSquare (n + 1) then 4 else 2

/-- The generation `n` of `squareDepthTree` has `2 ^ (n + ⌊√n⌋)` vertices. -/
@[simp]
theorem generationSize_squareDepthTree (n : ℕ) :
    squareDepthTree.generationSize n = 2 ^ (n + n.sqrt) := by
  rw [squareDepthTree_def,
    generationSize_prune_comp_length fun n ↦ if IsSquare (n + 1) then 4 else 2]
  induction n with
  | zero => simp
  | succ n ih =>
    -- The integer square root increases by one at the perfect squares and is constant otherwise.
    have h1 := n.sqrt_le
    have h2 : n < (n.sqrt + 1) * (n.sqrt + 1) := n.lt_succ_sqrt
    have hsqrt : (n + 1).sqrt = n.sqrt + if IsSquare (n + 1) then 1 else 0 := by
      split_ifs with h
      · obtain ⟨r, hr⟩ := h
        rw [hr, Nat.sqrt_eq]
        exact le_antisymm (Nat.mul_self_le_mul_self_iff.1 (by omega))
          (Nat.mul_self_lt_mul_self_iff.1 (by omega))
      · exact (Nat.eq_sqrt.2 ⟨by omega, lt_of_le_of_ne h2 fun h' ↦ h ⟨_, h'⟩⟩).symm
    rw [Finset.prod_range_succ, ih, hsqrt]
    split_ifs <;> ring

/-- The tree `squareDepthTree` is infinite. -/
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

/-- The partial sums up to a perfect square: `∑ 2 ^ (-⌊√n⌋) = 6 - (4 K + 6) / 2 ^ K` over
`n < K ^ 2`, since `⌊√n⌋ = k` for `2 k + 1` values of `n`. -/
private theorem sum_range_two_inv_pow_sqrt (K : ℕ) :
    ∑ n ∈ Finset.range (K * K), (2⁻¹ : ℝ) ^ n.sqrt = 6 - (4 * K + 6) * 2⁻¹ ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show (K + 1) * (K + 1) = K * K + (2 * K + 1) by ring, Finset.sum_range_add, ih,
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Nat.sqrt_add_eq K (by have := Finset.mem_range.1 hj; omega)]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]
    push_cast
    ring

private theorem tsum_two_inv_pow_sqrt_add_one :
    ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1).sqrt = 5 := by
  have h6 : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n.sqrt = 6 := by
    have hlim : Tendsto (fun K : ℕ ↦ 6 - (4 * K + 6) * (2⁻¹ : ℝ) ^ K) atTop (𝓝 6) := by
      have h1 := tendsto_self_mul_const_pow_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      have := ((h1.const_mul 4).add (h2.const_mul 6)).const_sub 6
      simp only [mul_zero, add_zero, sub_zero] at this
      exact this.congr fun K ↦ by ring
    have hsq : Tendsto (fun K : ℕ ↦ K * K) atTop atTop :=
      tendsto_atTop_mono (fun K ↦ Nat.le_mul_self K) tendsto_id
    refine tendsto_nhds_unique ((ENNReal.tendsto_nat_tsum _).comp hsq) ?_
    have h := ENNReal.tendsto_ofReal hlim
    rw [ENNReal.ofReal_ofNat] at h
    refine h.congr fun K ↦ ?_
    rw [← sum_range_two_inv_pow_sqrt, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [tsum_eq_zero_add' CompleteLattice.summable, Nat.sqrt_zero, pow_zero,
    show (6 : ℝ≥0∞) = 1 + 5 by norm_num] at h6
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h6

/-- At the critical value `λ = 2`, the resistance of `squareDepthTree` from the root to infinity is
`5`. -/
theorem resistanceToInfty_biasedNetwork_squareDepthTree :
    (squareDepthTree.biasedNetwork 2).resistanceToInfty ⟨[], isVertex_nil⟩ = 5 := by
  rw [isSphericallySymmetric_squareDepthTree.resistanceToInfty_biasedNetwork
    not_isFinite_squareDepthTree, ← tsum_two_inv_pow_sqrt_add_one]
  refine tsum_congr fun n ↦ ?_
  have h : (2 : ℝ≥0∞) ^ (n + 1) ≠ 0 := by positivity
  rw [generationSize_squareDepthTree, Nat.cast_pow, Nat.cast_ofNat, ENNReal.coe_ofNat,
    pow_add _ (n + 1), div_eq_mul_inv, ENNReal.mul_inv (.inl h) (.inl (by finiteness)), ← mul_assoc,
    ENNReal.mul_inv_cancel h (by finiteness), one_mul, ENNReal.inv_pow]

/-- The tree `squareDepthTree` has branching number `2`, and its `2`-biased walk is transient. -/
example [MeasurableSpace {u : List ℕ // squareDepthTree.IsVertex u}]
    [DiscreteMeasurableSpace {u : List ℕ // squareDepthTree.IsVertex u}]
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
  · rw [lowerGrowth_comb, ← ENNReal.coe_ofNat, ← ENNReal.coe_rpow_of_nonneg _ (by norm_num),
      ENNReal.coe_lt_coe, one_div, NNReal.lt_rpow_inv_iff (by norm_num), ← NNReal.coe_lt_coe]
    norm_num

/-- On the tree with one vertex the walk is recurrent for every `λ > 0`. -/
example [MeasurableSpace {u : List ℕ // (prune fun _ ↦ 0).IsVertex u}]
    [DiscreteMeasurableSpace {u : List ℕ // (prune fun _ ↦ 0).IsVertex u}] {lam : ℝ≥0}
    (hlam : 0 < lam) (x : {u : List ℕ // (prune fun _ ↦ 0).IsVertex u}) :
    ((prune fun _ ↦ 0).biasedNetwork lam).walk.IsRecurrent x :=
  isRecurrent_walk_biasedNetwork_of_branchingNumber_lt (by simpa) x

end TauCeti.LocallyFiniteTree
