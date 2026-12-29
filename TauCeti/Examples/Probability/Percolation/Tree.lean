/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Comb
public import TauCeti.Probability.Percolation.Tree.Lyons

import TauCeti.Combinatorics.Tree.Growth
import TauCeti.Probability.Percolation.Tree.KAryTree
import TauCeti.Probability.Percolation.Tree.SecondMoment
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Worked examples: percolation on trees

Lyons's theorem on some trees, and the weighted second-moment bound on the binary tree.

* On the ray the root percolates only at `p = 1`, so `p_c = 1`.
* On the binary tree at `p = 2 / 3` the root percolates with probability `3 / 4`.
* The comb has critical probability `1`, the inverse of its branching number, although its
  generations grow exponentially, at the rate `√2`.
* The tree in which every vertex of depth `n` has `n + 1` children has infinite branching number:
  the root percolates at every `p > 0`, and `p_c = 0`.
* A finite tree has branching number `0` and critical probability `1`, so the equality
  `p_c = 1 / br` needs an infinite tree.
* On the binary tree with the uniform flow of strength `1` and `t = 2`, the second-moment bound at
  `p = 7 / 10` is `2 / 7`. With `t p < 1` the bound can exceed `1`, so its hypothesis `1 < t p`
  cannot be dropped.
-/

public section

open Filter unitInterval
open scoped ENNReal NNReal Nat Topology

namespace TauCeti.LocallyFiniteTree

/-! ### The ray and the binary tree -/

/-- On the ray the root does not percolate at any `p < 1`. -/
example {p : I} (hp : p < 1) : (prune fun _ ↦ 1).percolationProb p = 0 :=
  percolationProb_eq_zero_of_mul_branchingNumber_lt_one <| by
    simpa using hp

/-- On the ray the root percolates at `p = 1`. -/
example : (prune fun _ ↦ 1).percolationProb 1 = 1 :=
  percolationProb_one_of_not_isFinite (by simp)

/-- The ray has critical probability `1`. -/
example : (prune fun _ ↦ 1).criticalProb = 1 := by
  simp [criticalProb_prune_const]

/-- On the binary tree at `p = 2 / 3` the root percolates with probability `3 / 4`. -/
example {p : I} (hp : (p : ℝ) = 2 / 3) : (prune fun _ ↦ 2).percolationProb p = 3 / 4 := by
  rw [percolationProb_prune_const,
    Probability.treePercolation_two_real_setOf_supp_infinite (by rw [hp]; norm_num), hp]
  norm_num

/-! ### The comb -/

/-- The comb has critical probability `1`, although its generations grow at the rate `√2`. -/
example : comb.criticalProb = 1 ∧ comb.lowerGrowth = 2 ^ (1 / 2 : ℝ) := by
  have hinf : ¬comb.IsFinite := branchingNumber_eq_zero_iff.not.1 (by simp)
  exact ⟨by simp [criticalProb_eq_toReal_inv_branchingNumber hinf], lowerGrowth_comb⟩

/-! ### A tree with infinite branching number -/

/-- The tree in which every vertex of depth `n` has `n + 1` children has `n !` vertices of depth
`n`. -/
theorem generationSize_prune_length_add_one (n : ℕ) :
    (prune fun u ↦ u.length + 1).generationSize n = n ! := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := isSphericallySymmetric_prune_comp_length (· + 1)
    have hne : (prune fun u ↦ u.length + 1).generationSize n ≠ 0 := ih ▸ n.factorial_ne_zero
    rw [Ne, generationSize_eq_zero_iff] at hne
    push Not at hne
    obtain ⟨x, hx, rfl⟩ := hne
    rw [hs.generationSize_succ_eq_mul hx, ih, val_prune_apply, ite_eq_left (isVertex_prune.1 hx),
      Nat.factorial_succ, mul_comm]

/-- The tree in which every vertex of depth `n` has `n + 1` children has infinite branching
number. -/
theorem branchingNumber_prune_length_add_one :
    (prune fun u ↦ u.length + 1).branchingNumber = ⊤ := by
  rw [(isSphericallySymmetric_prune_comp_length (· + 1)).branchingNumber_eq_lowerGrowth,
    lowerGrowth_def]
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ le_liminf_of_le (by isBoundedDefault) ?_
  -- `M ^ n ≤ n !` for large `n`
  have hM := (FloorSemiring.tendsto_pow_div_factorial_atTop (M : ℝ)).eventually
    (gt_mem_nhds one_pos)
  filter_upwards [hM, eventually_gt_atTop 0] with n hn hn0
  rw [div_lt_one (by positivity)] at hn
  rw [generationSize_prune_length_add_one, ENNReal.le_rpow_inv_iff (by positivity),
    ENNReal.rpow_natCast]
  exact_mod_cast hn.le

/-- On the tree in which every vertex of depth `n` has `n + 1` children, the root percolates with
positive probability at every `p > 0`. -/
example {p : I} (hp : 0 < p) : 0 < (prune fun u ↦ u.length + 1).percolationProb p := by
  refine percolationProb_pos_of_one_lt_mul_branchingNumber ?_
  rw [branchingNumber_prune_length_add_one, ENNReal.mul_top (by simpa using hp)]
  exact ENNReal.one_lt_top

/-- The tree in which every vertex of depth `n` has `n + 1` children has critical probability
`0`. -/
example : (prune fun u ↦ u.length + 1).criticalProb = 0 := by
  have hinf : ¬(prune fun u ↦ u.length + 1).IsFinite :=
    branchingNumber_eq_zero_iff.not.1 (by simp [branchingNumber_prune_length_add_one])
  simp [criticalProb_eq_toReal_inv_branchingNumber hinf, branchingNumber_prune_length_add_one]

/-! ### Finite trees -/

/-- For the finite tree with a single vertex, the critical probability is `1` and the inverse of
the branching number is `∞`. -/
example : (prune fun _ ↦ 0).criticalProb = 1 ∧ (prune fun _ ↦ 0).branchingNumber⁻¹ = ⊤ :=
  ⟨criticalProb_eq_one_of_isFinite (by simp), by simp⟩

/-! ### The second-moment bound on the binary tree -/

/-- The uniform flow of strength `c` on the binary tree. -/
private theorem isFlow_binary (c : ℝ≥0) :
    (prune fun _ ↦ 2).IsFlow fun x ↦ c / 2 ^ x.length := by
  simpa using (isSphericallySymmetric_prune_const 2).isFlow_div_generationSize (by simp) c

private theorem strength_binary (c : ℝ≥0) :
    (prune fun _ ↦ 2).strength (fun x ↦ c / 2 ^ x.length) = c := by
  simp [strength_eq, mul_div_cancel₀]

/-- With the uniform flow of strength `1` and `t = 2`, the second-moment bound shows that on the
binary tree at `p = 7 / 10` the root percolates with probability at least `2 / 7`. -/
example {p : I} (hp : (p : ℝ) = 7 / 10) : 2 / 7 ≤ (prune fun _ ↦ 2).percolationProb p := by
  have h := (isFlow_binary 1).le_percolationProb (p := p) (t := 2) (by rw [hp]; norm_num)
    fun x _ _ ↦ by simp
  rw [strength_binary, hp] at h
  norm_num at h
  exact h

/-- The hypothesis `1 < t p` of the second-moment bound cannot be dropped. For `t = 1 / 10` and
`p = 1 / 2` the uniform flow of strength `20` on the binary tree is bounded by `(t ^ |x|)⁻¹`, but
the bound would be `19 / 18 > 1`. -/
example {p : I} (hp : (p : ℝ) = 1 / 2) : ∃ θ : List ℕ → ℝ≥0, (prune fun _ ↦ 2).IsFlow θ ∧
    (∀ x, (prune fun _ ↦ 2).IsVertex x → x ≠ [] → (θ x : ℝ) ≤ (((1 : ℝ) / 10) ^ x.length)⁻¹) ∧
    (prune fun _ ↦ 2).percolationProb p <
      ((prune fun _ ↦ 2).strength θ : ℝ) * (1 / 10 * p - 1) /
        ((prune fun _ ↦ 2).strength θ * (1 / 10 * p - 1) + 1) := by
  refine ⟨_, isFlow_binary 20, fun x _ hx ↦ ?_, ?_⟩
  · have h20 : (20 : ℝ) ≤ 20 ^ x.length :=
      le_self_pow₀ (by norm_num) (List.length_pos_iff.2 hx).ne'
    push_cast
    rw [one_div, inv_pow, inv_inv, div_le_iff₀ (by positivity), ← mul_pow]
    norm_num
    exact h20
  · rw [strength_binary, hp]
    exact (percolationProb_le_one _ _).trans_lt (by norm_num)

end TauCeti.LocallyFiniteTree
