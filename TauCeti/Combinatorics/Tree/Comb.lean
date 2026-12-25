/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Growth
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The comb: a tree whose branching number is below its growth rate

The *comb* is the infinite path `[], [1], [1, 1], …`, its spine, in which the spine vertex of
length `n` has a second child carrying a complete binary tree of height `n`. Its generations grow
like `√2 ^ m`, but the spine is its only ray, so its branching number is `1`. The bound
`TauCeti.LocallyFiniteTree.branchingNumber_le_lowerGrowth` is therefore strict here, and spherical
symmetry cannot be dropped from
`TauCeti.LocallyFiniteTree.IsSphericallySymmetric.branchingNumber_eq_lowerGrowth`.

## Main definitions

* `TauCeti.LocallyFiniteTree.comb`: the comb.

## Main statements

* `TauCeti.LocallyFiniteTree.isVertex_comb`: the vertices of the comb.
* `TauCeti.LocallyFiniteTree.isRay_comb`: the spine is the only ray of the comb.
* `TauCeti.LocallyFiniteTree.generationSize_comb`: generation `m` has `2 ^ ((m + 1) / 2)` vertices.
* `TauCeti.LocallyFiniteTree.branchingNumber_comb` and
  `TauCeti.LocallyFiniteTree.lowerGrowth_comb`: the comb has branching number `1` and lower growth
  rate `√2`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §1.2; Example 1.2 there shows the same phenomenon on another tree.
-/

public section

open Filter
open scoped ENNReal Topology

namespace TauCeti.LocallyFiniteTree

/-- The comb: a word `u` has two children when its length is at most twice the number of its
leading `1`s, and none otherwise. The vertices `[1, …, 1]` form the spine, and the second child of
the spine vertex of length `n` carries a complete binary tree of height `n`. -/
def comb : LocallyFiniteTree :=
  prune fun u ↦ if u.length ≤ 2 * (u.takeWhile (· == 1)).length then 2 else 0

/-- Unfolding `TauCeti.LocallyFiniteTree.comb`. -/
theorem comb_def :
    comb = prune fun u ↦ if u.length ≤ 2 * (u.takeWhile (· == 1)).length then 2 else 0 := (rfl)

/-- A word is a vertex of the comb exactly when its letters are `1` and `2` and its length exceeds
twice the number of its leading `1`s by at most one. -/
theorem isVertex_comb {u : List ℕ} : comb.IsVertex u ↔
    (∀ j ∈ u, 1 ≤ j ∧ j ≤ 2) ∧ u.length ≤ 2 * (u.takeWhile (· == 1)).length + 1 := by
  rw [comb_def, isVertex_prune]
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u j ih =>
    rw [isAddress_append_singleton, ih, List.takeWhile_append]
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq,
      List.length_append, List.length_singleton]
    rw [apply_ite List.length, List.length_append]
    split_ifs <;> grind

/-- The root of the comb has two children. -/
@[simp] theorem rootDegree_comb : comb.rootDegree = 2 := by
  simp [comb_def]

/-- The first half of the letters of a vertex of the comb are `1`s. -/
theorem take_eq_replicate_of_isVertex_comb {u : List ℕ} (hu : comb.IsVertex u) {n : ℕ}
    (hn : 2 * n ≤ u.length) : u.take n = List.replicate n 1 := by
  have hL : n ≤ (u.takeWhile (· == 1)).length := by have := (isVertex_comb.1 hu).2; omega
  have hpre : u.take n <+: u.takeWhile (· == 1) := List.prefix_of_prefix_length_le
    (List.take_prefix n u) (List.takeWhile_prefix _) ((List.length_take_le n u).trans hL)
  exact List.eq_replicate_iff.2 ⟨List.length_take_of_le (by omega), fun j hj ↦ by
    simpa using List.all_eq_true.1 List.all_takeWhile j (hpre.subset hj)⟩

/-- The spine is the only ray of the comb. -/
@[simp] theorem isRay_comb {r : ℕ → List ℕ} :
    comb.IsRay r ↔ r = fun n ↦ List.replicate n 1 := by
  constructor
  · intro hr
    funext n
    rw [← hr.take_apply (Nat.le_mul_of_pos_left n two_pos)]
    exact take_eq_replicate_of_isVertex_comb (hr.isVertex _) (hr.length_apply _).ge
  · rintro rfl
    refine isRay_iff.2 ⟨rfl, fun n ↦ ⟨isVertex_comb.2 ⟨by simp, ?_⟩, 1, List.replicate_succ'⟩⟩
    simp only [List.takeWhile_replicate, beq_self_eq_true, ite_true, List.length_replicate]
    omega

/-- The vertices of the comb of length `m` are the words of `m / 2` letters `1` followed by a
vertex of the complete binary tree. -/
theorem setOf_isVertex_comb_length (m : ℕ) : {u | comb.IsVertex u ∧ u.length = m} =
    (List.replicate (m / 2) 1 ++ ·) ''
      {v | (prune fun _ ↦ 2).IsVertex v ∧ v.length = (m + 1) / 2} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_image, isVertex_prune, isAddress_const]
  constructor
  · rintro ⟨hu, rfl⟩
    refine ⟨u.drop (u.length / 2),
      ⟨fun j hj ↦ (isVertex_comb.1 hu).1 j (List.mem_of_mem_drop hj), ?_⟩, ?_⟩
    · rw [List.length_drop]
      omega
    · rw [← take_eq_replicate_of_isVertex_comb hu (Nat.mul_div_le _ 2), List.take_append_drop]
  · rintro ⟨v, ⟨hv, hlen⟩, rfl⟩
    refine ⟨isVertex_comb.2 ⟨fun j hj ↦ ?_, ?_⟩, ?_⟩
    · rcases List.mem_append.1 hj with hj | hj
      · simp [List.eq_of_mem_replicate hj]
      · exact hv j hj
    · rw [List.takeWhile_append_of_pos (by simp), List.length_append, List.length_append,
        List.length_replicate]
      omega
    · rw [List.length_append, List.length_replicate, hlen]
      omega

/-- Generation `m` of the comb has `2 ^ ((m + 1) / 2)` vertices. -/
@[simp] theorem generationSize_comb (m : ℕ) : comb.generationSize m = 2 ^ ((m + 1) / 2) := by
  rw [generationSize_eq_ncard, setOf_isVertex_comb_length,
    Set.ncard_image_of_injective _ (List.append_right_injective _), ← generationSize_eq_ncard,
    generationSize_prune_const]

/-- The branching number of the comb is `1`. -/
@[simp] theorem branchingNumber_comb : comb.branchingNumber = 1 :=
  branchingNumber_eq_one_of_existsUnique_isRay (by simp)

/-- The lower growth rate of the comb is `√2`. -/
@[simp] theorem lowerGrowth_comb : comb.lowerGrowth = 2 ^ (1 / 2 : ℝ) := by
  rw [lowerGrowth_def]
  -- The exponent of `2` is `⌊(m + 1) / 2⌋ / m`, which lies between `1 / 2` and `1 / 2 + 1 / (2 m)`.
  have hexp : Tendsto (fun m : ℕ ↦ (((m + 1) / 2 : ℕ) : ℝ) * (m : ℝ)⁻¹) atTop (𝓝 (1 / 2)) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 / 2 + 1 / 2 * (m : ℝ)⁻¹) atTop (𝓝 (1 / 2)) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)).const_add (1 / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0] with m hm
    · have h : (m : ℝ) ≤ 2 * ((m + 1) / 2 : ℕ) := by exact_mod_cast (by omega)
      field_simp
      linarith
    · have h : 2 * (((m + 1) / 2 : ℕ) : ℝ) ≤ m + 1 := by exact_mod_cast (by omega)
      field_simp
      linarith
  have hcont := ENNReal.continuous_const_rpow 2 two_ne_zero ENNReal.ofNat_ne_top
  refine (((hcont.tendsto _).comp hexp).congr fun m ↦ ?_).liminf_eq
  rw [Function.comp_apply, ENNReal.rpow_mul, ENNReal.rpow_natCast, generationSize_comb,
    Nat.cast_pow, Nat.cast_ofNat]

/-- The branching number of the comb is strictly below its lower growth rate. -/
theorem branchingNumber_comb_lt_lowerGrowth_comb : comb.branchingNumber < comb.lowerGrowth := by
  rw [branchingNumber_comb, lowerGrowth_comb]
  exact ENNReal.one_lt_rpow ENNReal.one_lt_two (by norm_num)

/-- The comb is not spherically symmetric. -/
theorem not_isSphericallySymmetric_comb : ¬comb.IsSphericallySymmetric := fun h ↦
  branchingNumber_comb_lt_lowerGrowth_comb.ne h.branchingNumber_eq_lowerGrowth

end TauCeti.LocallyFiniteTree
