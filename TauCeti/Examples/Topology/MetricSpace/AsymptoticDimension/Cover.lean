/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Order.Interval.Set.Card
import TauCeti.Topology.MetricSpace.AsymptoticDimension.Basic
import TauCeti.Topology.MetricSpace.AsymptoticDimension.Cover

/-!
# Multiplicity of interval covers of the integers

For a fixed interval length, spacing the left endpoints by that length gives a cover
of ball multiplicity at most two at small scales. Allowing every left endpoint gives
a large Lebesgue number, but the point multiplicity grows with the length.
The singleton cover illustrates why point multiplicity alone cannot detect
asymptotic dimension.
-/

open Metric Set
open scoped NNReal

-- Consecutive closed intervals overlap at their endpoints. Intervals with indices
-- of the same parity are separated by at least one interval length.
example (R : ℕ) (r : ℝ≥0) (hr : (r : ℝ) + r < R) :
    let 𝒰 := range fun k : ℤ ↦ Icc (R * k) (R * k + R)
    ⋃₀ 𝒰 = univ ∧
      (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ R) ∧
      ∀ x : ℤ, {U ∈ 𝒰 | (U ∩ closedBall x r).Nonempty}.encard ≤ 2 := by
  have hR : (0 : ℤ) < R := by exact_mod_cast (add_nonneg r.coe_nonneg r.coe_nonneg).trans_lt hr
  let block (k : ℤ) := Icc (R * k) (R * k + R)
  refine ⟨eq_univ_of_forall fun x ↦ ?_, ?_, ?_⟩
  · exact mem_sUnion.mpr ⟨_, mem_range_self (x / R),
      Int.mul_ediv_self_le hR.ne', (Int.lt_mul_ediv_self_add hR).le⟩
  · rintro _ ⟨k, rfl⟩ x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    rw [Int.dist_eq', ← Int.cast_natCast, Int.cast_le]
    simpa using abs_sub_le_of_le_of_le hx hx' hy hy'
  let 𝒱 (i : Fin 2) := block '' {k | k % 2 = (i.val : ℤ)}
  have hcov : range block = ⋃ i, 𝒱 i := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ ↦ image_subset_range _ _)
    rintro _ ⟨k, rfl⟩
    exact mem_iUnion.mpr ⟨⟨(k % 2).toNat, by omega⟩, mem_image_of_mem block (by
      simp only [mem_ofPred_eq]; omega)⟩
  have hsep (i : Fin 2) :
      (𝒱 i).Pairwise fun U V ↦ ∀ x ∈ U, ∀ y ∈ V, (r : ℝ) + r < dist x y := by
    rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ hne x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    have hkl : k ≠ l := ne_of_apply_ne block hne
    simp only [mem_ofPred_eq] at hk hl
    rw [Int.dist_eq']
    refine hr.trans_le ?_
    suffices (R : ℤ) ≤ |x - y| by exact_mod_cast this
    rcases (by omega : k + 2 ≤ l ∨ l + 2 ≤ k) with h | h
    · exact le_trans (by linarith [mul_le_mul_of_nonneg_left h hR.le]) (neg_le_abs (x - y))
    · exact le_trans (by linarith [mul_le_mul_of_nonneg_left h hR.le]) (le_abs_self (x - y))
  simpa only [← hcov, Fintype.card_fin, Nat.cast_ofNat] using
    encard_nonempty_inter_closedBall_le_of_pairwise_lt_dist (r := r) hsep

-- With every translate allowed, the left endpoints of intervals containing x
-- are exactly the R + 1 integers from x - R to x.
example (R : ℕ) :
    let 𝒰 := range fun k : ℤ ↦ Icc k (k + R)
    (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ R) ∧
      (∀ x : ℤ, {U ∈ 𝒰 | x ∈ U}.encard = R + 1) ∧
      ∀ x : ℤ, ∃ U ∈ 𝒰, closedBall x ((R : ℝ) / 2) ⊆ U := by
  let block (k : ℤ) := Icc k (k + R)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    rw [Int.dist_eq', ← Int.cast_natCast, Int.cast_le]
    simpa using abs_sub_le_of_le_of_le hx hx' hy hy'
  · intro x
    have hinj : Function.Injective block := fun a b h ↦
      ((Icc_eq_Icc_iff (show a ≤ a + R by omega)).mp h).1
    have heq : {U ∈ range block | x ∈ U} = block '' Icc (x - R) x := by
      refine (image_preimage_eq_range_inter (f := block) (t := {U | x ∈ U})).symm.trans ?_
      congr 1
      ext k
      simp only [mem_preimage, mem_ofPred_eq, block, mem_Icc]
      omega
    rw [heq, hinj.encard_image, encard_Icc, Int.card_Icc]
    exact_mod_cast (by omega : (x + 1 - (x - R)).toNat = R + 1)
  · intro x
    refine ⟨_, mem_range_self (x - (R : ℤ) / 2), fun y hy ↦ ?_⟩
    rw [mem_closedBall, Int.dist_eq', le_div_iff₀ (by norm_num)] at hy
    have h : |y - x| ≤ (R : ℤ) / 2 := by
      rw [Int.le_ediv_iff_mul_le (by decide)]
      exact_mod_cast hy
    rw [abs_le] at h
    rw [mem_Icc]
    omega

-- Replacing balls by points in the multiplicity criterion would give dimension zero.
example :
    let 𝒰 := range fun x : ℤ ↦ ({x} : Set ℤ)
    ⋃₀ 𝒰 = univ ∧
      (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 0) ∧
      (∀ x : ℤ, {U ∈ 𝒰 | x ∈ U}.encard = 1) ∧ ¬AsdimLE ℤ 0 := by
  refine ⟨(sUnion_range _).trans (iUnion_of_singleton ℤ), ?_, ?_, not_asdimLE_int_zero⟩
  · rintro _ ⟨k, rfl⟩ x rfl y rfl
    simp
  · intro x
    rw [encard_eq_one]
    refine ⟨{x}, eq_singleton_iff_unique_mem.mpr ⟨⟨mem_range_self x, rfl⟩, ?_⟩⟩
    rintro _ ⟨⟨y, rfl⟩, rfl⟩
    rfl
