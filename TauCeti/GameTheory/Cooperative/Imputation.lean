/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Imputations of cooperative games

An imputation distributes the worth of the grand coalition among the players, giving each
player at least the worth of its singleton coalition. For a nonempty finite player set,
imputations exist exactly when the grand worth covers the sum of singleton worths.

When they exist, the imputations form the convex hull of the payoffs that allocate all of
the surplus to one player. This describes the individual-rationality simplex before imposing
the additional coalition constraints defining the core. No normalization at the empty
coalition is required.

The imputation simplex is described in L. S. Shapley, *A value for n-person games*,
RAND paper P-295 (1952), Section 5.
-/

public section

namespace TauCeti

open Finset

variable {ι : Type*} [Fintype ι]

/-- Efficient, individually rational payoffs for a coalition worth function. -/
def imputations (v : Finset ι → ℝ) : Set (ι → ℝ) :=
  {x | ∑ i, x i = v univ ∧ ∀ i, v {i} ≤ x i}

/-- An imputation is efficient and gives each player at least its singleton worth. -/
@[simp]
theorem mem_imputations {v : Finset ι → ℝ} {x : ι → ℝ} :
    x ∈ imputations v ↔ ∑ i, x i = v univ ∧ ∀ i, v {i} ≤ x i := Iff.rfl

/-- Convex combinations preserve efficiency and individual rationality. -/
theorem convex_imputations (v : Finset ι → ℝ) : Convex ℝ (imputations v) := by
  rintro x ⟨hx, hxi⟩ y ⟨hy, hyi⟩ a b ha hb hab
  constructor
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    rw [hx, hy, ← add_mul, hab, one_mul]
  · intro i
    have h := add_le_add (mul_le_mul_of_nonneg_left (hxi i) ha)
      (mul_le_mul_of_nonneg_left (hyi i) hb)
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← add_mul, hab, one_mul] using h

/-- The payoff allocating the surplus above singleton worths entirely to player `i`. -/
noncomputable def imputationVertex [DecidableEq ι] (v : Finset ι → ℝ) (i : ι) : ι → ℝ :=
  fun j ↦ v {j} + if i = j then v univ - ∑ k, v {k} else 0

/-- The coordinate formula for the payoff allocating all surplus to one player. -/
@[simp]
theorem imputationVertex_apply [DecidableEq ι] (v : Finset ι → ℝ) (i j : ι) :
    imputationVertex v i j = v {j} + if i = j then v univ - ∑ k, v {k} else 0 := (rfl)

/-- Allocating all surplus to one player is efficient, even if the surplus is negative. -/
theorem sum_imputationVertex [DecidableEq ι] (v : Finset ι → ℝ) (i : ι) :
    ∑ j, imputationVertex v i j = v univ := by
  simp [sum_add_distrib]

/-- A surplus allocation is individually rational exactly when the surplus is nonnegative. -/
theorem imputationVertex_mem_imputations_iff [DecidableEq ι] {v : Finset ι → ℝ} (i : ι) :
    imputationVertex v i ∈ imputations v ↔ ∑ j, v {j} ≤ v univ := by
  rw [mem_imputations, sum_imputationVertex]
  simp only [true_and, eq_self, imputationVertex_apply]
  constructor
  · intro h
    simpa using h i
  · intro h j
    split_ifs <;> linarith

/-- On a nonempty player set, imputations exist exactly when the singleton worths fit within
the grand coalition's worth. -/
theorem imputations_nonempty_iff [Nonempty ι] {v : Finset ι → ℝ} :
    (imputations v).Nonempty ↔ ∑ i, v {i} ≤ v univ := by
  classical
  constructor
  · rintro ⟨x, hx, hxi⟩
    exact hx ▸ sum_le_sum (fun i _ ↦ hxi i)
  · intro h
    exact ⟨imputationVertex v (Classical.arbitrary ι),
      (imputationVertex_mem_imputations_iff _).mpr h⟩

/-- When the grand worth is exactly the sum of singleton worths, individual rationality
forces every player to receive its singleton worth. This includes the empty player set. -/
theorem imputations_eq_singleton {v : Finset ι → ℝ} (hv : v univ = ∑ i, v {i}) :
    imputations v = {fun i ↦ v {i}} := by
  ext x
  simp only [mem_imputations, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hxi⟩
    have h := (sum_eq_sum_iff_of_le (fun i _ ↦ hxi i)).mp (hv.symm.trans hx.symm)
    exact funext fun i ↦ (h i (mem_univ i)).symm
  · rintro rfl
    exact ⟨hv.symm, fun _ ↦ le_rfl⟩

/-- If singleton worths fit within the grand worth, the imputation set is the convex hull
of the payoffs assigning all surplus to one player. The player set must be nonempty,
including when the surplus is zero. -/
theorem imputations_eq_convexHull [DecidableEq ι] [Nonempty ι] {v : Finset ι → ℝ}
    (hv : ∑ i, v {i} ≤ v univ) :
    imputations v = convexHull ℝ (Set.range (imputationVertex v)) := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases hv.eq_or_lt with heq | hpos
    · have hvertex : imputationVertex v (Classical.arbitrary ι) = x := by
        have hx' := hx
        rw [imputations_eq_singleton heq.symm] at hx'
        simp only [Set.mem_singleton_iff] at hx'
        simp [funext_iff, hx', imputationVertex_apply, heq]
      exact subset_convexHull ℝ _ ⟨_, hvertex⟩
    · let s := v univ - ∑ i, v {i}
      have hs : 0 < s := sub_pos.mpr hpos
      have hw : ∑ i, (x i - v {i}) / s = 1 := by
        rw [← sum_div, sum_sub_distrib, hx.1, div_self hs.ne']
      refine mem_convexHull_of_exists_fintype (fun i ↦ (x i - v {i}) / s)
        (imputationVertex v) (fun i ↦ div_nonneg (sub_nonneg.mpr (hx.2 i)) hs.le)
        hw (fun i ↦ Set.mem_range_self i) ?_
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, imputationVertex_apply, mul_add,
        sum_add_distrib, ← sum_mul, hw, one_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ,
        ite_true]
      dsimp [s]
      rw [div_mul_cancel₀ _ hs.ne']
      ring
  · exact convexHull_min
      (Set.range_subset_iff.mpr fun i ↦ (imputationVertex_mem_imputations_iff i).mpr hv)
      (convex_imputations v)

/-- With no players, efficiency is the sole condition: the empty coalition must have worth zero. -/
@[simp]
theorem imputations_nonempty_iff_of_isEmpty [IsEmpty ι] {v : Finset ι → ℝ} :
    (imputations v).Nonempty ↔ v ∅ = 0 := by
  simp [imputations, Set.nonempty_def, eq_comm]

end TauCeti
