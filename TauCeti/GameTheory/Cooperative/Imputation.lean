/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Imputations of a cooperative game

An imputation is a payoff vector that distributes the grand coalition's worth and gives each
player at least its singleton worth. For a nonempty finite player set, imputations exist exactly
when the sum of singleton worths does not exceed the grand worth. In that case their set is the
convex hull of the vectors that allocate the entire surplus to one player. This also covers zero
surplus, when all these vectors coincide. No normalization at the empty coalition is assumed.
With no players, imputations exist exactly when the empty coalition has worth zero.

## References

* L. S. Shapley, *A value for n-person games*, RAND paper P-295 (1952), Section 5,
  for the simplex of imputations.
-/

public section

namespace TauCeti

open Finset

variable {ι : Type*} [Fintype ι]

/-- The imputations of a worth function are the efficient, individually rational payoff vectors. -/
def imputations (v : Finset ι → ℝ) : Set (ι → ℝ) :=
  {x | ∑ i, x i = v univ ∧ ∀ i, v {i} ≤ x i}

/-- An imputation distributes the grand worth and meets each player's singleton claim. -/
@[simp]
theorem mem_imputations {v : Finset ι → ℝ} {x : ι → ℝ} :
    x ∈ imputations v ↔ ∑ i, x i = v univ ∧ ∀ i, v {i} ≤ x i := Iff.rfl

/-- Existence of an imputation bounds the sum of singleton worths by the grand worth. -/
theorem sum_singleton_le_of_mem_imputations {v : Finset ι → ℝ} {x : ι → ℝ}
    (hx : x ∈ imputations v) : ∑ i, v {i} ≤ v univ :=
  (sum_le_sum fun i _ ↦ (mem_imputations.mp hx).2 i).trans_eq (mem_imputations.mp hx).1

/-- The set of imputations is convex, including when it is empty. -/
theorem convex_imputations (v : Finset ι → ℝ) : Convex ℝ (imputations v) := by
  rintro x hx y hy a b ha hb hab
  obtain ⟨hxsum, hxle⟩ := mem_imputations.mp hx
  obtain ⟨hysum, hyle⟩ := mem_imputations.mp hy
  apply mem_imputations.mpr
  constructor
  · simp [sum_add_distrib, ← mul_sum, hxsum, hysum, ← add_mul, hab]
  · intro i
    simpa [← add_mul, hab] using
      add_le_add (mul_le_mul_of_nonneg_left (hxle i) ha)
        (mul_le_mul_of_nonneg_left (hyle i) hb)

variable [DecidableEq ι]

/-- Allocate each singleton worth and give all the remaining surplus to player `i`.
This is an imputation exactly when the surplus is nonnegative. -/
def imputationVertex (v : Finset ι → ℝ) (i : ι) : ι → ℝ :=
  fun j ↦ v {j} + if i = j then v univ - ∑ k, v {k} else 0

/-- The vertex formula: only the designated player receives the surplus. -/
@[simp]
theorem imputationVertex_apply (v : Finset ι → ℝ) (i j : ι) :
    imputationVertex v i j = v {j} + if i = j then v univ - ∑ k, v {k} else 0 := (rfl)

/-- A weighted sum of surplus-allocation vertices gives each player the weighted singleton
worth plus that player's weight times the surplus. No condition on the weights is needed. -/
theorem sum_smul_imputationVertex_apply (v : Finset ι → ℝ) (w : ι → ℝ) (j : ι) :
    (∑ i, w i • imputationVertex v i) j =
      (∑ i, w i) * v {j} + w j * (v univ - ∑ k, v {k}) := by
  simp [mul_add, sum_add_distrib, ← sum_mul, mul_ite]

/-- Every surplus-allocation vertex distributes the grand worth, even for negative surplus. -/
theorem sum_imputationVertex (v : Finset ι → ℝ) (i : ι) :
    ∑ j, imputationVertex v i j = v univ := by
  simp [sum_add_distrib]

/-- A surplus-allocation vertex is an imputation exactly when singleton claims are affordable. -/
theorem imputationVertex_mem_imputations_iff (v : Finset ι → ℝ) (i : ι) :
    imputationVertex v i ∈ imputations v ↔ ∑ j, v {j} ≤ v univ := by
  refine ⟨sum_singleton_le_of_mem_imputations,
    fun h ↦ mem_imputations.mpr ⟨sum_imputationVertex v i, ?_⟩⟩
  intro j
  simp only [imputationVertex_apply]
  split_ifs <;> linarith

omit [DecidableEq ι] in
/-- For a nonempty player set, imputations exist exactly when the grand worth covers the
singleton claims. The worth at the empty coalition need not vanish. -/
theorem imputations_nonempty_iff [Nonempty ι] (v : Finset ι → ℝ) :
    (imputations v).Nonempty ↔ ∑ i, v {i} ≤ v univ := by
  classical
  refine ⟨fun ⟨_, hx⟩ ↦ sum_singleton_le_of_mem_imputations hx, fun h ↦ ?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨imputationVertex v i, (imputationVertex_mem_imputations_iff v i).mpr h⟩

omit [DecidableEq ι] in
/-- An imputation with zero surplus equals the vector of singleton worths. -/
theorem eq_singleton_worths_of_mem_imputations {v : Finset ι → ℝ} {x : ι → ℝ}
    (hx : x ∈ imputations v) (h : ∑ i, v {i} = v univ) : x = fun i ↦ v {i} := by
  obtain ⟨hxsum, hxle⟩ := mem_imputations.mp hx
  exact funext fun i ↦ ((sum_eq_sum_iff_of_le (fun j _ ↦ hxle j)).mp
    (h.trans hxsum.symm) i (mem_univ i)).symm

omit [DecidableEq ι] in
/-- When the grand worth is exactly the sum of singleton worths, individual rationality
forces every player to receive its singleton worth. This includes the empty player set. -/
theorem imputations_eq_singleton {v : Finset ι → ℝ} (hv : v univ = ∑ i, v {i}) :
    imputations v = {fun i ↦ v {i}} :=
  Set.eq_singleton_iff_unique_mem.mpr
    ⟨mem_imputations.mpr ⟨hv.symm, fun _ ↦ le_rfl⟩,
      fun _ hx ↦ eq_singleton_worths_of_mem_imputations hx hv.symm⟩

/-- When singleton claims are affordable, the imputations form the convex hull of the
surplus-allocation vertices. This includes zero surplus and requires at least one player. -/
theorem imputations_eq_convexHull_range_imputationVertex [Nonempty ι]
    (v : Finset ι → ℝ) (h : ∑ i, v {i} ≤ v univ) :
    imputations v = convexHull ℝ (Set.range (imputationVertex v)) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hz : ∑ i, v {i} = v univ
    · obtain ⟨i⟩ := ‹Nonempty ι›
      apply subset_convexHull ℝ _
      refine ⟨i, ?_⟩
      rw [eq_singleton_worths_of_mem_imputations hx hz]
      ext j
      simp [hz]
    · have hd : 0 < v univ - ∑ i, v {i} := sub_pos.mpr (lt_of_le_of_ne h hz)
      obtain ⟨hxsum, hxle⟩ := mem_imputations.mp hx
      let w : ι → ℝ := fun i ↦ (x i - v {i}) / (v univ - ∑ j, v {j})
      have hw : ∑ i, w i = 1 := by
        simp [w, ← sum_div, sum_sub_distrib, hxsum, ne_of_gt hd]
      apply mem_convexHull_of_exists_fintype w (imputationVertex v)
        (fun i ↦ div_nonneg (sub_nonneg.mpr (hxle i)) hd.le) hw
        (fun i ↦ Set.mem_range_self i)
      ext j
      rw [sum_smul_imputationVertex_apply, hw]
      simp [w, ne_of_gt hd]
  · apply convexHull_min _ (convex_imputations v)
    rintro _ ⟨i, rfl⟩
    exact (imputationVertex_mem_imputations_iff v i).mpr h

omit [DecidableEq ι] in
/-- With no players, efficiency is the sole condition: the empty coalition must have worth zero. -/
@[simp]
theorem imputations_nonempty_iff_of_isEmpty [IsEmpty ι] {v : Finset ι → ℝ} :
    (imputations v).Nonempty ↔ v ∅ = 0 := by
  simp [imputations, Set.nonempty_def, eq_comm]

end TauCeti
