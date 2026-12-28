/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Lifting a finitely supported family with prescribed sum

Suppose each coefficient must lie in a given subgroup. If one subgroup contains the kernel,
a lift of the family can be corrected at that index to have any compatible sum.
For rational lifts of local invariants modulo integers, this permits a correction at a finite
place without changing the slopes at infinity.
-/

public section

namespace Finsupp

variable {ι A B : Type*}

/-- A finitely supported family lifts through a zero-preserving map subject to local
constraints exactly when each coefficient lifts. -/
theorem exists_mapRange_eq_iff [Zero A] [Zero B] (y : ι →₀ B) (f : A → B) (hf : f 0 = 0)
    (S : ι → Set A) (hS : ∀ i, 0 ∈ S i) :
    (∃ x : ι →₀ A, (∀ i, x i ∈ S i) ∧ mapRange f hf x = y) ↔
      ∀ i, y i ∈ f '' S i := by
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    exact ⟨x i, hx i, rfl⟩
  · intro h
    have lifts (i : ι) : ∃ a : A, a ∈ S i ∧ f a = y i ∧ (a ≠ 0 → i ∈ y.support) := by
      by_cases hi : y i = 0
      · exact ⟨0, hS i, hf.trans hi.symm, fun h₀ ↦ (h₀ rfl).elim⟩
      obtain ⟨a, ha, e⟩ := h i
      exact ⟨a, ha, e, fun _ ↦ mem_support_iff.mpr hi⟩
    choose g hg he hs using lifts
    exact ⟨onFinset y.support g hs, hg, Finsupp.ext he⟩

/-- If one allowed subgroup contains the kernel, the only extra condition for a prescribed
sum is that it maps to the sum of the given coefficients. -/
theorem exists_mapRange_eq_sum_eq_iff [AddCommGroup A] [AddCommMonoid B]
    (y : ι →₀ B) (f : A →+ B) (S : ι → AddSubgroup A)
    (j : ι) (hj : f.ker ≤ S j) (a : A) :
    (∃ x : ι →₀ A, (∀ i, x i ∈ S i) ∧ mapRange f f.map_zero x = y ∧
      x.sum (fun _ b ↦ b) = a) ↔
      (∀ i, y i ∈ f '' (S i : Set A)) ∧ y.sum (fun _ b ↦ b) = f a := by
  have total (x : ι →₀ A) :
      (mapRange f f.map_zero x).sum (fun _ b ↦ b) = f (x.sum fun _ b ↦ b) := by
    rw [sum_mapRange_index (fun _ ↦ rfl), map_finsuppSum]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨fun i ↦ ⟨x i, hx i, rfl⟩, total x⟩
  · rintro ⟨hy, ha⟩
    obtain ⟨x, hx, rfl⟩ :=
      (y.exists_mapRange_eq_iff f f.map_zero (fun i ↦ S i) (fun i ↦ (S i).zero_mem)).mpr hy
    let d := a - x.sum (fun _ b ↦ b)
    have hd : d ∈ f.ker := (f.sub_mem_ker_iff).mpr (ha.symm.trans (total x))
    refine ⟨x + single j d, fun i ↦ (S i).add_mem (hx i) ?_, ?_, ?_⟩
    · by_cases hi : i = j
      · subst i
        rw [single_eq_same]
        exact hj hd
      · rw [single_eq_of_ne hi]
        exact (S i).zero_mem
    · rw [mapRange_add f.map_add, mapRange_single, AddMonoidHom.mem_ker.mp hd,
        single_zero, add_zero]
    · rw [sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), sum_single_index rfl]
      exact add_sub_cancel _ _

end Finsupp
