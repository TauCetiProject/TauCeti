/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Pi

/-!
# Restricted sumsets

For a family of finite sets in an additive commutative monoid, `TauCeti.restrictedSumset`
collects the sums of pairwise distinct representatives. Enlarging the sets can only
enlarge the sumset, and reindexing the family by an equivalence leaves it unchanged.
-/

public section

open Finset

namespace TauCeti

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq R] [AddCommMonoid R]

/-- Sums of pairwise distinct representatives of a family of finite sets. -/
def restrictedSumset (A : σ → Finset R) : Finset R :=
  ((Fintype.piFinset A).filter fun x ↦ Function.Injective x).image fun x ↦ ∑ i, x i

theorem restrictedSumset_def (A : σ → Finset R) :
    restrictedSumset A =
      ((Fintype.piFinset A).filter fun x ↦ Function.Injective x).image fun x ↦ ∑ i, x i := (rfl)

@[simp]
theorem mem_restrictedSumset {A : σ → Finset R} {a : R} :
    a ∈ restrictedSumset A ↔
      ∃ x : σ → R, (∀ i, x i ∈ A i) ∧ Function.Injective x ∧ ∑ i, x i = a := by
  simp only [restrictedSumset_def, mem_image, mem_filter, Fintype.mem_piFinset, and_assoc]

/-- A restricted sum exists exactly when every subfamily contains at least as many
distinct elements in its union as it has indices. -/
theorem restrictedSumset_nonempty_iff (A : σ → Finset R) :
    (restrictedSumset A).Nonempty ↔ ∀ s : Finset σ, #s ≤ #(s.biUnion A) := by
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨x, hx, hi, _⟩ := mem_restrictedSumset.mp ha
    exact ⟨x, hi, hx⟩
  · rintro ⟨x, hi, hx⟩
    exact ⟨_, mem_restrictedSumset.mpr ⟨x, hx, hi, rfl⟩⟩

/-- Enlarging the sets preserves all sums of distinct representatives. -/
theorem restrictedSumset_mono {A B : σ → Finset R} (h : ∀ i, A i ⊆ B i) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro a ha
  obtain ⟨x, hx, hi, he⟩ := mem_restrictedSumset.mp ha
  exact mem_restrictedSumset.mpr ⟨x, fun i ↦ h i (hx i), hi, he⟩

/-- Reindexing the family does not change the sums of distinct representatives. -/
@[simp]
theorem restrictedSumset_comp_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : σ → Finset R) (e : ι ≃ σ) :
    restrictedSumset (A ∘ e) = restrictedSumset A := by
  ext a
  rw [mem_restrictedSumset, mem_restrictedSumset]
  constructor
  · rintro ⟨x, hx, hi, he⟩
    refine ⟨x ∘ e.symm, ?_, hi.comp e.symm.injective, (e.symm.sum_comp x).trans he⟩
    intro i
    simpa using hx (e.symm i)
  · rintro ⟨x, hx, hi, he⟩
    exact ⟨x ∘ e, fun i ↦ hx (e i), hi.comp e.injective, (e.sum_comp x).trans he⟩

end TauCeti
