/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition
import Mathlib.Algebra.Module.BigOperators

/-!
# Sums over composition refinements

A double sum over successive refinements can be interchanged
(`Composition.sum_sum_boundaries_superset_comm`).

Möbius inversion recovers a function from its sums over refinements
(`Composition.eq_sum_neg_one_pow_length_sub_length_smul_of_eq_sum`).
Summing with sign `(-1)^ℓ(α)` is an involution
(`Composition.eq_sum_neg_one_pow_length_smul_of_eq_sum`).

For sums over the compositions that a given one refines, Möbius inversion is an equivalence
(`Composition.forall_eq_sum_boundaries_subset_iff`).
-/

public section

namespace Composition

variable {n : ℕ}

/-- A double sum over refinements `β` of `α` and refinements `γ` of `β` can be interchanged:
sum over refinements `γ` of `α` and compositions `β` between `α` and `γ`. -/
theorem sum_sum_boundaries_superset_comm {M : Type*} [AddCommMonoid M] (α : Composition n)
    (f : Composition n → Composition n → M) :
    ∑ β : Composition n with α.boundaries ⊆ β.boundaries,
        ∑ γ : Composition n with β.boundaries ⊆ γ.boundaries, f β γ =
      ∑ γ : Composition n with α.boundaries ⊆ γ.boundaries,
        ∑ β with α.boundaries ⊆ β.boundaries ∧ β.boundaries ⊆ γ.boundaries, f β γ := by
  refine Finset.sum_comm' fun β γ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h, h.1.trans h.2⟩, And.left⟩

/-- Möbius inversion over composition refinements, with signs given by differences of lengths. -/
theorem eq_sum_neg_one_pow_length_sub_length_smul_of_eq_sum {M : Type*} [AddCommGroup M]
    {f g : Composition n → M} (β : Composition n)
    (h : ∀ β, f β = ∑ α : Composition n with β.boundaries ⊆ α.boundaries, g α) :
    g β = ∑ α : Composition n with β.boundaries ⊆ α.boundaries,
      (-1 : ℤ) ^ (α.length - β.length) • f α := by
  simp_rw [h, Finset.smul_sum]
  rw [sum_sum_boundaries_superset_comm]
  simp_rw [← Finset.sum_smul, sum_neg_one_pow_length_sub_length, ite_smul, one_smul, zero_smul]
  simp

/-- Möbius inversion over the compositions refined by a given one: `f` is the sum of `g` over all
such compositions exactly when `g` is the sum of `f` with signs given by differences of lengths. -/
theorem forall_eq_sum_boundaries_subset_iff {M : Type*} [AddCommGroup M]
    {f g : Composition n → M} :
    (∀ β, f β = ∑ α : Composition n with α.boundaries ⊆ β.boundaries, g α) ↔
      ∀ β, g β = ∑ α : Composition n with α.boundaries ⊆ β.boundaries,
        (-1 : ℤ) ^ (β.length - α.length) • f α := by
  constructor <;> intro h β
  · simp_rw [h, Finset.smul_sum]
    rw [sum_sum_boundaries_subset_comm β fun α γ ↦ (-1 : ℤ) ^ (β.length - α.length) • g γ]
    simp_rw [← Finset.sum_smul, sum_neg_one_pow_length_sub_length_right, ite_smul, one_smul,
      zero_smul]
    simp
  · simp_rw [h]
    rw [sum_sum_boundaries_subset_comm β fun α γ ↦ (-1 : ℤ) ^ (α.length - γ.length) • f γ]
    simp_rw [← Finset.sum_smul, sum_neg_one_pow_length_sub_length, ite_smul, one_smul, zero_smul]
    simp

/-- Summing over refinements with sign `(-1)^ℓ(α)` is its own inverse. -/
theorem eq_sum_neg_one_pow_length_smul_of_eq_sum {M : Type*} [AddCommGroup M]
    {f g : Composition n → M} (β : Composition n)
    (h : ∀ β, f β = ∑ α : Composition n with β.boundaries ⊆ α.boundaries,
      (-1 : ℤ) ^ α.length • g α) :
    g β = ∑ α : Composition n with β.boundaries ⊆ α.boundaries,
      (-1 : ℤ) ^ α.length • f α := by
  have hinv := β.eq_sum_neg_one_pow_length_sub_length_smul_of_eq_sum h
  have hsigned := congrArg ((-1 : ℤ) ^ β.length • ·) hinv
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, Finset.smul_sum] at hsigned
  rw [hsigned]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hle := length_le_length_of_boundaries_subset (Finset.mem_filter.1 hα).2
  rw [smul_smul, ← pow_add, Nat.add_sub_of_le hle]

/-- A composition coarsens a concatenation exactly when each restriction coarsens
the corresponding piece. The cut itself need not be a boundary. -/
theorem boundaries_subset_append_iff {m : ℕ} {ε : Composition (m + n)}
    {α : Composition m} {β : Composition n} :
    ε.boundaries ⊆ (α.append β).boundaries ↔
      (restrictLeft ε).boundaries ⊆ α.boundaries ∧ (restrictRight ε).boundaries ⊆ β.boundaries := by
  refine ⟨fun hs ↦ ⟨boundaries_restrictLeft_subset hs, boundaries_restrictRight_subset hs⟩, ?_⟩
  rintro ⟨hl, hr⟩ j hj
  exact boundaries_append_subset_boundaries_append hl hr
    ((mem_boundaries_restrictLeft_append_restrictRight_iff _).mpr (Or.inl hj))

end Composition
