/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition
import Mathlib.Algebra.Module.BigOperators
import TauCeti.Algebra.Ring.Parity

/-!
# Sums over composition refinements

A double sum over successive refinements can be interchanged
(`Composition.sum_sum_boundaries_superset_comm`).

Summing a function over the refinements `α` of each composition with sign
`(-1)^ℓ(α)` is an involution (`Composition.inversion_sum_refinements`).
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

/-- Summing over refinements with sign `(-1)^ℓ(α)` is its own inverse. -/
theorem inversion_sum_refinements {M : Type*} [AddCommGroup M] {f g : Composition n → M}
    (β : Composition n) (h : ∀ β, f β = ∑ α : Composition n with β.boundaries ⊆ α.boundaries,
      (-1 : ℤ) ^ α.length • g α) :
    g β = ∑ α : Composition n with β.boundaries ⊆ α.boundaries,
      (-1 : ℤ) ^ α.length • f α := by
  simp_rw [h, Finset.smul_sum]
  rw [sum_sum_boundaries_superset_comm]
  -- The two signs combine to the Möbius sign of the interval from `α` to `γ`.
  have hinner (γ : Composition n) :
      ∑ α : Composition n with β.boundaries ⊆ α.boundaries ∧ α.boundaries ⊆ γ.boundaries,
        (-1 : ℤ) ^ α.length • ((-1 : ℤ) ^ γ.length • g γ) =
      if β = γ then g γ else 0 := by
    rw [← one_smul ℤ (g γ), ← ite_zero_smul, ← sum_neg_one_pow_length_sub_length_right,
      Finset.sum_smul]
    simp only [one_smul]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hle := length_le_length_of_boundaries_subset (Finset.mem_filter.1 hα).2.2
    rw [smul_smul, ← pow_add, TauCeti.neg_one_pow_add_eq_sub hle]
  simp [Finset.sum_congr rfl fun γ _ ↦ hinner γ]

end Composition
