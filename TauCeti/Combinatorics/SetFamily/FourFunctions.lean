/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed FKG and Holley inequalities

The finite distributive-lattice inequalities `TauCeti.fkg_of_monotone` and
`TauCeti.holley_of_monotone` extend Mathlib's `fkg` and `holley` to monotone test functions
of either sign, by shifting them by constants.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018,
  Theorems 4.4 and 4.11, pp. 60 and 63.
-/

public section

open Finset

namespace TauCeti

section Signed

variable {α β : Type*} [DistribLattice α] [Fintype α]
  [CommRing β] [LinearOrder β] [IsStrictOrderedRing β] {μ f g : α → β}

/-- **The FKG inequality** for monotone functions of either sign: Mathlib's `fkg` without the
hypotheses `0 ≤ f` and `0 ≤ g`. -/
theorem fkg_of_monotone (hμ₀ : 0 ≤ μ) (hf : Monotone f) (hg : Monotone g)
    (hμ : ∀ a b, μ a * μ b ≤ μ (a ⊓ b) * μ (a ⊔ b)) :
    (∑ a, μ a * f a) * ∑ a, μ a * g a ≤ (∑ a, μ a) * ∑ a, μ a * (f a * g a) := by
  have hc (u : α → β) (a : α) : 0 ≤ u a + ∑ b, |u b| := by
    have := single_le_sum (f := fun b ↦ |u b|) (fun _ _ ↦ abs_nonneg _) (mem_univ a)
    linarith [neg_abs_le (u a)]
  have key := fkg (fun a ↦ f a + ∑ b, |f b|) (fun a ↦ g a + ∑ b, |g b|) μ hμ₀ (hc f)
    (hc g) (hf.add_const _) (hg.add_const _) hμ
  have h1 (u : α → β) (c : β) : ∑ a, μ a * (u a + c) = ∑ a, μ a * u a + (∑ a, μ a) * c := by
    simp only [mul_add, sum_add_distrib, sum_mul]
  have h2 (c d : β) : ∑ a, μ a * ((f a + c) * (g a + d)) =
      ∑ a, μ a * (f a * g a) + d * ∑ a, μ a * f a + c * ∑ a, μ a * g a + c * d * ∑ a, μ a := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  rw [h1, h1, h2] at key
  linarith

/-- **The Holley inequality** for a monotone function of either sign: Mathlib's `holley`
without the hypothesis `0 ≤ μ`. -/
theorem holley_of_monotone (hf : 0 ≤ f) (hg : 0 ≤ g) (hμ : Monotone μ)
    (hfg : ∑ a, f a = ∑ a, g a) (h : ∀ a b, f a * g b ≤ f (a ⊓ b) * g (a ⊔ b)) :
    ∑ a, μ a * f a ≤ ∑ a, μ a * g a := by
  have hc (a : α) : 0 ≤ μ a + ∑ b, |μ b| := by
    have := single_le_sum (f := fun b ↦ |μ b|) (fun _ _ ↦ abs_nonneg _) (mem_univ a)
    linarith [neg_abs_le (μ a)]
  have key := holley f g (fun a ↦ μ a + ∑ b, |μ b|) hc hf hg (hμ.add_const _) hfg h
  simp only [add_mul, sum_add_distrib, ← mul_sum, hfg] at key
  linarith

end Signed

end TauCeti
