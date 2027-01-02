/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Convex.ClosedCover

/-!
# Closedness in Lebesgue's covering theorem

The sets in Lebesgue's covering theorem have to be closed: two disjoint intervals, one of them not
closed, cover a segment, and each of them misses an endpoint.
-/

open Function Set

-- Closedness is needed in `TauCeti.exists_injective_forall_mem_of_convexHull_subset_iUnion`:
-- `(-∞, 1/2)` and `[1/2, ∞)` cover the segment `[0, 1]`, each of them misses one of its endpoints,
-- and they are disjoint.
example : ∃ C : Fin 2 → Set ℝ, convexHull ℝ (range ![(0 : ℝ), 1]) ⊆ ⋃ j, C j ∧
    (∀ j, ∃ i, Disjoint (C j) (convexHull ℝ (![(0 : ℝ), 1] '' {i}ᶜ))) ∧
      ¬ ∃ x, ∃ j : Fin 2 → Fin 2, Injective j ∧ ∀ i, x ∈ C (j i) := by
  have h₀ : ({0}ᶜ : Set (Fin 2)) = {1} := by ext i; fin_cases i <;> simp
  have h₁ : ({1}ᶜ : Set (Fin 2)) = {0} := by ext i; fin_cases i <;> simp
  refine ⟨![Iio (1 / 2), Ici (1 / 2)], fun x _ ↦ ?_, ?_, ?_⟩
  · simpa [Fin.exists_fin_two] using lt_or_ge x (1 / 2)
  · refine Fin.forall_fin_two.2 ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩
    · rw [h₀]
      norm_num
    · rw [h₁]
      norm_num
  · rintro ⟨x, j, hj, hx⟩
    have hsurj := Finite.surjective_of_injective hj
    obtain ⟨a, ha⟩ := hsurj 0
    obtain ⟨b, hb⟩ := hsurj 1
    have hxa := hx a
    have hxb := hx b
    rw [ha] at hxa
    rw [hb] at hxb
    exact (mem_Iio.1 hxa).not_ge hxb
