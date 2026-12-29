/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.ClosedCover
import TauCeti.Topology.MetricSpace.AsymptoticDimension.CoarseEmbedding
import TauCeti.Topology.MetricSpace.AsymptoticDimension.NormedSpace

/-!
# The covering theorem and the asymptotic dimension of the plane

The sets in Lebesgue's covering theorem have to be closed. The planar lattice has asymptotic
dimension `2`, and the Euclidean plane is not quasi-isometric to the line.
-/

open Function Metric Module Set

-- Closedness is needed: `(-∞, 1/2)` and `[1/2, ∞)` cover the segment `[0, 1]`, each of them misses
-- one of its endpoints, and they are disjoint.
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

-- The planar lattice has asymptotic dimension `2`.
example : asdim (ℤ × ℤ) = 2 := by
  rw [← (IsometryEquiv.piFinTwo fun _ ↦ ℤ).asdim_eq, asdim_pi_int]
  simp

-- The Euclidean plane is not quasi-isometric to the line.
example : ¬ QuasiIsometric (EuclideanSpace ℝ (Fin 2)) ℝ := by
  simp [quasiIsometric_iff_finrank_eq]
