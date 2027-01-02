/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Initial.Flag.Cone
public import TauCeti.Analysis.Convex.Cone.Intrinsic

/-!
# Relative interiors of matroid flag cones

For a finite loopless matroid, the relative interiors of the cones of flags of nonempty
flats partition the nonnegative Bergman weights supported on the ground set
(`Matroid.existsUnique_flag_of_mem_bergmanFan`). The initial matroid is constant on
each relative interior, even for matroids with loops
(`Matroid.initial_eq_flagInitial_of_mem_intrinsicInterior`).

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Definitions 2.5–2.8 and Theorem 2.7.
-/

public section

open Set Function TauCeti

namespace Matroid

variable {α : Type*} {M : Matroid α} [M.Finite] {w : α → ℝ}

/-- The initial matroid is constant on the relative interior of each flag cone. This holds
even for a matroid with loops, and for a chain of sets that need not be flats. -/
theorem initial_eq_flagInitial_of_mem_intrinsicInterior {𝓕 : Finset (Set α)}
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hw : w ∈ intrinsicInterior ℝ (flagCone ℝ 𝓕 : Set (α → ℝ))) :
    M.initial w = M.flagInitial 𝓕 := by
  obtain ⟨c, hc, rfl⟩ := mem_intrinsicInterior_flagCone_iff.mp hw
  exact initial_sum_indicator h𝓕 hc

/-- Every nonnegative Bergman weight supported on the ground set lies in the relative
interior of the cone of a unique flag of nonempty flats. -/
theorem existsUnique_flag_of_mem_bergmanFan (hw : w ∈ M.bergmanFan ℝ)
    (hw₀ : 0 ≤ w) (hs : support w ⊆ M.E) :
    ∃! 𝓕 : Finset (Set α), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
      (∀ F ∈ 𝓕, F.Nonempty ∧ M.IsFlat F) ∧
      w ∈ intrinsicInterior ℝ (flagCone ℝ 𝓕 : Set (α → ℝ)) := by
  simp only [mem_intrinsicInterior_flagCone_iff]
  exact existsUnique_flag_sum_indicator_of_mem_bergmanFan hw hw₀ hs

end Matroid
