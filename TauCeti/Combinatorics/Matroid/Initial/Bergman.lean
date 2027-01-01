/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Initial.Flag.Cone
public import TauCeti.Analysis.Convex.Cone.Intrinsic
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator

/-!
# The support of the flag cones of a matroid

The flag cones of a finite loopless matroid cover its nonnegative Bergman fan
(`Matroid.biUnion_flagCone_flatFlags`). Flags omitting the nonempty ground set cover
the minimum-zero boundary (`Matroid.biUnion_flagCone_flatFlags_ground_notMem`).

The positive expansion in
`Matroid.mem_bergmanFan_and_nonneg_and_support_subset_iff_exists_sum_indicator`
selects a unique flag even on intersections of cones
(`Matroid.existsUnique_flag_sum_indicator_of_mem_bergmanFan`).
Its members are the superlevel sets at attained positive values
(`IsChain.mem_iff_exists_pos_superlevel`), and its coefficients are unique
on this flag (`IsChain.eqOn_of_sum_indicator_eq`). This description applies also
to the natural number weights indexing the motivic zeta functions. The initial matroid
of such a weight is the flag initial matroid by `Matroid.initial_sum_indicator`. For real
weights this gives a partition into relative interiors of cones, with constant initial
matroid on each part.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Definitions 2.5–2.8 and Theorem 2.7.
-/

public section

open Set Function TauCeti

namespace Matroid

variable {α R : Type*} {M : Matroid α} [M.Finite] {w : α → R}

section Weights

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- A nonnegative Bergman weight supported on the ground set is a positive indicator sum
on a unique flag of nonempty flats. This applies in particular to natural number weights. -/
theorem existsUnique_flag_sum_indicator_of_mem_bergmanFan [ExistsAddOfLE R]
    (hw : w ∈ M.bergmanFan R) (hw₀ : 0 ≤ w) (hs : support w ⊆ M.E) :
    ∃! 𝓕 : Finset (Set α), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
      (∀ F ∈ 𝓕, F.Nonempty ∧ M.IsFlat F) ∧
      ∃ c : Set α → R, (∀ F ∈ 𝓕, 0 < c F) ∧ (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) = w := by
  obtain ⟨-, 𝓕, h𝓕, hF, c, hc, heq⟩ :=
    mem_bergmanFan_and_nonneg_and_support_subset_iff_exists_sum_indicator.mp ⟨hw, hw₀, hs⟩
  refine ⟨𝓕, ⟨h𝓕, hF, c, hc, heq⟩, ?_⟩
  rintro 𝓖 ⟨h𝓖, hG, d, hd, hdw⟩
  exact h𝓖.eq_of_sum_indicator_eq h𝓕 (fun G h ↦ (hG G h).1) (fun F h ↦ (hF F h).1)
    hd hc (hdw.trans heq.symm)

end Weights

section Real

variable {w : α → ℝ}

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

end Real

end Matroid
