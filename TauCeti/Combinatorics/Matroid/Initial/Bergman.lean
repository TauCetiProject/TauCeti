/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Initial.Flag
public import TauCeti.Analysis.Convex.Cone.Intrinsic
public import TauCeti.Algebra.Order.BigOperators.Sum.Indicator

/-!
# The support of the flag cones of a matroid

For a finite loopless matroid, the cones spanned by indicators of flags of nonempty flats
cover exactly the nonnegative part of the Bergman fan. The flags omitting the ground set
cover exactly the weights with minimum coordinate zero on a nonempty ground set.
Weights are functions on the ambient type, extended by zero off the ground set.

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

open Set Function

namespace Matroid

variable {α R : Type*} {M : Matroid α} [M.Finite] {w : α → R}

section Weights

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- A positive indicator sum along a chain of ground-set subsets lies in the Bergman fan
exactly when the matroid is loopless and every member of the chain is a flat. -/
theorem sum_indicator_mem_bergmanFan_iff {𝓕 : Finset (Set α)} {c : Set α → R}
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hE : ∀ F ∈ 𝓕, F ⊆ M.E)
    (hc : ∀ F ∈ 𝓕, 0 < c F) :
    (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) ∈ M.bergmanFan R ↔
      M.Loopless ∧ ∀ F ∈ 𝓕, M.IsFlat F := by
  rw [bergmanFan_def, mem_ofPred_eq, initial_sum_indicator h𝓕 hc, flagInitial_loopless_iff h𝓕 hE]

/-- Nonnegative Bergman weights supported on the ground set have positive expansions on
flags of nonempty flats. The empty flag represents zero. The expansion criterion also detects
loops, since a matroid with a loop has no Bergman weights. -/
theorem mem_bergmanFan_and_nonneg_and_support_subset_iff_exists_sum_indicator [ExistsAddOfLE R] :
    w ∈ M.bergmanFan R ∧ 0 ≤ w ∧ support w ⊆ M.E ↔
      M.Loopless ∧ ∃ 𝓕 : Finset (Set α), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
        (∀ F ∈ 𝓕, F.Nonempty ∧ M.IsFlat F) ∧
        ∃ c : Set α → R, (∀ F ∈ 𝓕, 0 < c F) ∧ (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) = w := by
  constructor
  · rintro ⟨hw, hw₀, hs⟩
    obtain ⟨𝓕, h𝓕, hmem, c, hc, heq⟩ :=
      ((M.ground_finite.subset hs).image w).exists_sum_indicator_superlevel hw₀
    have hF (F) (h : F ∈ 𝓕) : F.Nonempty ∧ F ⊆ M.E := by
      obtain ⟨e, he, rfl⟩ := (hmem F).1 h
      exact ⟨⟨e, le_rfl⟩, fun x hx ↦ hs (he.trans_le hx).ne'⟩
    rw [← heq, sum_indicator_mem_bergmanFan_iff h𝓕 (fun F h ↦ (hF F h).2) hc] at hw
    exact ⟨hw.1, 𝓕, h𝓕, fun F h ↦ ⟨(hF F h).1, hw.2 F h⟩, c, hc, heq⟩
  · rintro ⟨hM, 𝓕, h𝓕, hF, c, hc, rfl⟩
    have hE := fun F h ↦ (hF F h).2.subset_ground
    refine ⟨(sum_indicator_mem_bergmanFan_iff h𝓕 hE hc).mpr ⟨hM, fun F h ↦ (hF F h).2⟩, ?_, ?_⟩
    · intro e
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun F h ↦ indicator_nonneg (fun _ _ ↦ (hc F h).le) e
    · intro e he
      obtain ⟨F, hF, heF⟩ := (Finset.sum_indicator_apply_ne_zero_iff (t := fun F ↦ F) hc).mp he
      exact hE F hF heF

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

section Cones

variable [Semiring R] [LinearOrder R] [IsOrderedRing R] [IsOrderedCancelAddMonoid R]
  [ExistsAddOfLE R] [M.Loopless]

/-- **Support of the flag cones.** The union of the cones of flags of nonempty flats of a
loopless matroid is its nonnegative Bergman fan, with weights extended by zero. -/
theorem mem_bergmanFan_and_nonneg_and_support_subset_iff_exists_mem_indicatorCone :
    w ∈ M.bergmanFan R ∧ 0 ≤ w ∧ support w ⊆ M.E ↔
      ∃ 𝓕 : Finset (Set α), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
        (∀ F ∈ 𝓕, F.Nonempty ∧ M.IsFlat F) ∧ w ∈ 𝓕.indicatorCone R := by
  rw [mem_bergmanFan_and_nonneg_and_support_subset_iff_exists_sum_indicator,
    and_iff_right (inferInstance : M.Loopless)]
  simp only [Finset.mem_indicatorCone_iff]
  constructor
  · rintro ⟨𝓕, h𝓕, hF, hc⟩
    exact ⟨𝓕, h𝓕, hF, 𝓕, Finset.Subset.refl _, hc⟩
  · rintro ⟨𝓕, h𝓕, hF, 𝓖, hsub, hc⟩
    exact ⟨𝓖, h𝓕.mono (Finset.coe_subset.mpr hsub), fun G h ↦ hF G (hsub h), hc⟩

/-- **Support of the proper flag cones.** On a nonempty ground set, the minimum-zero part
of the nonnegative Bergman fan is the union over flags omitting the ground set. -/
theorem mem_bergmanFan_and_nonneg_and_support_subset_and_exists_eq_zero_iff_exists_mem_indicatorCone
    (hE : M.E.Nonempty) :
    (w ∈ M.bergmanFan R ∧ 0 ≤ w ∧ support w ⊆ M.E) ∧ (∃ e ∈ M.E, w e = 0) ↔
      ∃ 𝓕 : Finset (Set α), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
        (∀ F ∈ 𝓕, F.Nonempty ∧ M.IsFlat F) ∧ M.E ∉ 𝓕 ∧ w ∈ 𝓕.indicatorCone R := by
  constructor
  · rintro ⟨hw, e, he, he₀⟩
    obtain ⟨-, 𝓕, h𝓕, hF, c, hc, heq⟩ :=
      mem_bergmanFan_and_nonneg_and_support_subset_iff_exists_sum_indicator.mp hw
    refine ⟨𝓕, h𝓕, hF, ?_, Finset.mem_indicatorCone_iff.mpr
      ⟨𝓕, Finset.Subset.refl _, c, hc, heq⟩⟩
    have hsub := fun F h ↦ (hF F h).2.subset_ground
    intro htop
    exact (h𝓕.forall_sum_indicator_apply_ne_zero_iff hE hsub hc).mpr htop e he
      ((congrFun heq e).trans he₀)
  · rintro ⟨𝓕, h𝓕, hF, htop, hw⟩
    have h :=
      mem_bergmanFan_and_nonneg_and_support_subset_iff_exists_mem_indicatorCone.mpr
        ⟨𝓕, h𝓕, hF, hw⟩
    refine ⟨h, ?_⟩
    obtain ⟨𝓖, hsub, c, hc, rfl⟩ := Finset.mem_indicatorCone_iff.mp hw
    have h𝓖 := h𝓕.mono (Finset.coe_subset.mpr hsub)
    have hE' := fun G h ↦ (hF G (hsub h)).2.subset_ground
    have hz := (h𝓖.forall_sum_indicator_apply_ne_zero_iff hE hE' hc).not.mpr
      (fun h ↦ htop (hsub h))
    push Not at hz
    exact hz

end Cones

section Real

variable {w : α → ℝ}

/-- The initial matroid is constant on the relative interior of each flag cone. This holds
even for a matroid with loops, and for a chain of sets that need not be flats. -/
theorem initial_eq_flagInitial_of_mem_intrinsicInterior {𝓕 : Finset (Set α)}
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hw : w ∈ intrinsicInterior ℝ (𝓕.indicatorCone ℝ : Set (α → ℝ))) :
    M.initial w = M.flagInitial 𝓕 := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_intrinsicInterior_indicatorCone_iff.mp hw
  exact initial_sum_indicator h𝓕 hc

/-- Every nonnegative Bergman weight supported on the ground set lies in the relative
interior of the cone of a unique flag of nonempty flats. -/
theorem existsUnique_flag_of_mem_bergmanFan (hw : w ∈ M.bergmanFan ℝ)
    (hw₀ : 0 ≤ w) (hs : support w ⊆ M.E) :
    ∃! 𝓕 : Finset (Set α), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
      (∀ F ∈ 𝓕, F.Nonempty ∧ M.IsFlat F) ∧
      w ∈ intrinsicInterior ℝ (𝓕.indicatorCone ℝ : Set (α → ℝ)) := by
  simp only [Finset.mem_intrinsicInterior_indicatorCone_iff]
  exact existsUnique_flag_sum_indicator_of_mem_bergmanFan hw hw₀ hs

end Real

end Matroid
