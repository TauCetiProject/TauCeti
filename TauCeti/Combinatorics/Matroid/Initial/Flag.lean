/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Initial
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator
import TauCeti.Order.Chain

/-!
# Initial matroids of flags

For a chain `𝓕` of subsets of the ground set of a matroid `M` of finite rank (for instance a flag
of flats) and positive coefficients `c`, the bases of maximum weight `w = ∑_{F ∈ 𝓕} c_F 1_F` are
exactly the bases `B` of `M` such that `B ∩ F` is a basis of `F` for every `F ∈ 𝓕`
(`Matroid.isMaxWeightBase_sum_indicator_iff`, in `TauCeti.Combinatorics.Matroid.MaxWeightBase`).
The coefficients may lie in any partially ordered cancellative additive monoid.

The initial matroid `M_w` is defined when the ground set of `M` is finite and the weights are
linearly ordered. By the above it depends only on the chain and not on the positive coefficients
(`Matroid.initial_sum_indicator`), and we call it `Matroid.flagInitial`. As for every initial
matroid, its ground set is that of `M`, loops included. For real-valued weights, the weights
`∑_{F ∈ 𝓕} c_F 1_F` with positive coefficients form the relative interior of the cone spanned by
the indicators of the members of `𝓕`.

The members of `𝓕` need not lie in the ground set if "a basis of `F`" is replaced by "a maximal
independent subset of `F`", Mathlib's `Matroid.IsBasis'`.

## Main definitions

* `Matroid.flagInitial M 𝓕`: for `M` with finite ground set, the initial matroid of the weight
  `∑_{F ∈ 𝓕} 1_F`.

## Main results

* `Matroid.flagInitial_isBase_iff`, `Matroid.flagInitial_isBase_iff_isBasis'`: the bases of the
  flag initial matroid are the bases adapted to the chain `𝓕`.
* `Matroid.initial_sum_indicator`: if the ground set is finite, `M_w = M.flagInitial 𝓕` for every
  such weight with positive coefficients.
* `Matroid.flagInitial_loops`, `Matroid.flagInitial_loopless_iff`: the loops are the original loops
  and the elements spanned by a member that omits them. For a loopless matroid the
  chains of ground-set subsets giving loopless initial matroids are precisely the flags of flats.

## References

* F. Ardila and C. Klivans, *The Bergman complex of a matroid and phylogenetic trees*,
  Proposition 1: the bases of the initial matroid of a flag and its independence of the
  coefficients, stated here for bases of maximum weight.
* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Definitions 2.5–2.8 and Proposition 2.9.
-/

public section

open Set

namespace Matroid

variable {α R : Type*} {M : Matroid α} {B : Set α} {𝓕 : Finset (Set α)}

section FlagInitial

/-- The flag initial matroid `M_𝓕` of a matroid `M` with finite ground set: the initial matroid of
the weight `∑_{F ∈ 𝓕} 1_F`. For a chain `𝓕` of sets, it is the initial matroid of every weight
`∑_{F ∈ 𝓕} c_F 1_F` with positive coefficients (`Matroid.initial_sum_indicator`). It retains every
element of the ground set, loops included. -/
noncomputable def flagInitial (M : Matroid α) [M.Finite] (𝓕 : Finset (Set α)) : Matroid α :=
  M.initial (∑ F ∈ 𝓕, F.indicator 1 : α → ℕ)

theorem flagInitial_def (M : Matroid α) [M.Finite] (𝓕 : Finset (Set α)) :
    M.flagInitial 𝓕 = M.initial (∑ F ∈ 𝓕, F.indicator 1 : α → ℕ) := (rfl)

variable [M.Finite]

/-- The flag initial matroid has the ground set of `M`. -/
@[simp] theorem flagInitial_ground (𝓕 : Finset (Set α)) : (M.flagInitial 𝓕).E = M.E :=
  initial_ground M _

instance flagInitial_finite (𝓕 : Finset (Set α)) : (M.flagInitial 𝓕).Finite :=
  ⟨by simpa using M.ground_finite⟩

/-- The bases of the flag initial matroid of a chain `𝓕` of sets are the bases `B` of `M` such that
`B ∩ F` is a maximal independent subset of `F` for every `F ∈ 𝓕`. -/
theorem flagInitial_isBase_iff_isBasis' (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) :
    (M.flagInitial 𝓕).IsBase B ↔ M.IsBase B ∧ ∀ F ∈ 𝓕, M.IsBasis' (B ∩ F) F := by
  rw [flagInitial_def, initial_isBase_iff]
  exact isMaxWeightBase_sum_indicator_iff_isBasis' h𝓕 fun _ _ ↦ Nat.one_pos

/-- For a chain `𝓕` of subsets of the ground set, the bases of the flag initial matroid are the
bases `B` of `M` such that `B ∩ F` is a basis of `F` for every `F ∈ 𝓕`. -/
theorem flagInitial_isBase_iff (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hE : ∀ F ∈ 𝓕, F ⊆ M.E) :
    (M.flagInitial 𝓕).IsBase B ↔ M.IsBase B ∧ ∀ F ∈ 𝓕, M.IsBasis (B ∩ F) F := by
  rw [flagInitial_def, initial_isBase_iff]
  exact isMaxWeightBase_sum_indicator_iff h𝓕 hE fun _ _ ↦ Nat.one_pos

/-- The flag initial matroid of the empty flag is `M`. -/
@[simp] theorem flagInitial_empty : M.flagInitial ∅ = M := by
  rw [flagInitial_def, Finset.sum_empty]
  exact initial_const M 0

/-- Adjoining the ground set to the family leaves its initial matroid unchanged. -/
@[simp] theorem flagInitial_insert_ground [DecidableEq (Set α)] (𝓕 : Finset (Set α)) :
    M.flagInitial (insert M.E 𝓕) = M.flagInitial 𝓕 := by
  by_cases h : M.E ∈ 𝓕
  · rw [Finset.insert_eq_of_mem h]
  rw [flagInitial_def, flagInitial_def, Finset.sum_insert h]
  exact initial_congr fun e he f hf ↦ by simp [he, hf]

/-- The loops of the flag initial matroid are the original loops together with all elements
spanned by a member of the flag that does not contain them. -/
theorem flagInitial_loops (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) :
    (M.flagInitial 𝓕).loops = M.loops ∪ ⋃ G ∈ 𝓕, M.closure G \ G := by
  rw [flagInitial_def]
  set w := (∑ F ∈ 𝓕, F.indicator 1 : α → ℕ)
  ext e
  -- The elements heavier than e form the largest member omitting e, or the empty set.
  let S := {F ∈ (𝓕 : Set (Set α)) | e ∉ F}
  have hw (x : α) : w x ≤ w e ↔ ∀ F ∈ 𝓕, x ∈ F → e ∈ F :=
    h𝓕.sum_indicator_apply_le_iff (c := fun _ ↦ 1) fun _ _ ↦ Nat.one_pos
  have hgt : {x | w e < w x} = ⋃₀ S := by
    ext x
    simp only [mem_ofPred_eq, ← not_le, hw, not_forall, mem_sUnion, S]
    grind
  have hloop (he : e ∈ M.E) : e ∈ (M.initial w).loops ↔ e ∈ M.closure (⋃₀ S) := by
    rw [← isLoop_iff, ← not_isNonloop_iff (by simpa using he), initial_isNonloop_iff,
      and_iff_right he, hgt, not_not]
  constructor
  · intro he
    have hcl := (hloop (by simpa using (M.initial w).loops_subset_ground he)).1 he
    rcases S.eq_empty_or_nonempty with h | h
    · exact Or.inl (by simpa [h, closure_empty] using hcl)
    have hc : IsChain (· ⊆ ·) S := h𝓕.mono fun _ hF ↦ hF.1
    obtain ⟨G, hG⟩ := hc.exists_isGreatest (𝓕.finite_toSet.sep _) h
    rw [← Set.sSup_eq_sUnion, hG.isLUB.sSup_eq] at hcl
    exact Or.inr (mem_iUnion₂.2 ⟨G, hG.1.1, hcl, hG.1.2⟩)
  · rintro (he | he)
    · exact isLoop_iff.1 ((isLoop_iff.2 he).initial w)
    obtain ⟨G, hG, hcl, hn⟩ := mem_iUnion₂.1 he
    apply (hloop (M.closure_subset_ground G hcl)).2
    exact M.closure_subset_closure (subset_sUnion_of_mem (S := S) ⟨hG, hn⟩) hcl

/-- A flag gives a loopless initial matroid exactly when the matroid is loopless and all
members of the flag are flats. -/
theorem flagInitial_loopless_iff (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hE : ∀ F ∈ 𝓕, F ⊆ M.E) :
    (M.flagInitial 𝓕).Loopless ↔ M.Loopless ∧ ∀ F ∈ 𝓕, M.IsFlat F := by
  rw [loopless_iff, flagInitial_loops h𝓕, loopless_iff]
  simp only [union_empty_iff, iUnion_eq_empty, sdiff_eq_empty, isFlat_iff_closure_eq]
  exact and_congr_right fun _ ↦ forall₂_congr fun F hF ↦
    ⟨fun h ↦ h.antisymm (M.subset_closure F (hE F hF)), Eq.subset⟩

end FlagInitial

section LinearOrder

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R] {c : Set α → R}
  [M.Finite]

/-- **The initial matroid of a flag weight depends only on the flag.** Let `M` have finite ground
set. For a chain `𝓕` of sets, every weight `∑_{F ∈ 𝓕} c_F 1_F` with positive coefficients has the
initial matroid `M.flagInitial 𝓕`. For real-valued weights, these are the weights in the relative
interior of the cone spanned by the indicators of the members of `𝓕`. -/
theorem initial_sum_indicator (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hc : ∀ F ∈ 𝓕, 0 < c F) :
    M.initial (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) = M.flagInitial 𝓕 := by
  refine ext_isBase (by simp) fun B _ ↦ ?_
  rw [initial_isBase_iff, isMaxWeightBase_sum_indicator_iff_isBasis' h𝓕 hc,
    flagInitial_isBase_iff_isBasis' h𝓕]

end LinearOrder

end Matroid
