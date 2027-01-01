/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Flat.Lattice
import TauCeti.Combinatorics.Matroid.Flat.Interval
import TauCeti.Order.Chain

/-!
# Flags of flats of a matroid

Let `M` be a matroid with finite ground set `E`. A flag of flats of `M` is a chain of flats, none of
which is the minimal flat, the set of loops. The empty chain is a flag, and `E` may be a member. The
flags of flats form a finite set (`Matroid.flatFlags`). They index the flag expansions of the
motivic zeta functions of `M`, and for loopless `M` their flag cones make up the nonnegative part
of its Bergman fan (the nonnegative weights supported in `E` whose initial matroid is loopless).

## Main definitions

* `Matroid.flatFlags`: the finite set of chains of flats other than the minimal flat.

## Main results

* `Matroid.mem_flatFlags_restrict`: the flags of flats of the restriction to a flat `F` are the
  flags of flats of `M` with members contained in `F`.
* `Matroid.insert_ground_mem_flatFlags`: adding `E` to a flag of flats gives a flag of flats.
* `Matroid.sum_flatFlags_ground_mem_eq_add_sum_Ioo`: a sum over the flags containing `E`, sorted by
  their second greatest member.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1.
-/

public section

open Finset

namespace Matroid

variable {α : Type*} (M : Matroid α) [M.Finite]

open Classical in
/-- The flags of flats of a matroid `M` with finite ground set: the finite set of all chains of
flats of `M` other than the minimal flat `M.loops`. The empty chain is included, and the ground set
may be a member. -/
noncomputable def flatFlags : Finset (Finset (Set α)) :=
  {𝓕 ∈ M.ground_finite.finite_subsets.toFinset.powerset |
    IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧ ∀ F ∈ 𝓕, M.IsFlat F ∧ F ≠ M.loops}

variable {M} in
@[simp] theorem mem_flatFlags {𝓕 : Finset (Set α)} :
    𝓕 ∈ M.flatFlags ↔
      IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧ ∀ F ∈ 𝓕, M.IsFlat F ∧ F ≠ M.loops := by
  simp only [flatFlags, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun h F hF ↦ by simpa using (h.2 F hF).1.subset_ground

variable {M} in
/-- The flags of flats of the restriction to a flat `F` are the flags of flats of `M` whose members
are contained in `F`. -/
theorem mem_flatFlags_restrict {F : Set α} (hF : M.IsFlat F) [(M ↾ F).Finite]
    {𝓕 : Finset (Set α)} : 𝓕 ∈ (M ↾ F).flatFlags ↔ 𝓕 ∈ M.flatFlags ∧ ∀ G ∈ 𝓕, G ⊆ F := by
  simp only [mem_flatFlags, hF.isFlat_restrict_iff, restrict_loops_eq hF.subset_ground,
    Set.inter_eq_left.2 hF.loops_subset]
  grind

theorem empty_mem_flatFlags : ∅ ∈ M.flatFlags := by
  simp

/-- Adding the ground set `E` to a flag of flats gives a flag of flats, unless `E` is the minimal
flat. -/
theorem insert_ground_mem_flatFlags [DecidableEq (Set α)] (hE : M.loops ≠ M.E)
    {𝓕 : Finset (Set α)} (h𝓕 : 𝓕 ∈ M.flatFlags) : insert M.E 𝓕 ∈ M.flatFlags := by
  obtain ⟨hchain, hflat⟩ := mem_flatFlags.1 h𝓕
  refine mem_flatFlags.2 ⟨?_, forall_mem_insert _ _ _ |>.2 ⟨⟨M.ground_isFlat, hE.symm⟩, hflat⟩⟩
  rw [coe_insert]
  exact hchain.insert fun G hG _ ↦ Or.inr (hflat G hG).1.subset_ground

variable {M} in
/-- Removing the ground set `E` from a flag of flats other than `{E}` that contains it leaves a flag
of flats whose greatest member lies strictly between the minimal flat and `E`. -/
private theorem erase_ground_mem_flatFlags [DecidableEq (Set α)] {𝓕 : Finset (Set α)}
    (h𝓕 : 𝓕 ∈ M.flatFlags) (htop : M.E ∈ 𝓕) (hne : 𝓕 ≠ {M.E}) :
    𝓕.erase M.E ∈ M.flatFlags ∧
      ∃ F ∈ Ioo (⊥ : M.Flat) ⊤, IsGreatest (𝓕.erase M.E : Set (Set α)) F := by
  obtain ⟨hchain, hflat⟩ := mem_flatFlags.1 h𝓕
  have hchain' : IsChain (· ⊆ ·) ((𝓕.erase M.E : Finset (Set α)) : Set (Set α)) :=
    hchain.mono (by simp)
  have hne' : (𝓕.erase M.E).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at h
    grind
  obtain ⟨F, hF⟩ : ∃ F, IsGreatest ((𝓕.erase M.E : Finset (Set α)) : Set (Set α)) F :=
    IsChain.exists_isGreatest hchain' (finite_toSet _) hne'
  have hF𝓕 := mem_erase.1 (mem_coe.1 hF.1)
  obtain ⟨hFflat, hFne⟩ := hflat F hF𝓕.2
  obtain ⟨F, rfl⟩ : ∃ F' : M.Flat, (F' : Set α) = F := ⟨⟨F, hFflat⟩, Flat.coe_mk F hFflat⟩
  exact ⟨mem_flatFlags.2 ⟨hchain', fun G hG ↦ hflat G (mem_of_mem_erase hG)⟩, F,
    Flat.mem_Ioo_bot_top_iff.2 ⟨hFne, hF𝓕.1⟩, hF⟩

/-- **Flags containing the ground set, by their second greatest member.** If the ground set `E` is
not the minimal flat, the sum of `t` over the flags of flats of `M` containing `E` is `t {E}` plus
the sum of `t (𝓖 ∪ {E})` over the flats `F` strictly between the minimal flat and `E` and the flags
`𝓖` of flats of `M|F` containing `F`. -/
theorem sum_flatFlags_ground_mem_eq_add_sum_Ioo [DecidableEq (Set α)] (hE : M.loops ≠ M.E)
    {β : Type*} [AddCommMonoid β] (t : Finset (Set α) → β) :
    ∑ 𝓕 ∈ M.flatFlags with M.E ∈ 𝓕, t 𝓕 = t {M.E} +
      ∑ F ∈ Ioo (⊥ : M.Flat) ⊤, ∑ 𝓖 ∈ (M ↾ (F : Set α)).flatFlags with (F : Set α) ∈ 𝓖,
        t (insert M.E 𝓖) := by
  have hmem (F : M.Flat) (𝓖 : Finset (Set α)) :
      𝓖 ∈ {𝓖 ∈ (M ↾ (F : Set α)).flatFlags | (F : Set α) ∈ 𝓖} ↔
        𝓖 ∈ M.flatFlags ∧ IsGreatest (𝓖 : Set (Set α)) F := by
    simp only [mem_filter, mem_flatFlags_restrict F.isFlat, IsGreatest, mem_upperBounds, mem_coe]
    tauto
  have hEmem : {M.E} ∈ {𝓕 ∈ M.flatFlags | M.E ∈ 𝓕} := by simp [hE.symm, M.ground_isFlat]
  have hnot {F : M.Flat} (hF : F ∈ Ioo ⊥ ⊤) {𝓖 : Finset (Set α)}
      (h : IsGreatest (𝓖 : Set (Set α)) F) : M.E ∉ 𝓖 := fun h' ↦
    (Flat.mem_Ioo_bot_top_iff.1 hF).2 (F.coe_subset_ground.antisymm (h.2 h'))
  rw [← add_sum_erase _ _ hEmem, sum_sigma']
  congr 1
  symm
  refine sum_bij (fun p _ ↦ insert M.E p.2) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨F, 𝓖⟩ hp
    obtain ⟨hF, h𝓖⟩ := mem_sigma.1 hp
    obtain ⟨hflag, hg⟩ := (hmem F 𝓖).1 h𝓖
    refine mem_erase.2 ⟨fun h ↦ hnot hF hg ?_, mem_filter.2
      ⟨M.insert_ground_mem_flatFlags hE hflag, mem_insert_self _ _⟩⟩
    have : (F : Set α) = M.E := mem_singleton.1 (h ▸ mem_insert_of_mem (mem_coe.1 hg.1))
    exact this ▸ mem_coe.1 hg.1
  · rintro ⟨F, 𝓖⟩ hp ⟨F', 𝓖'⟩ hp' h
    obtain ⟨hF, h𝓖⟩ := mem_sigma.1 hp
    obtain ⟨hF', h𝓖'⟩ := mem_sigma.1 hp'
    have hg := ((hmem F 𝓖).1 h𝓖).2
    have hg' := ((hmem F' 𝓖').1 h𝓖').2
    obtain rfl : 𝓖 = 𝓖' := by
      rw [← erase_insert (hnot hF hg), ← erase_insert (hnot hF' hg'), h]
    obtain rfl : F = F' := SetLike.coe_injective (hg.unique hg')
    rfl
  · intro 𝓕 h𝓕
    obtain ⟨hne, h𝓕⟩ := mem_erase.1 h𝓕
    obtain ⟨hflag, htop⟩ := mem_filter.1 h𝓕
    obtain ⟨hflag', F, hF, hg⟩ := erase_ground_mem_flatFlags hflag htop hne
    exact ⟨⟨F, 𝓕.erase M.E⟩, mem_sigma.2 ⟨hF, (hmem F _).2 ⟨hflag', hg⟩⟩, insert_erase htop⟩

end Matroid
