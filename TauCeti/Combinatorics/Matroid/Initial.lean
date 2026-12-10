/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Loop
public import TauCeti.Combinatorics.Matroid.MaxWeightBase

/-!
# Initial matroids

Let `M` be a matroid with finite ground set and `w : α → R` a weight with values in a linearly
ordered cancellative commutative monoid, such as `ℤ`. The bases of `M` of maximum weight
`∑ᶠ e ∈ B, w e` are the bases of a matroid `M.initial w` on the same ground set, the *initial
matroid* of `M` at `w`. Every element of `M.E` lying in no base of maximum weight is a loop of
`M.initial w`; in particular the loops of `M` remain loops.

Initial matroids at integer weights are the building blocks of the motivic zeta function of a
matroid, a sum over weights `w` of terms built from the characteristic polynomial of
`M.initial w`, and the weights at which the initial matroid is loopless form the Bergman fan of
`M`. This file constructs the initial matroid and shows that it depends only on the order that
`w` induces on `M.E`, so that it is unchanged by adding a constant to `w`, and that
`M.initial w` is loopless exactly when every upper level set of `w` is a flat of `M`.

## Main declarations

* `Matroid.initial`: the initial matroid of `M` at `w`.
* `Matroid.initial_isBase_iff`: the bases of `M.initial w` are the bases of `M` of maximum
  weight.
* `Matroid.initial_congr`: `M.initial w` depends only on the order that `w` induces on `M.E`.
* `Matroid.initial_add_const`, `Matroid.initial_const`: invariance under adding a constant, and
  the initial matroid at a constant weight.
* `Matroid.isNonloop_initial_iff`: an element `e` of `M.E` is a nonloop of `M.initial w` if and
  only if it is not spanned by the elements of weight greater than `w e`.
* `Matroid.loopless_initial_iff_forall_isFlat`: `M.initial w` is loopless if and only if the
  elements of `M.E` with weight in any upper set form a flat of `M`.

## References

* D. Jensen, M. Kutler, J. Usatine, *The motivic zeta functions of a matroid*,
  J. London Math. Soc. 103 (2021), arXiv:1910.01291, §2.
-/

public section

open Set

namespace Matroid

variable {α R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
  {M : Matroid α} [M.Finite] {w : α → R} {B I : Set α} {e : α}

/-- The *initial matroid* `M.initial w` of a matroid `M` with finite ground set at a weight `w`:
the matroid on `M.E` whose bases are the bases `B` of `M` of maximum weight `∑ᶠ e ∈ B, w e`. -/
noncomputable def initial (M : Matroid α) [M.Finite] (w : α → R) : Matroid α :=
  Matroid.ofIsBaseOfFinite M.ground_finite (M.IsMaxWeightBase w) (M.exists_isMaxWeightBase w)
    (M.exchangeProperty_isMaxWeightBase w) fun _ hB ↦ hB.isBase.subset_ground

@[simp]
theorem initial_ground : (M.initial w).E = M.E :=
  (rfl)

@[simp]
theorem initial_isBase_iff : (M.initial w).IsBase B ↔ M.IsMaxWeightBase w B :=
  (Iff.rfl)

instance initial_finite : (M.initial w).Finite :=
  ⟨M.ground_finite⟩

theorem initial_indep_iff : (M.initial w).Indep I ↔ ∃ B, M.IsMaxWeightBase w B ∧ I ⊆ B := by
  simp [indep_iff]

/-- A base of the initial matroid is a base of the matroid. -/
theorem IsBase.of_initial (hB : (M.initial w).IsBase B) : M.IsBase B :=
  (initial_isBase_iff.1 hB).isBase

/-- An independent set of the initial matroid is independent in the matroid. -/
theorem Indep.of_initial (hI : (M.initial w).Indep I) : M.Indep I :=
  let ⟨_, hB, hIB⟩ := initial_indep_iff.1 hI
  hB.isBase.indep.subset hIB

/-- The initial matroid has the same rank as the matroid. -/
@[simp]
theorem eRank_initial : (M.initial w).eRank = M.eRank := by
  obtain ⟨B, hB⟩ := M.exists_isMaxWeightBase w
  rw [← (initial_isBase_iff.2 hB).encard_eq_eRank, hB.isBase.encard_eq_eRank]

/-- A loop of the matroid is a loop of every initial matroid. -/
theorem IsLoop.initial (he : M.IsLoop e) (w : α → R) : (M.initial w).IsLoop e :=
  isLoop_iff_forall_mem_compl_isBase.2 fun _ hB ↦
    isLoop_iff_forall_mem_compl_isBase.1 he _ hB.of_initial

/-- The initial matroid at `w` depends only on the order that `w` induces on the ground set; the
weight `v` may take values in another linearly ordered cancellative commutative monoid. -/
theorem initial_congr {S : Type*} [AddCommMonoid S] [LinearOrder S] [IsOrderedCancelAddMonoid S]
    {v : α → S} (h : ∀ ⦃e⦄, e ∈ M.E → ∀ ⦃f⦄, f ∈ M.E → (w e ≤ w f ↔ v e ≤ v f)) :
    M.initial w = M.initial v :=
  ext_isBase (by simp) fun _ _ ↦ by
    rw [initial_isBase_iff, initial_isBase_iff, isMaxWeightBase_congr h]

/-- Adding a constant to the weight does not change the initial matroid. -/
@[simp]
theorem initial_add_const (c : R) : M.initial (fun e ↦ w e + c) = M.initial w :=
  ext_isBase initial_ground fun _ _ ↦ by simp

/-- The initial matroid at a constant weight is the matroid itself. -/
@[simp]
theorem initial_const (c : R) : M.initial (fun _ ↦ c) = M :=
  ext_isBase initial_ground fun _ _ ↦ by simp

/-- The initial matroid at the zero weight is the matroid itself. -/
@[simp]
theorem initial_zero : M.initial (0 : α → R) = M :=
  initial_const 0

/-- Taking the initial matroid at the same weight twice does nothing: all bases of
`M.initial w` have the same weight. -/
@[simp]
theorem initial_initial : (M.initial w).initial w = M.initial w :=
  ext_isBase initial_ground fun B _ ↦ by
    refine ⟨fun hB ↦ (initial_isBase_iff.1 hB).isBase, fun hB ↦ ⟨hB, fun B' hB' ↦ ?_⟩⟩
    exact ((initial_isBase_iff.1 hB').finsum_eq (initial_isBase_iff.1 hB)).le

/-- An element `e` is a nonloop of the initial matroid `M.initial w` if and only if it lies in the
ground set and is not spanned in `M` by the elements of weight greater than `w e`. -/
theorem isNonloop_initial_iff :
    (M.initial w).IsNonloop e ↔ e ∈ M.E ∧ e ∉ M.closure {x | w e < w x} := by
  refine ⟨fun he ↦ ⟨he.mem_ground, fun hcl ↦ ?_⟩, fun ⟨heE, hcl⟩ ↦ ?_⟩
  · -- A base of maximum weight containing `e` spans the elements heavier than `e` without `e`.
    obtain ⟨B, hB, heB⟩ := he.exists_mem_isBase
    have hBw := (initial_isBase_iff.1 hB).isBasis_inter_preimage (IsUpperSet.Ioi (w e))
    simp only [preimage, mem_Ioi] at hBw
    rw [← closure_inter_ground, inter_comm] at hcl
    have hsub : B ∩ {x | w e < w x} ⊆ B \ {e} :=
      fun x hx ↦ ⟨hx.1, by rintro rfl; exact lt_irrefl _ hx.2⟩
    exact hB.of_initial.indep.notMem_closure_sdiff_of_mem heB <|
      M.closure_subset_closure hsub (hBw.closure_eq_closure ▸ hcl)
  -- Otherwise exchange `e` into a base of maximum weight `B`, for an element `f` of its
  -- fundamental circuit that is not heavier than `e`.
  obtain ⟨B, hB⟩ := M.exists_isMaxWeightBase w
  by_cases heB : e ∈ B
  · exact (initial_isBase_iff.2 hB).indep.isNonloop_of_mem heB
  have hC := hB.isBase.fundCircuit_isCircuit heE heB
  obtain ⟨f, hfC, hfw⟩ : ∃ f ∈ M.fundCircuit e B \ {e}, w f ≤ w e := by
    by_contra! h
    exact hcl <| M.closure_subset_closure (fun x hx ↦ h x hx)
      (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e B))
  have hfB : f ∈ B := ((M.fundCircuit_subset_insert e B) hfC.1).resolve_left hfC.2
  have hB' := (hB.isBase.mem_fundCircuit_iff_isBase_exchange heE heB hfC.2).1 hfC.1
  have hmax := hB.insert_sdiff_singleton_of_eq hfB hB'
    (le_antisymm (hB.le_of_isBase_exchange heB hfB hB') hfw)
  exact (initial_isBase_iff.2 hmax).indep.isNonloop_of_mem (mem_insert _ _)

/-- The initial matroid `M.initial w` is loopless if and only if no element of `M.E` is spanned
by the elements of greater weight. -/
theorem loopless_initial_iff :
    (M.initial w).Loopless ↔ ∀ e ∈ M.E, e ∉ M.closure {x | w e < w x} := by
  rw [loopless_iff_forall_isNonloop, initial_ground]
  exact forall₂_congr fun e he ↦ by rw [isNonloop_initial_iff, and_iff_right he]

/-- The initial matroid `M.initial w` is loopless if and only if, for every upper set `U` of
weights, the elements of `M.E` with weight in `U` form a flat of `M`. Taking `U = ∅` shows
that `M` is then loopless. -/
theorem loopless_initial_iff_forall_isFlat :
    (M.initial w).Loopless ↔ ∀ U : Set R, IsUpperSet U → M.IsFlat (M.E ∩ w ⁻¹' U) := by
  rw [loopless_initial_iff]
  refine ⟨fun h U hU ↦ ?_, fun h e _ hcl ↦ ?_⟩
  · refine isFlat_iff_closure_eq.2 <| subset_antisymm (fun x hx ↦ ?_) (M.subset_closure _)
    refine ⟨mem_ground_of_mem_closure hx, by_contra fun hxU ↦ h x (mem_ground_of_mem_closure hx) ?_⟩
    -- Every element with weight in `U` is heavier than `x`, whose weight is not in `U`.
    have hsub : M.E ∩ w ⁻¹' U ⊆ {y | w x < w y} :=
      fun y hy ↦ lt_of_not_ge fun hyx ↦ hxU (hU hyx hy.2)
    exact M.closure_subset_closure hsub hx
  · have hflat := (h _ (IsUpperSet.Ioi (w e))).closure
    simp only [preimage, mem_Ioi] at hflat
    rw [← closure_inter_ground, inter_comm, hflat] at hcl
    exact lt_irrefl _ hcl.2

end Matroid
