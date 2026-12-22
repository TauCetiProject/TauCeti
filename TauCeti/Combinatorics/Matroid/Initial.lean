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
# Maximum-weight initial matroids

The initial matroid `M.initial w` has exactly the maximum-weight bases of `M`, and retains
the whole ground set, including loops. Weights maximize rather than minimize basis weight.
The construction requires a finite ground set, but the ambient type may be infinite.

Symmetric exchange in `M` exchanges elements of equal weight between two maximizing bases.
It therefore gives exchange for the maximizing family, which defines the initial matroid.
Adding a constant to all weights preserves this matroid; more generally it depends only on the
order that the weight induces on the ground set. Its rank equals the original rank;
its independent sets are precisely the subsets of maximizing bases. An element `e` of the ground
set is a nonloop of the initial matroid exactly when it is not spanned by the elements of weight
greater than `w e`, so the initial matroid is loopless exactly when the elements of the ground set
with weight in any upper set form a flat. The weights at which the initial matroid is loopless
form the Bergman fan of `M`.

The Bergman fan `M.bergmanFan R` is the set of weights `w : α → R` whose initial matroid is
loopless: every element of the ground set lies in some maximizing base
(`Matroid.mem_bergmanFan_iff`).

This is the initial matroid used in D. Jensen, M. Kutler and J. Usatine,
*The motivic zeta functions of a matroid*, arXiv:1910.01291v1, Definition 2.5; the Bergman fan is
among Definitions 2.5–2.8 there.
The maximum-weight-base predicate and optimality criteria are supplied by
`Matroid.IsMaxWeightBase`.
-/

public section

open Set

namespace Matroid

variable {α R : Type*} {M : Matroid α} {w : α → R} {B : Set α} {e : α}

section Initial

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- The maximum-weight initial matroid on the same ground set as `M`. In particular,
elements that belong to no maximizing base remain in the ground set as loops. -/
noncomputable def initial (M : Matroid α) [M.Finite] (w : α → R) : Matroid α :=
  Matroid.ofIsBaseOfFinite M.ground_finite (M.IsMaxWeightBase w)
    (M.exists_isMaxWeightBase w) (M.isMaxWeightBase_exchange w)
    (fun _ hB ↦ hB.isBase.subset_ground)

variable [M.Finite]

@[simp] theorem initial_ground (M : Matroid α) [M.Finite] (w : α → R) :
    (M.initial w).E = M.E := by
  simp [initial]

instance initial_finite (M : Matroid α) [M.Finite] (w : α → R) : (M.initial w).Finite :=
  ⟨by simpa using M.ground_finite⟩

/-- The bases of the initial matroid are exactly the maximizing bases of the original matroid. -/
@[simp] theorem initial_isBase_iff : (M.initial w).IsBase B ↔ M.IsMaxWeightBase w B := by
  simp [initial]

/-- Independence in the initial matroid means containment in a maximizing base. -/
@[simp] theorem initial_indep_iff {I : Set α} :
    (M.initial w).Indep I ↔ ∃ B, M.IsMaxWeightBase w B ∧ I ⊆ B := by
  rw [indep_iff]
  simp only [initial_isBase_iff]

/-- A base of the initial matroid is a base of the matroid. -/
theorem IsBase.of_initial (hB : (M.initial w).IsBase B) : M.IsBase B :=
  (initial_isBase_iff.1 hB).isBase

/-- Initial-matroid independence implies independence in the original matroid. -/
theorem Indep.of_initial {I : Set α} (hI : (M.initial w).Indep I) : M.Indep I := by
  obtain ⟨B, hB, hIB⟩ := initial_indep_iff.1 hI
  exact hB.isBase.indep.subset hIB

/-- Passing to an initial matroid preserves rank. -/
@[simp] theorem initial_eRank (M : Matroid α) [M.Finite] (w : α → R) :
    (M.initial w).eRank = M.eRank := by
  obtain ⟨B, hB⟩ := M.exists_isMaxWeightBase w
  exact (initial_isBase_iff.2 hB).encard_eq_eRank.symm.trans hB.isBase.encard_eq_eRank

/-- An element is a loop of the initial matroid precisely when it is in the ground set and
belongs to no maximizing base. -/
theorem initial_isLoop_iff : (M.initial w).IsLoop e ↔
    e ∈ M.E ∧ ∀ B, M.IsMaxWeightBase w B → e ∉ B := by
  simp only [isLoop_iff_forall_mem_compl_isBase, initial_isBase_iff, initial_ground, mem_sdiff]
  constructor
  · intro h
    obtain ⟨B, hB⟩ := M.exists_isMaxWeightBase w
    exact ⟨(h B hB).1, fun B hB ↦ (h B hB).2⟩
  · exact fun ⟨he, h⟩ B hB ↦ ⟨he, h B hB⟩

/-- Original loops remain loops in every initial matroid. -/
theorem IsLoop.initial (he : M.IsLoop e) (w : α → R) : (M.initial w).IsLoop e := by
  exact initial_isLoop_iff.2 ⟨he.mem_ground, fun _ hB ↦ he.notMem_of_indep hB.isBase.indep⟩

/-- Constant shifts preserve the initial matroid, with its entire ground set. -/
@[simp] theorem initial_add_const (M : Matroid α) [M.Finite] (w : α → R) (c : R) :
    M.initial (fun e ↦ w e + c) = M.initial w := by
  apply ext_isBase (by simp)
  intro B _
  simp

/-- A constant weight leaves the matroid unchanged. -/
@[simp] theorem initial_const (M : Matroid α) [M.Finite] (c : R) :
    M.initial (fun _ ↦ c) = M := by
  apply ext_isBase (by simp)
  intro B _
  simp

/-- The initial matroid at the zero weight is the matroid itself. -/
@[simp] theorem initial_zero (M : Matroid α) [M.Finite] : M.initial (0 : α → R) = M :=
  initial_const M 0

/-- The initial matroid at `w` depends only on the order that `w` induces on the ground set; the
weight `v` may take values in another linearly ordered cancellative commutative monoid. -/
theorem initial_congr {S : Type*} [AddCommMonoid S] [LinearOrder S] [IsOrderedCancelAddMonoid S]
    {v : α → S} (h : ∀ ⦃e⦄, e ∈ M.E → ∀ ⦃f⦄, f ∈ M.E → (w e ≤ w f ↔ v e ≤ v f)) :
    M.initial w = M.initial v :=
  ext_isBase (by simp) fun _ _ ↦ by
    rw [initial_isBase_iff, initial_isBase_iff, isMaxWeightBase_congr h]

/-- Taking the initial matroid at the same weight twice does nothing: all bases of
`M.initial w` have the same weight. -/
@[simp] theorem initial_initial : (M.initial w).initial w = M.initial w :=
  ext_isBase (by simp) fun B _ ↦ by
    refine ⟨fun hB ↦ (initial_isBase_iff.1 hB).isBase, fun hB ↦ ⟨hB, fun B' hB' ↦ ?_⟩⟩
    exact ((initial_isBase_iff.1 hB').finsum_eq (initial_isBase_iff.1 hB)).le

/-- An element `e` is a nonloop of the initial matroid `M.initial w` if and only if it lies in the
ground set and is not spanned in `M` by the elements of weight greater than `w e`. -/
theorem initial_isNonloop_iff :
    (M.initial w).IsNonloop e ↔ e ∈ M.E ∧ e ∉ M.closure {x | w e < w x} := by
  refine ⟨fun he ↦ ⟨by simpa using he.mem_ground, fun hcl ↦ ?_⟩, fun ⟨heE, hcl⟩ ↦ ?_⟩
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
  have hmax := hB.insert_sdiff_singleton_of_eq heB hfB hB'
    (le_antisymm (hB.le_of_isBase_exchange heB hfB hB') hfw)
  exact (initial_isBase_iff.2 hmax).indep.isNonloop_of_mem (mem_insert _ _)

/-- The initial matroid `M.initial w` is loopless if and only if no element of `M.E` is spanned
by the elements of greater weight. -/
theorem initial_loopless_iff :
    (M.initial w).Loopless ↔ ∀ e ∈ M.E, e ∉ M.closure {x | w e < w x} := by
  rw [loopless_iff_forall_isNonloop, initial_ground]
  exact forall₂_congr fun e he ↦ by rw [initial_isNonloop_iff, and_iff_right he]

/-- The initial matroid `M.initial w` is loopless if and only if, for every upper set `U` of
weights, the elements of `M.E` with weight in `U` form a flat of `M`. Taking `U = ∅` shows
that `M` is then loopless. -/
theorem initial_loopless_iff_forall_isFlat :
    (M.initial w).Loopless ↔ ∀ U : Set R, IsUpperSet U → M.IsFlat (M.E ∩ w ⁻¹' U) := by
  rw [initial_loopless_iff]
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

end Initial

section BergmanFan

variable (R) [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- The Bergman fan of a matroid `M`: the weights `w : α → R` whose initial matroid `M_w` is
loopless. -/
def bergmanFan (M : Matroid α) [M.Finite] : Set (α → R) :=
  {w | (M.initial w).Loopless}

theorem bergmanFan_def (M : Matroid α) [M.Finite] :
    M.bergmanFan R = {w | (M.initial w).Loopless} := (rfl)

variable {R} [M.Finite]

/-- A weight lies in the Bergman fan exactly when every element of the ground set lies in some
base of maximum weight. -/
theorem mem_bergmanFan_iff {w : α → R} :
    w ∈ M.bergmanFan R ↔ ∀ e ∈ M.E, ∃ B, M.IsMaxWeightBase w B ∧ e ∈ B := by
  simp only [bergmanFan_def, mem_ofPred_eq, loopless_iff_forall_not_isLoop, initial_ground,
    initial_isLoop_iff, not_and, not_forall, not_not]
  exact forall₂_congr fun e he ↦ by simp [he]

end BergmanFan

end Matroid
