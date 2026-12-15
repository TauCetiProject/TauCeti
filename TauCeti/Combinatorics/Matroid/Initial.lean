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
Adding a constant to all weights preserves this matroid. Its rank equals the original rank;
its independent sets are precisely the subsets of maximizing bases.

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
