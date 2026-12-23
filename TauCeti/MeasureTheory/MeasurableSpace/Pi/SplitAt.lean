/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import TauCeti.Data.Finset.SubtypeNe

import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Splitting coordinates of measurable products

The measurable equivalence `MeasurableEquiv.piSplitAt` separates one coordinate of a
dependent product from its remaining coordinates. For distinct indices `i` and `j`,
`MeasurableEquiv.piSplitAtSub` instead records the difference `x i - x j` of an assignment into an
additive group together with its coordinates other than `i`. For products indexed by `Fin`,
`MeasurableEquiv.piFinPair` extracts two coordinates and retains the ordered remainder.
Its inverse reinserts the selected coordinates.

For a finset `s` and `i ∈ s`, `MeasurableEquiv.piFinsetSplitAt` separates the coordinate `i` of a
dependent product indexed by `s` from its coordinates on `s.erase i`. It is
`MeasurableEquiv.piSplitAt` at `⟨i, hi⟩`, with the remaining coordinates
`{j : s // j ≠ ⟨i, hi⟩}` reindexed by `s.erase i` along `Finset.subtypeNeEquivErase`.
`MeasurableEquiv.piFinsetSplitAt_symm_preimage_Icc` identifies the preimage of a box
`∏_{j ∈ s} [aⱼ, bⱼ]` under its inverse with `[aᵢ, bᵢ] × ∏_{j ∈ s.erase i} [aⱼ, bⱼ]`.
-/

public section

noncomputable section

namespace MeasurableEquiv

/-- Separate a coordinate of a dependent product from the remaining coordinates, as a
measurable equivalence. -/
def piSplitAt {ι : Type*} [DecidableEq ι] (i : ι) (α : ι → Type*)
    [∀ j, MeasurableSpace (α j)] : (∀ j, α j) ≃ᵐ α i × (∀ j : {j // j ≠ i}, α j) :=
  letI : Unique {j : ι // j = i} := ⟨⟨⟨i, rfl⟩⟩, fun j ↦ Subtype.ext j.property⟩
  (piEquivPiSubtypeProd α (· = i)).trans
    ((piUnique fun j : {j : ι // j = i} ↦ α j).prodCongr (.refl _))

/-- Splitting a dependent product reads off the chosen coordinate and restricts the others. -/
@[simp] theorem piSplitAt_apply {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ j, MeasurableSpace (α j)] (i : ι) (x : ∀ j, α j) :
    MeasurableEquiv.piSplitAt i α x = (x i, fun j : {j // j ≠ i} ↦ x j) := (rfl)

/-- The underlying equivalence of the measurable coordinate split is `Equiv.piSplitAt`. -/
@[simp] theorem piSplitAt_toEquiv {ι : Type*} [DecidableEq ι] (i : ι) (α : ι → Type*)
    [∀ j, MeasurableSpace (α j)] : (piSplitAt i α).toEquiv = Equiv.piSplitAt i α := by
  apply Equiv.ext
  intro x
  rw [coe_toEquiv, piSplitAt_apply, Equiv.piSplitAt_apply]

/-- Reconstructing an assignment from its split recovers the chosen coordinate. -/
@[simp] theorem piSplitAt_symm_apply_self {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ j, MeasurableSpace (α j)] (i : ι)
    (p : α i × (∀ j : {j // j ≠ i}, α j)) :
    (MeasurableEquiv.piSplitAt i α).symm p i = p.1 := by
  simpa only [piSplitAt_apply] using congrArg Prod.fst ((piSplitAt i α).apply_symm_apply p)

/-- Reconstructing an assignment from its split recovers each remaining coordinate. -/
@[simp] theorem piSplitAt_symm_apply_ne {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ j, MeasurableSpace (α j)] (i : ι)
    (p : α i × (∀ j : {j // j ≠ i}, α j)) (j : ι) (hj : j ≠ i) :
    (MeasurableEquiv.piSplitAt i α).symm p j = p.2 ⟨j, hj⟩ := by
  simpa only [piSplitAt_apply] using
    congrFun (congrArg Prod.snd ((piSplitAt i α).apply_symm_apply p)) ⟨j, hj⟩

/-- Updating the chosen coordinate of a reconstructed assignment replaces the first component
of its split. -/
@[simp] theorem update_piSplitAt_symm {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ j, MeasurableSpace (α j)] (i : ι)
    (p : α i × (∀ j : {j // j ≠ i}, α j)) (t : α i) :
    Function.update ((piSplitAt i α).symm p) i t = (piSplitAt i α).symm (t, p.2) := by
  refine Function.update_eq_iff.mpr ⟨(piSplitAt_symm_apply_self i (t, p.2)).symm, ?_⟩
  intro j hj
  simp only [piSplitAt_symm_apply_ne i _ j hj]

/-- **Relative coordinates of two coordinates.** For distinct `i` and `j`, an assignment
`x : ι → β` corresponds to the difference `x i - x j` paired with its values at the indices other
than `i`. -/
def piSplitAtSub {ι β : Type*} [DecidableEq ι] [MeasurableSpace β] [AddGroup β]
    [MeasurableAdd₂ β] [MeasurableSub₂ β] {i j : ι} (hij : i ≠ j) :
    (ι → β) ≃ᵐ β × ({k // k ≠ i} → β) where
  toFun x := (x i - x j, fun k ↦ x k)
  invFun p := (piSplitAt i fun _ ↦ β).symm (p.1 + p.2 ⟨j, hij.symm⟩, p.2)
  left_inv x := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [piSplitAt_symm_apply_ne _ _ k hk]
  right_inv p := by
    refine Prod.ext ?_ (funext fun k ↦ ?_)
    · simp [piSplitAt_symm_apply_ne _ _ j hij.symm]
    · simp [piSplitAt_symm_apply_ne _ _ _ k.property]
  measurable_toFun := by
    simp only [Equiv.coe_fn_mk]
    fun_prop
  measurable_invFun := by
    simp only [Equiv.coe_fn_symm_mk]
    fun_prop

/-- `MeasurableEquiv.piSplitAtSub` reads off the difference of the two coordinates and the values
at the indices other than `i`. -/
@[simp]
theorem piSplitAtSub_apply {ι β : Type*} [DecidableEq ι] [MeasurableSpace β] [AddGroup β]
    [MeasurableAdd₂ β] [MeasurableSub₂ β] {i j : ι} (hij : i ≠ j) (x : ι → β) :
    piSplitAtSub hij x = (x i - x j, fun k : {k // k ≠ i} ↦ x k) := (rfl)

/-- The inverse of `MeasurableEquiv.piSplitAtSub` recovers the coordinate `i` as the difference
plus the coordinate `j`. -/
@[simp]
theorem piSplitAtSub_symm_apply {ι β : Type*} [DecidableEq ι] [MeasurableSpace β]
    [AddGroup β] [MeasurableAdd₂ β] [MeasurableSub₂ β] {i j : ι} (hij : i ≠ j)
    (p : β × ({k // k ≠ i} → β)) :
    (piSplitAtSub hij).symm p = (piSplitAt i fun _ ↦ β).symm (p.1 + p.2 ⟨j, hij.symm⟩, p.2) :=
  (rfl)

section FinsetSplitAt

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s) (α : ι → Type*)
  [∀ j, MeasurableSpace (α j)]

/-- Separate the coordinate `i ∈ s` of a dependent product indexed by the finset `s` from its
coordinates on `s.erase i`, as a measurable equivalence. -/
def piFinsetSplitAt : (∀ j : s, α j) ≃ᵐ α i × (∀ j : s.erase i, α j) :=
  (piSplitAt ⟨i, hi⟩ fun j : s ↦ α j).trans
    ((MeasurableEquiv.refl _).prodCongr
      (piCongrLeft (fun j : s.erase i ↦ α j) (Finset.subtypeNeEquivErase hi)))

variable {α}

/-- Splitting off the coordinate `i ∈ s` reads off the coordinate `i` and restricts to
`s.erase i`. -/
@[simp]
theorem piFinsetSplitAt_apply (x : ∀ j : s, α j) :
    piFinsetSplitAt hi α x =
      (x ⟨i, hi⟩, fun j : s.erase i ↦ x ⟨j, Finset.mem_of_mem_erase j.property⟩) := by
  refine Prod.ext (by simp [piFinsetSplitAt]) (funext fun j ↦ ?_)
  -- `piCongrLeft` reads the coordinate `j` at its preimage, up to a cast along `e (e.symm j) = j`.
  simp [piFinsetSplitAt, coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- Reconstructing an assignment from its split recovers the coordinate `i`. -/
@[simp]
theorem piFinsetSplitAt_symm_apply_self (p : α i × (∀ j : s.erase i, α j)) :
    (piFinsetSplitAt hi α).symm p ⟨i, hi⟩ = p.1 := by
  simpa only [piFinsetSplitAt_apply] using
    congrArg Prod.fst ((piFinsetSplitAt hi α).apply_symm_apply p)

/-- Reconstructing an assignment from its split recovers each coordinate of `s.erase i`. -/
@[simp]
theorem piFinsetSplitAt_symm_apply_of_mem_erase (p : α i × (∀ j : s.erase i, α j))
    (j : s.erase i) :
    (piFinsetSplitAt hi α).symm p ⟨j, Finset.mem_of_mem_erase j.property⟩ = p.2 j := by
  simpa only [piFinsetSplitAt_apply] using
    congrFun (congrArg Prod.snd ((piFinsetSplitAt hi α).apply_symm_apply p)) j

/-- Splitting off the coordinate `i ∈ s` identifies the box `∏_{j ∈ s} [aⱼ, bⱼ]` with
`[aᵢ, bᵢ] × ∏_{j ∈ s.erase i} [aⱼ, bⱼ]`. -/
theorem piFinsetSplitAt_symm_preimage_Icc [∀ j, Preorder (α j)] (a b : ∀ j : s, α j) :
    (piFinsetSplitAt hi α).symm ⁻¹' Set.Icc a b =
      Set.Icc (a ⟨i, hi⟩) (b ⟨i, hi⟩) ×ˢ
        Set.Icc (fun j : s.erase i ↦ a ⟨j, Finset.mem_of_mem_erase j.property⟩)
          (fun j ↦ b ⟨j, Finset.mem_of_mem_erase j.property⟩) := by
  ext x
  obtain ⟨y, rfl⟩ := (piFinsetSplitAt hi α).surjective x
  rw [Set.mem_preimage, symm_apply_apply]
  simp only [Set.mem_prod, Set.mem_Icc, Pi.le_def, piFinsetSplitAt_apply]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨h₁ _, h₂ _⟩, fun j ↦ h₁ _, fun j ↦ h₂ _⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hj : (j : ι) = i
    · obtain rfl : j = ⟨i, hi⟩ := Subtype.ext hj
      exact h₁
    · exact h₃ ⟨j, Finset.mem_erase.2 ⟨hj, j.property⟩⟩
    · obtain rfl : j = ⟨i, hi⟩ := Subtype.ext hj
      exact h₂
    · exact h₄ ⟨j, Finset.mem_erase.2 ⟨hj, j.property⟩⟩

end FinsetSplitAt

variable {n : ℕ} {α : Fin (n + 2) → Type*} [∀ k, MeasurableSpace (α k)]

/-- Split off two distinct coordinates of a dependent finite product, retaining the ordered
remainder. The second index is in the set of indices left after removing the first. -/
def piFinPair (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (∀ k, α k) ≃ᵐ (α i × α (i.succAbove j)) × (∀ l, α (i.succAbove (j.succAbove l))) :=
  (MeasurableEquiv.piFinSuccAbove α i).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (α i))
      (MeasurableEquiv.piFinSuccAbove (fun k ↦ α (i.succAbove k)) j)).trans
      MeasurableEquiv.prodAssoc.symm)

/-- The split reads the selected coordinates and then the remaining coordinates. -/
@[simp] theorem piFinPair_apply (i : Fin (n + 2)) (j : Fin (n + 1)) (z : ∀ k, α k) :
    piFinPair i j z = ((z i, z (i.succAbove j)), fun l ↦ z (i.succAbove (j.succAbove l))) :=
  (rfl)

/-- Insert the second selected coordinate into the remainder, then insert the first coordinate. -/
@[simp] theorem piFinPair_symm_apply (i : Fin (n + 2)) (j : Fin (n + 1))
    (p : (α i × α (i.succAbove j)) × (∀ l, α (i.succAbove (j.succAbove l)))) :
    (piFinPair i j).symm p = i.insertNth p.1.1 (j.insertNth p.1.2 p.2) :=
  (rfl)

end MeasurableEquiv
