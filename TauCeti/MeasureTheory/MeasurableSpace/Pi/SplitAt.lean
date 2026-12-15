/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Splitting coordinates of measurable products

The measurable equivalence `MeasurableEquiv.piSplitAt` separates one coordinate of a
dependent product from its remaining coordinates. For products indexed by `Fin`,
`MeasurableEquiv.piFinPair` extracts two coordinates and retains the ordered remainder.
Its inverse reinserts the selected coordinates.

For a finset `s` and `i ∈ s`, `MeasurableEquiv.piFinsetSplitAt` separates the coordinate `i` of a
dependent product indexed by `s` from its coordinates on `s.erase i`. It is
`MeasurableEquiv.piSplitAt` at `⟨i, hi⟩`, with the remaining coordinates
`{j : s // j ≠ ⟨i, hi⟩}` reindexed by `s.erase i` along `Finset.subtypeNeEquivErase`.
-/

public section

noncomputable section

namespace Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}

/-- The elements of `s` other than `i ∈ s` are the elements of `s.erase i`. -/
abbrev subtypeNeEquivErase (hi : i ∈ s) : {j : s // j ≠ ⟨i, hi⟩} ≃ s.erase i where
  toFun j := ⟨j.val.val, Finset.mem_erase.2 ⟨fun h ↦ j.property (Subtype.ext h), j.val.property⟩⟩
  invFun j := ⟨⟨j.val, Finset.mem_of_mem_erase j.property⟩, fun h ↦
    Finset.ne_of_mem_erase j.property (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Finset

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
  rw [piFinsetSplitAt, coe_trans, Function.comp_apply, piSplitAt_apply, prodCongr, coe_mk,
    Equiv.prodCongr_apply, Prod.map_apply, coe_toEquiv, refl_apply, coe_toEquiv,
    coe_piCongrLeft]
  refine Prod.ext rfl (funext fun j ↦ ?_)
  -- `piCongrLeft` reads the coordinate `j` at its preimage, up to a cast along `e (e.symm j) = j`.
  exact (Equiv.piCongrLeft_apply_eq_cast _ j).trans (cast_eq _ _)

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
