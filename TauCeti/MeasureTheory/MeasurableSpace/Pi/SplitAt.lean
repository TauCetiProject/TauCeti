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
