/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Splitting off one coordinate of a product indexed by a finset

For a finset `s` and `i ∈ s`, `MeasurableEquiv.piFinsetSplitAt` separates the coordinate `i` of a
dependent product indexed by `s` from its coordinates on `s.erase i`. It is
`MeasurableEquiv.piSplitAt` at `⟨i, hi⟩`, with the remaining coordinates
`{j : s // j ≠ ⟨i, hi⟩}` reindexed by `s.erase i`. It carries a finite product measure to the
product of the factor at `i` with the product measure on `s.erase i`
(`TauCeti.measurePreserving_piFinsetSplitAt`). This is the form in which Fubini's theorem splits
off one direction of a coordinate box `∏_{j ∈ s} [aⱼ, bⱼ]`, leaving a box indexed by `s.erase i`.
-/

public section

noncomputable section

open MeasureTheory

namespace MeasurableEquiv

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s) (α : ι → Type*)
  [∀ j, MeasurableSpace (α j)]

/-- The coordinates of `s` other than `i` are the coordinates of `s.erase i`. -/
private abbrev subtypeNeEquivErase : {j : s // j ≠ ⟨i, hi⟩} ≃ s.erase i where
  toFun j := ⟨j.val.val, Finset.mem_erase.2 ⟨fun h ↦ j.property (Subtype.ext h), j.val.property⟩⟩
  invFun j := ⟨⟨j.val, Finset.mem_of_mem_erase j.property⟩, fun h ↦
    Finset.ne_of_mem_erase j.property (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Separate the coordinate `i ∈ s` of a dependent product indexed by the finset `s` from its
coordinates on `s.erase i`, as a measurable equivalence. -/
def piFinsetSplitAt : (∀ j : s, α j) ≃ᵐ α i × (∀ j : s.erase i, α j) :=
  (piSplitAt ⟨i, hi⟩ fun j : s ↦ α j).trans
    ((MeasurableEquiv.refl _).prodCongr
      (piCongrLeft (fun j : s.erase i ↦ α j) (subtypeNeEquivErase hi)))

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

end MeasurableEquiv

namespace TauCeti

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ j, MeasurableSpace (α j)]

/-- **Splitting off one coordinate of a finite product measure indexed by a finset.**
`MeasurableEquiv.piFinsetSplitAt` pushes `Measure.pi fun j : s ↦ μ j` forward to
`μ i ⊗ Measure.pi fun j : s.erase i ↦ μ j`. -/
theorem measurePreserving_piFinsetSplitAt (μ : ∀ j, Measure (α j)) [∀ j, SigmaFinite (μ j)]
    {s : Finset ι} {i : ι} (hi : i ∈ s) :
    MeasurePreserving (MeasurableEquiv.piFinsetSplitAt hi α) (Measure.pi fun j : s ↦ μ j)
      ((μ i).prod (Measure.pi fun j : s.erase i ↦ μ j)) := by
  have hfun : ⇑(MeasurableEquiv.piFinsetSplitAt hi α) =
      Prod.map id (MeasurableEquiv.piCongrLeft (fun j : s.erase i ↦ α j)
        (MeasurableEquiv.subtypeNeEquivErase hi)) ∘
        MeasurableEquiv.piSplitAt ⟨i, hi⟩ fun j : s ↦ α j := by
    funext x
    simp only [MeasurableEquiv.piFinsetSplitAt_apply, Function.comp_apply,
      MeasurableEquiv.piSplitAt_apply, Prod.map_apply, id_eq, MeasurableEquiv.coe_piCongrLeft,
      Prod.mk.injEq, true_and]
    funext j
    exact Eq.symm <| (Equiv.piCongrLeft_apply_eq_cast _ j).trans (cast_eq _ _)
  rw [hfun]
  exact ((MeasurePreserving.id (μ i)).prod
    (measurePreserving_piCongrLeft (fun j : s.erase i ↦ μ j) _)).comp
    (measurePreserving_piSplitAt (fun j : s ↦ μ j) ⟨i, hi⟩)

end TauCeti
