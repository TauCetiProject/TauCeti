/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Splitting off one coordinate of a product measure indexed by a finset

For a finset `s` and `i ∈ s`, the measurable equivalence `MeasurableEquiv.piFinsetSplitAt`
separates the coordinate `i` of a dependent product indexed by `s` from its coordinates on
`s.erase i`. It carries a finite product measure to the product of the factor at `i` with the
product measure on `s.erase i` (`TauCeti.measurePreserving_piFinsetSplitAt`). This is the form in
which Fubini's theorem splits off one direction of a coordinate box `∏_{j ∈ s} [aⱼ, bⱼ]`, leaving
a box indexed by `s.erase i`.
-/

public section

noncomputable section

open MeasureTheory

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
        (Finset.subtypeNeEquivErase hi)) ∘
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
