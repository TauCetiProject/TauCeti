/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Two coordinates of a product of σ-finite measures

For a finite family of σ-finite measures `μ i`, reading off two distinct coordinates `a ≠ b` of a
point of the product space is quasi-measure-preserving from `Measure.pi μ` to `μ a ⊗ μ b`: a
property that holds `μ a ⊗ μ b`-almost everywhere holds at `(x a, x b)` for `Measure.pi μ`-almost
every `x`. When the product of the other factors is a probability measure the map is
measure-preserving (`TauCeti.measurePreserving_eval_pair`); in general the pushforward is
`μ a ⊗ μ b` scaled by the total mass of the other factors, which may be infinite.

## Main results

* `MeasureTheory.Measure.quasiMeasurePreserving_eval_pair`: the pair of coordinates `a ≠ b` is
  quasi-measure-preserving, the two-coordinate form of Mathlib's
  `MeasureTheory.Measure.quasiMeasurePreserving_eval`.
-/

public section

open Function

namespace MeasureTheory.Measure

/-- **Two distinct coordinates of a product of σ-finite measures.** Reading off the coordinates
`a ≠ b` maps null sets of `μ a ⊗ μ b` to null sets of `Measure.pi μ`. -/
theorem quasiMeasurePreserving_eval_pair {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {a b : ι}
    (hab : a ≠ b) :
    QuasiMeasurePreserving (fun x : ∀ i, α i ↦ (x a, x b)) (Measure.pi μ) ((μ a).prod (μ b)) := by
  classical
  -- Split off the coordinate `a`; the coordinate `b` is then a coordinate of the other factor.
  have h := ((MeasureTheory.QuasiMeasurePreserving.id (μ a)).prodMap (quasiMeasurePreserving_eval
    (μ := fun j : {i // i ≠ a} ↦ μ j) ⟨b, hab.symm⟩)).comp
      (TauCeti.measurePreserving_piSplitAt μ a).quasiMeasurePreserving
  have hfun : Prod.map id (eval (⟨b, hab.symm⟩ : {i // i ≠ a})) ∘
      MeasurableEquiv.piSplitAt a α = fun x : ∀ i, α i ↦ (x a, x b) := by
    ext x <;> simp
  rwa [hfun] at h

end MeasureTheory.Measure
