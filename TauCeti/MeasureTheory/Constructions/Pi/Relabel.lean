/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Relabelling the coordinates of a product of identical factors

For an equivalence `e : ι ≃ κ` of index types, precomposition `x ↦ x ∘ e` turns a tuple indexed
by `κ` into a tuple indexed by `ι`. It is the measurable equivalence
`MeasurableEquiv.piCongrLeft` of the constant family along `e.symm`
(`MeasurableEquiv.coe_piCongrLeft_symm_const`). For finite index types it carries the product of
copies of one σ-finite measure to the product of copies of the same measure
(`MeasureTheory.Measure.measurePreserving_comp_equiv_pi`). For a permutation `e` this is the
exchangeability of an i.i.d. sample.
-/

public section

open MeasureTheory

/-- Precomposing tuples with an equivalence `e` of index types is the measurable equivalence
`MeasurableEquiv.piCongrLeft` of the constant family along `e.symm`. -/
theorem MeasurableEquiv.coe_piCongrLeft_symm_const {ι κ α : Type*} [MeasurableSpace α]
    (e : ι ≃ κ) :
    ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α) e.symm) = fun x : κ → α ↦ x ∘ e := by
  funext x i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- Relabelling the coordinates by an equivalence `e` of finite index types,
`x ↦ x ∘ e`, carries the product of copies of a σ-finite measure `μ` to the product of copies of
`μ`. For a permutation `e` this is the exchangeability of an i.i.d. sample. -/
theorem MeasureTheory.Measure.measurePreserving_comp_equiv_pi {ι κ α : Type*} [Fintype ι]
    [Fintype κ] [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (e : ι ≃ κ) :
    MeasurePreserving (fun x : κ → α ↦ x ∘ e) (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := by
  rw [← MeasurableEquiv.coe_piCongrLeft_symm_const]
  exact measurePreserving_piCongrLeft (fun _ : ι ↦ μ) e.symm
