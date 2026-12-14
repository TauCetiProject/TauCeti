/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Product measures and splittings of the coordinates

A bijection `e : ι ⊕ ι' ≃ κ` splits the coordinates of `A^κ` into two groups. Joining a vector
indexed by `ι` and one indexed by `ι'` along `e` is the map
`(x, y) ↦ Sum.elim x y ∘ e.symm`, and it carries the product of the product measures of the two
groups to the product measure of `A^κ` (`MeasureTheory.measurePreserving_sumElim_comp_symm`). This
combines Mathlib's `MeasureTheory.measurePreserving_sumPiEquivProdPi_symm`, the case of
`κ = ι ⊕ ι'`, with the reindexing `MeasureTheory.measurePreserving_piCongrLeft`.
-/

public section

namespace MeasureTheory

/-- Joining two groups of coordinates along a bijection `e : ι ⊕ ι' ≃ κ` carries the product of
their product measures to the product measure over `κ`. -/
theorem measurePreserving_sumElim_comp_symm {ι ι' κ A : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    [MeasurableSpace A] (e : ι ⊕ ι' ≃ κ) (μ : κ → Measure A) [∀ k, SigmaFinite (μ k)] :
    MeasurePreserving (fun p : (ι → A) × (ι' → A) ↦ Sum.elim p.1 p.2 ∘ e.symm)
      ((Measure.pi fun i ↦ μ (e (.inl i))).prod (Measure.pi fun i ↦ μ (e (.inr i))))
      (Measure.pi μ) := by
  convert (measurePreserving_piCongrLeft μ e).comp
    (measurePreserving_sumPiEquivProdPi_symm fun i ↦ μ (e i)) using 1
  funext p k
  -- at `k = e j`, both sides read coordinate `j` of `p`
  obtain ⟨j | j, rfl⟩ := e.surjective k <;>
    simp only [Function.comp_apply, Equiv.symm_apply_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.sumPiEquivProdPi_symm_apply, Sum.elim_inl, Sum.elim_inr]

end MeasureTheory
