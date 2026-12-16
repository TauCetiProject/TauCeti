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
`κ = ι ⊕ ι'`, with the reindexing `MeasureTheory.measurePreserving_arrowCongr'`.
-/

public section

namespace MeasureTheory

/-- Joining two groups of coordinates along a bijection `e : ι ⊕ ι' ≃ κ` carries the product of
their product measures to the product measure over `κ`. -/
theorem measurePreserving_sumElim_comp_symm {ι ι' κ A : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    [MeasurableSpace A] (e : ι ⊕ ι' ≃ κ) (μ : κ → Measure A) [∀ k, SigmaFinite (μ k)] :
    MeasurePreserving (fun p : (ι → A) × (ι' → A) ↦ Sum.elim p.1 p.2 ∘ e.symm)
      ((Measure.pi fun i ↦ μ (e (.inl i))).prod (Measure.pi fun i ↦ μ (e (.inr i))))
      (Measure.pi μ) :=
  (measurePreserving_arrowCongr' (fun i ↦ μ (e i)) μ e (.refl A)
    fun i ↦ MeasurePreserving.id (μ (e i))).comp
      (measurePreserving_sumPiEquivProdPi_symm fun i ↦ μ (e i))

end MeasureTheory
