/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Product measures and splittings of the coordinates

A bijection `e : ι ⊕ ι' ≃ κ` splits the coordinates of `A^κ` into two groups. Joining a vector
indexed by `ι` and one indexed by `ι'` along `e` is the map
`(x, y) ↦ Sum.elim x y ∘ e.symm`. It is the composite of the measurable equivalences
`(MeasurableEquiv.sumPiEquivProdPi _).symm`, the case of `κ = ι ⊕ ι'`, and
`MeasurableEquiv.arrowCongr' e (.refl A)`, the reindexing along `e`
(`MeasurableEquiv.coe_sumPiEquivProdPi_symm_trans_arrowCongr'`). It carries the product of the
product measures of the two groups to the product measure of `A^κ`
(`MeasureTheory.measurePreserving_sumElim_comp_symm`), since Mathlib's
`MeasureTheory.measurePreserving_sumPiEquivProdPi_symm` and
`MeasureTheory.measurePreserving_arrowCongr'` give this for the two equivalences.
-/

public section

/-- The composite of the measurable equivalences that join two groups of coordinates and reindex
them along `e : ι ⊕ ι' ≃ κ` is the map `(x, y) ↦ Sum.elim x y ∘ e.symm`. -/
theorem MeasurableEquiv.coe_sumPiEquivProdPi_symm_trans_arrowCongr' {ι ι' κ A : Type*}
    [MeasurableSpace A] (e : ι ⊕ ι' ≃ κ) :
    ⇑((sumPiEquivProdPi fun _ : ι ⊕ ι' ↦ A).symm.trans (arrowCongr' e (.refl A))) =
      fun p ↦ Sum.elim p.1 p.2 ∘ e.symm := by
  have h := coe_arrowCongr'_symm_refl (β := A) e.symm
  rw [Equiv.symm_symm] at h
  ext p k
  obtain ⟨i | i, rfl⟩ := e.surjective k <;> simp [h, coe_sumPiEquivProdPi_symm]

namespace MeasureTheory

/-- Joining two groups of coordinates along a bijection `e : ι ⊕ ι' ≃ κ` carries the product of
their product measures to the product measure over `κ`. -/
theorem measurePreserving_sumElim_comp_symm {ι ι' κ A : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    [MeasurableSpace A] (e : ι ⊕ ι' ≃ κ) (μ : κ → Measure A) [∀ k, SigmaFinite (μ k)] :
    MeasurePreserving (fun p : (ι → A) × (ι' → A) ↦ Sum.elim p.1 p.2 ∘ e.symm)
      ((Measure.pi fun i ↦ μ (e (.inl i))).prod (Measure.pi fun i ↦ μ (e (.inr i))))
      (Measure.pi μ) := by
  rw [← MeasurableEquiv.coe_sumPiEquivProdPi_symm_trans_arrowCongr']
  exact (measurePreserving_sumPiEquivProdPi_symm fun i ↦ μ (e i)).trans
    (measurePreserving_arrowCongr' (fun i ↦ μ (e i)) μ e (.refl A)
      fun i ↦ MeasurePreserving.id (μ (e i)))

end MeasureTheory
