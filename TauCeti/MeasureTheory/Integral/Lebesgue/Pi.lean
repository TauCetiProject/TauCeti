/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Data.List.Rotate
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Relabelling the coordinates in lower integrals over finite products

A bijection of the index types carries a finite product measure to the product of the relabelled
factors (`TauCeti.measurePreserving_pi_comp_equiv`). Since it is a measurable equivalence, the
lower integrals of all functions agree, measurable or not.

## Main statements

* `TauCeti.lintegral_pi_comp_equiv`: relabelling the coordinates along a bijection preserves lower
  integrals.
* `MeasureTheory.Measure.lintegral_pi_ofFn_rotate`: for a product of `n` copies of a measure,
  rotating the word of the coordinates preserves lower integrals.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- Relabelling the coordinates of a finite product measure along a bijection `e` of index types
does not change lower integrals. The factors and the function are arbitrary. -/
theorem lintegral_pi_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {α : κ → Type*}
    [∀ k, MeasurableSpace (α k)] (μ : ∀ k, Measure (α k)) (e : ι ≃ κ)
    (f : (∀ i, α (e i)) → ℝ≥0∞) :
    ∫⁻ x, f (fun i ↦ x (e i)) ∂Measure.pi μ = ∫⁻ x, f x ∂Measure.pi fun i ↦ μ (e i) :=
  (measurePreserving_pi_comp_equiv μ e).lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft α e).symm.measurableEmbedding f

end TauCeti

namespace MeasureTheory.Measure

/-- Rotating the word `x 0, …, x (n - 1)` of the coordinates of a product of `n` copies of a measure
does not change the lower integral of a function of this word. The measure and the function are
arbitrary. -/
theorem lintegral_pi_ofFn_rotate {β : Type*} [MeasurableSpace β] (μ : Measure β) (n i : ℕ)
    (f : List β → ℝ≥0∞) :
    ∫⁻ x, f ((List.ofFn x).rotate i) ∂Measure.pi (fun _ : Fin n ↦ μ) =
      ∫⁻ x, f (List.ofFn x) ∂Measure.pi fun _ : Fin n ↦ μ := by
  simp only [← List.ofFn_comp_finRotate_pow]
  exact TauCeti.lintegral_pi_comp_equiv (fun _ ↦ μ) (finRotate n ^ i) fun x ↦ f (List.ofFn x)

end MeasureTheory.Measure
