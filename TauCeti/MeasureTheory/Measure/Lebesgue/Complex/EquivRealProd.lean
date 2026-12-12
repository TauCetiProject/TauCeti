/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Almost-everywhere statements along the real coordinates of the plane

The identification `Complex.equivRealProdCLM : ℂ ≃ ℝ × ℝ`, `s + i t ↦ (s, t)`, preserves Lebesgue
measure. So an almost-everywhere statement on a measurable set `S ⊆ ℝ × ℝ` holds almost everywhere
on its preimage `equivRealProdCLM ⁻¹' S ⊆ ℂ`, read through `equivRealProdCLM`
(`Complex.ae_restrict_preimage_equivRealProdCLM`).
-/

public section

open MeasureTheory

namespace Complex

/-- An almost-everywhere statement on a measurable set `S ⊆ ℝ × ℝ` holds almost everywhere on the
preimage of `S` in `ℂ`, read through the measure-preserving map `z ↦ (re z, im z)`. -/
theorem ae_restrict_preimage_equivRealProdCLM {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {P : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂volume.restrict S, P z) :
    ∀ᵐ z ∂volume.restrict (equivRealProdCLM ⁻¹' S), P (equivRealProdCLM z) :=
  ((coe_measurableEquivRealProd_eq_equivRealProdCLM ▸
    volume_preserving_equiv_real_prod).restrict_preimage hS).quasiMeasurePreserving.ae h

end Complex
