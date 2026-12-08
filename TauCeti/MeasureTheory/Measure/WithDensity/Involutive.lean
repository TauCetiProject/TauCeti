/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Weighted measures along an involution

An almost everywhere measurable map `f` that sends a measure `μ` to a measure with a density
`ν.withDensity j` is quasi-measure-preserving from `μ` to `ν`
(`MeasureTheory.Measure.quasiMeasurePreserving_of_map_eq_withDensity`). Let a measurable
involution `f` send a measure `lam` to `lam.withDensity j`, so that `j` is the Jacobian factor of
`f` with respect to `lam`. Pushing `lam.withDensity φ` forward along `f` composes the density with
`f` and multiplies it by `j` (`MeasureTheory.Measure.map_withDensity_of_involutive`). Applying
`f` twice gives back `lam`, so for a σ-finite `lam` the Jacobian factors at `x` and `f x` multiply
to one almost everywhere (`MeasureTheory.Measure.ae_mul_comp_eq_one_of_involutive`).
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- An almost everywhere measurable map `f` that sends `μ` to a measure with a density with
respect to `ν` is quasi-measure-preserving from `μ` to `ν`. -/
theorem quasiMeasurePreserving_of_map_eq_withDensity {μ : Measure α} {ν : Measure β}
    {f : α → β} {j : β → ℝ≥0∞} (hf : AEMeasurable f μ) (hμ : μ.map f = ν.withDensity j) :
    QuasiMeasurePreserving f μ ν := by
  refine ⟨hf, ?_⟩
  rw [hμ]
  exact withDensity_absolutelyContinuous ν j

variable {lam : Measure α} {f : α → α} {j : α → ℝ≥0∞}

/-- Pushing a density forward along an involution `f` that maps `lam` to `lam.withDensity j`
composes the density with `f` and multiplies it by the Jacobian factor `j`. -/
theorem map_withDensity_of_involutive (hf : Measurable f) (hff : Function.Involutive f)
    (hj : AEMeasurable j lam) (hlam : lam.map f = lam.withDensity j) {φ : α → ℝ≥0∞}
    (hφ : AEMeasurable φ lam) :
    (lam.withDensity φ).map f = lam.withDensity fun x ↦ j x * φ (f x) := by
  have hqmp := quasiMeasurePreserving_of_map_eq_withDensity hf.aemeasurable hlam
  have hφf : AEMeasurable (φ ∘ f) lam := hφ.comp_quasiMeasurePreserving hqmp
  calc (lam.withDensity φ).map f = (lam.withDensity ((φ ∘ f) ∘ f)).map f := by
        rw [Function.comp_assoc, hff.comp_self, Function.comp_id]
    _ = (lam.withDensity j).withDensity (φ ∘ f) := by
        rw [map_withDensity_comp hf.aemeasurable (hφf.mono_ac hqmp.absolutelyContinuous), hlam]
    _ = lam.withDensity fun x ↦ j x * φ (f x) := (withDensity_mul₀ hj hφf).symm

/-- **The Jacobian factors of an involution multiply to one.** If a measurable involution `f`
maps the σ-finite measure `lam` to `lam.withDensity j`, then `j x * j (f x) = 1` for
`lam`-almost every `x`. -/
theorem ae_mul_comp_eq_one_of_involutive [SigmaFinite lam] (hf : Measurable f)
    (hff : Function.Involutive f) (hj : AEMeasurable j lam)
    (hlam : lam.map f = lam.withDensity j) :
    ∀ᵐ x ∂lam, j x * j (f x) = 1 := by
  have hqmp := quasiMeasurePreserving_of_map_eq_withDensity hf.aemeasurable hlam
  -- Applying `f` twice gives back `lam`, so `lam.withDensity (j * j ∘ f) = lam`.
  have h : lam.withDensity 1 = lam.withDensity fun x ↦ j x * j (f x) :=
    calc lam.withDensity 1 = (lam.map f).map f := by
          simp [map_map hf hf, hff.comp_self]
      _ = lam.withDensity fun x ↦ j x * j (f x) := by
          rw [hlam, map_withDensity_of_involutive hf hff hj hlam hj]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite aemeasurable_const
    (hj.mul (hj.comp_quasiMeasurePreserving hqmp))).1 h] with x hx
  exact hx.symm

end MeasureTheory.Measure
