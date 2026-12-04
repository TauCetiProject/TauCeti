/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

/-!
# Differential entropy

`TauCeti.differentialEntropy` is the negative of `TauCeti.boltzmannEntropy` relative to `volume`,
which is Lebesgue measure on finite-dimensional real Euclidean spaces. The codomain `EReal`
retains both infinite values. `TauCeti.differentialEntropy_map_of_measurePreserving` gives
invariance under volume-preserving measurable equivalences via internal energy.
`TauCeti.differentialEntropy_map_add_right` specializes this to right translation.
-/

public section

open MeasureTheory

namespace TauCeti

/-- The differential entropy of `μ` relative to the canonical measure `volume`, with values
in `EReal`. For probability densities `p` on Euclidean space with `p log p` integrable this
agrees with Polyanskiy–Wu, Definition 2.6. -/
noncomputable def differentialEntropy {X : Type*} [MeasureSpace X] (μ : Measure X) : EReal :=
  -boltzmannEntropy volume μ

/-- Differential entropy is the negative of Boltzmann entropy relative to `volume`. -/
theorem differentialEntropy_eq_neg_boltzmannEntropy {X : Type*} [MeasureSpace X]
    {μ : Measure X} : differentialEntropy μ = -boltzmannEntropy volume μ := (rfl)

/-- A measurable equivalence preserving σ-finite `volume` preserves differential entropy,
including infinite values. -/
theorem differentialEntropy_map_of_measurePreserving {X : Type*} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] (e : X ≃ᵐ X)
    (he : MeasurePreserving e volume volume) (μ : Measure X) :
    differentialEntropy (μ.map e) = differentialEntropy μ := by
  have h : internalEnergy (fun r ↦ r * Real.log r) (volume.map e) (μ.map e) =
      internalEnergy (fun r ↦ r * Real.log r) volume μ := e.internalEnergy_map
  rw [he.map_eq] at h
  simp only [differentialEntropy_eq_neg_boltzmannEntropy, boltzmannEntropy_def, h]

/-- Right translation preserves differential entropy for a σ-finite right-invariant `volume`,
in particular Lebesgue measure on finite-dimensional Euclidean space, without any finiteness
assumption on the entropy (Polyanskiy–Wu, Theorem 2.7 (b)). -/
theorem differentialEntropy_map_add_right {G : Type*} [AddGroup G] [MeasureSpace G]
    [MeasurableAdd G] [SigmaFinite (volume : Measure G)]
    [Measure.IsAddRightInvariant (volume : Measure G)]
    (a : G) (μ : Measure G) :
    differentialEntropy (μ.map (· + a)) = differentialEntropy μ :=
  differentialEntropy_map_of_measurePreserving (MeasurableEquiv.addRight a)
    (measurePreserving_add_right volume a) μ

end TauCeti
