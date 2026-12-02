/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

/-!
# Differential entropy

`TauCeti.differentialEntropy` is the negative of `TauCeti.boltzmannEntropy` relative to `volume`,
which is Lebesgue measure on finite-dimensional real Euclidean spaces. The codomain `EReal`
retains both infinite values.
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
@[simp] theorem differentialEntropy_eq_neg_boltzmannEntropy {X : Type*} [MeasureSpace X]
    {μ : Measure X} : differentialEntropy μ = -boltzmannEntropy volume μ := (rfl)

end TauCeti
