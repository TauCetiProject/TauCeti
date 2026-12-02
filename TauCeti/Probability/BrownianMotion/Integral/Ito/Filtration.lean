/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.Process.Filtration.Completion
public import TauCeti.Probability.Process.Filtration.NullAugmentation

/-!
# Filtration transport for the Itô stochastic integral

This module records preservation of `TauCeti.Probability.IsItoIntegral` under filtration
completion and null-set augmentation:

* `TauCeti.Probability.IsItoIntegral.completion`: ambient completion of the underlying probability
  space and filtration;
* `TauCeti.Probability.IsItoIntegral.nullAugment`: adjoining all ambient `P`-null sets;
* `TauCeti.Probability.IsItoIntegral.rightCont_nullAugment`: the usual right-continuous
  augmentation `(ℱ.nullAugment P).rightCont` under `P.completion`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti.Probability.IsItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W H I : ℝ≥0 → Ω → ℝ}

/-- Ambient completion preserves the Itô integral predicate on the raw filtration without changing
its time slices or approximating strategies. -/
theorem completion (hI : IsItoIntegral ℱ P W H I) :
    @IsItoIntegral (NullMeasurableSpace Ω P) _
      (ℱ.monoAmbient le_eventuallyMeasurableSpace) P.completion W H I where
  isStronglyPredictable := (isStronglyPredictable_monoAmbient_iff _).mpr hI.isStronglyPredictable
  ae_continuous := P.ae_completion.symm ▸ hI.ae_continuous
  exists_approx t := by
    obtain ⟨n, τ, a, hτ, ha, henergy, hgains⟩ := hI.exists_approx t
    exact ⟨n, τ, a, hτ, fun k j hj ↦ by
      -- `(ℱ.monoAmbient h) t` is `ℱ t` and `NullMeasurableSpace Ω P` is `Ω` definitionally,
      -- which `simp [Filtration.monoAmbient_apply]` cannot rewrite at implicit transparency.
      change StronglyMeasurable[ℱ (τ k j)] (a k j)
      exact ha k j hj,
      fun ε hε ↦ (henergy ε hε).congr fun _ ↦ Measure.completion_apply _ _,
      fun ε hε ↦ (hgains ε hε).congr fun _ ↦ Measure.completion_apply _ _⟩

/-- Adjoining ambient null sets under `P.completion` preserves the Itô integral predicate. -/
theorem nullAugment (hI : IsItoIntegral ℱ P W H I) :
    @IsItoIntegral (NullMeasurableSpace Ω P) _
      (ℱ.nullAugment P) P.completion W H I :=
  hI.completion.mono_filtration (ℱ.le_nullAugment P)

/-- An Itô integral on a raw filtration remains an Itô integral on the usual right-continuous
augmentation `(ℱ.nullAugment P).rightCont` under `P.completion`. -/
theorem rightCont_nullAugment (hI : IsItoIntegral ℱ P W H I) :
    @IsItoIntegral (NullMeasurableSpace Ω P) _
      (ℱ.nullAugment P).rightCont P.completion W H I :=
  hI.nullAugment.mono_filtration (ℱ.nullAugment P).le_rightCont

end TauCeti.Probability.IsItoIntegral
