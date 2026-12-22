/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Integrability on finite spaces

On a finite space with a finite measure, every almost everywhere strongly measurable function is
integrable (`MeasureTheory.AEStronglyMeasurable.integrable_of_finite`), and evaluating an almost
everywhere strongly measurable field of continuous linear maps on an almost everywhere strongly
measurable vector is integrable (`MeasureTheory.AEStronglyMeasurable.integrable_apply_of_finite`),
whatever the σ-algebra; for `W = 𝕜` this is the pairing of dual-valued and vector-valued functions.
Mathlib's `MeasureTheory.Integrable.of_finite` asks for measurable singletons instead, which fails
for the coarse σ-algebras of a filtration on a finite probability space; here the finiteness of the
integral comes from `MeasureTheory.HasFiniteIntegral.of_finite` and the measurability is given or
comes from the pairing.
-/

public section

namespace MeasureTheory.AEStronglyMeasurable

variable {α : Type*} [MeasurableSpace α] [Finite α] {μ : Measure α} [IsFiniteMeasure μ]

/-- On a finite space with a finite measure, every almost everywhere strongly measurable function
is integrable, whatever the σ-algebra. -/
theorem integrable_of_finite {β : Type*} [NormedAddCommGroup β] {f : α → β}
    (hf : AEStronglyMeasurable f μ) : Integrable f μ :=
  ⟨hf, .of_finite⟩

/-- On a finite space with a finite measure, evaluating an almost everywhere strongly measurable
field of continuous linear maps on an almost everywhere strongly measurable vector is
integrable. -/
theorem integrable_apply_of_finite {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {f : α → V →L[𝕜] W} {g : α → V} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) : Integrable (fun x ↦ f x (g x)) μ :=
  ((ContinuousLinearMap.id 𝕜 (V →L[𝕜] W)).aestronglyMeasurable_comp₂ hf hg).integrable_of_finite

end MeasureTheory.AEStronglyMeasurable
