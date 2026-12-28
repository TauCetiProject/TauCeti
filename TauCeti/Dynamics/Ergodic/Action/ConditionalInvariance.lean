/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Probability.Kernel.Condexp
import TauCeti.Dynamics.Ergodic.Factor.KernelProduct
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# Invariance from conditional laws

If a measurable map preserves almost every conditional law, it preserves the
original measure. For an action, we can check this one scalar at a time.
The exceptional null set can depend on the scalar.

One application uses the conditional laws for the invariant σ-algebra of a
second action. In the opposite leaf argument of Margulis and Tomanov, the
symmetries of those laws give symmetries of the original measure.
See *Invariant measures for actions of unipotent groups over local fields on
homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A measurable map that preserves almost every conditional law of a finite
measure preserves the measure itself. -/
theorem measurePreserving_of_ae_condExpKernel (hm : m ≤ mX) {f : X → X} (hf : Measurable f)
    (h : ∀ᵐ x ∂μ, MeasurePreserving f (condExpKernel μ m x) (condExpKernel μ m x)) :
    MeasurePreserving f μ μ := by
  let κ : Kernel X X := (condExpKernel μ m).comap id (measurable_id'' hm)
  have hκ : ∀ᵐ x ∂μ, MeasurePreserving f (κ x) (κ x) := by
    simpa only [κ, Kernel.comap_apply, id_eq] using h
  have he : κ ∘ₘ μ = μ := Probability.comap_condExpKernel_comp hm
  rw [← he]
  exact measurePreserving_kernel_comp_of_ae hf hκ

/-- A measure is invariant if each scalar preserves almost every conditional law.
The exceptional set need not be uniform in the scalar. -/
@[to_additive
/-- A measure is invariant if each translation preserves almost every conditional law.
The exceptional set need not be uniform in the translation. -/]
theorem smulInvariantMeasure_of_forall_ae_measurePreserving_condExpKernel
    {H : Type*} [SMul H X] (hm : m ≤ mX)
    (h : ∀ g : H, ∀ᵐ x ∂μ, MeasurePreserving (g • ·) (condExpKernel μ m x)
      (condExpKernel μ m x)) :
    SMulInvariantMeasure H X μ := by
  let κ : Kernel X X := (condExpKernel μ m).comap id (measurable_id'' hm)
  have hκ : ∀ g : H, ∀ᵐ x ∂μ, MeasurePreserving (g • ·) (κ x) (κ x) := by
    simpa only [κ, Kernel.comap_apply, id_eq] using h
  have he : κ ∘ₘ μ = μ := Probability.comap_condExpKernel_comp hm
  rw [← he]
  exact MeasureTheory.smulInvariantMeasure_comp_of_forall_ae hκ

end TauCeti
