/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Dynamics.Ergodic.Factor
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Factor maps of a joint kernel law

Under the product of the identity on the parameter and a state transformation, the coordinate
projections of a joint kernel law are factor maps. The state marginal (the kernel mixture)
is invariant when almost every kernel measure is invariant.
-/

public section

open MeasureTheory ProbabilityTheory Filter

namespace TauCeti

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
  {ρ : Measure S} [SFinite ρ] {κ : Kernel S X} [IsSFiniteKernel κ] {T : X → X}

omit [IsSFiniteKernel κ] in
/-- The first projection is a factor of the joint law, with identity dynamics on the
parameter. -/
theorem IsFactorMap.fst_compProd [IsMarkovKernel κ] :
    IsFactorMap Prod.fst (Prod.map id T) id (ρ ⊗ₘ κ) ρ :=
  IsFactorMap.of_semiconj ⟨measurable_fst, Measure.fst_compProd ρ κ⟩ fun _ ↦ rfl

/-- The second projection is a factor of the joint law with the kernel mixture as its
marginal. -/
theorem IsFactorMap.snd_compProd :
    IsFactorMap Prod.snd (Prod.map id T) T (ρ ⊗ₘ κ) (κ ∘ₘ ρ) :=
  IsFactorMap.of_semiconj ⟨measurable_snd, Measure.snd_compProd ρ κ⟩ fun _ ↦ rfl

/-- If almost every fiber is invariant, the mixture is invariant. -/
theorem measurePreserving_kernel_comp_of_ae (hT : Measurable T)
    (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) :
    MeasurePreserving T (κ ∘ₘ ρ) (κ ∘ₘ ρ) :=
  IsFactorMap.snd_compProd.measurePreserving_target ((MeasurePreserving.id ρ).compProd hT hκ) hT

end TauCeti
