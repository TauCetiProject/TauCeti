/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Dynamics.Ergodic.Factor
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Factor maps of a joint kernel law

Under the product of the identity on the parameter and a state transformation, the coordinate
projections of a joint kernel law are factor maps. The joint law and its state marginal are
invariant when almost every kernel measure is invariant.
-/

public section

open MeasureTheory ProbabilityTheory Filter

namespace TauCeti

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
  {ρ : Measure S} [SFinite ρ] {κ : Kernel S X} [IsSFiniteKernel κ] {T : X → X}

/-- If almost every kernel measure is invariant, the joint kernel law is invariant under the
product of the identity with the state map. -/
theorem measurePreserving_compProd_of_ae (hT : Measurable T)
    (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) :
    MeasurePreserving (Prod.map id T) (ρ ⊗ₘ κ) (ρ ⊗ₘ κ) := by
  refine ⟨measurable_id.prodMap hT, ?_⟩
  rw [← Measure.compProd_map hT]
  exact Measure.compProd_congr (hκ.mono fun s hs ↦ (Kernel.map_apply _ hT _).trans hs.map_eq)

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
  IsFactorMap.snd_compProd.measurePreserving_target (measurePreserving_compProd_of_ae hT hκ) hT

end TauCeti
