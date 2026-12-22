/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ergodic.Decomposition
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.KernelMixture
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# Entropy of the ergodic components

Jacobs' formula applied to the invariant conditional kernel expresses the entropy of a
measurable endomorphism as the integral of the entropies of its ergodic components.
-/

public section

open MeasureTheory ProbabilityTheory Filter MeasurableSpace

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} {T : X → X}

/-- The entropy of the ergodic component is measurable almost everywhere. -/
theorem _root_.MeasureTheory.MeasurePreserving.aemeasurable_measureEntropy_ergodicComponentKernel
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    AEMeasurable (fun x ↦ measureEntropy (ergodicComponentKernel μ T x) T) μ := by
  let κ : Kernel X X := (ergodicComponentKernel μ T).comap id (measurable_id'' (invariants_le T))
  apply aemeasurable_measureEntropy_kernel (κ := κ) hT.measurable
  simpa only [κ, Kernel.comap_apply, id_eq] using hT.ae_measurePreserving_ergodicComponentKernel

/-- The entropy of an invariant probability is the integral of its ergodic component
entropies, allowing infinite entropy. -/
theorem _root_.MeasureTheory.MeasurePreserving.measureEntropy_eq_lintegral_ergodicComponentKernel
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) :
    measureEntropy μ T = ∫⁻ x, measureEntropy (ergodicComponentKernel μ T x) T ∂μ := by
  let κ : Kernel X X := (ergodicComponentKernel μ T).comap id (measurable_id'' (invariants_le T))
  have hκ : ∀ᵐ x ∂μ, MeasurePreserving T (κ x) (κ x) := by
    simpa only [κ, Kernel.comap_apply, id_eq] using hT.ae_measurePreserving_ergodicComponentKernel
  have hμ : κ ∘ₘ μ = μ := Probability.comap_condExpKernel_comp (invariants_le T)
  let : Nonempty X := nonempty_of_isProbabilityMeasure μ
  simpa only [hμ, κ, Kernel.comap_apply, id_eq] using measureEntropy_kernel_comp hT.measurable hκ

end TauCeti
