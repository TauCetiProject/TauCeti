/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import TauCeti.Dynamics.Ergodic.Factor.KernelProduct
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Ergodic.MeasureEntropy.KernelMixture
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The free energy of an average of invariant probabilities

Let `T` be a continuous map of a compact metric space with finite topological entropy, `φ` a
continuous potential and `κ` a Markov kernel whose fibres `κ s` are invariant probabilities for
almost every `s`. The real free energies `h_{κ s}(T) + ∫ φ dκ s` are integrable over a
probability `ρ`, and their integral is the free energy of the average `κ ∘ₘ ρ`. So the free energy
is affine for averages over a kernel, for instance over the ergodic decomposition.

## Main results

* `TauCeti.integrable_toReal_measureEntropy_kernel`: the real entropies of the fibres are
  integrable.
* `TauCeti.integrable_toReal_measureEntropy_add_integral_kernel`: so are their real free energies.
* `TauCeti.toReal_measureEntropy_add_integral_kernel_comp`: the real free energy of the average is
  the average of the real free energies.
-/

public section

open Dynamics MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {X S : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : X → X} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ] {κ : Kernel S X}
  [IsMarkovKernel κ]

/-- With finite topological entropy, the real entropies of a kernel of invariant probabilities are
integrable. -/
theorem integrable_toReal_measureEntropy_kernel (hT : Continuous T)
    (hfin : coverEntropy T univ < ⊤) (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) :
    Integrable (fun s ↦ (measureEntropy (κ s) T).toReal) ρ := by
  have hne := measureEntropy_ne_top_of_coverEntropy_lt_top
    (measurePreserving_kernel_comp_of_ae hT.measurable hκ) hfin
  exact integrable_toReal_of_lintegral_ne_top (aemeasurable_measureEntropy_kernel hT.measurable hκ)
    (by rwa [← measureEntropy_kernel_comp hT.measurable hκ])

/-- With finite topological entropy, the real free energies `h_{κ s}(T) + ∫ φ dκ s` of a kernel of
invariant probabilities are integrable. -/
theorem integrable_toReal_measureEntropy_add_integral_kernel (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) :
    Integrable (fun s ↦ (measureEntropy (κ s) T).toReal + ∫ x, φ x ∂κ s) ρ :=
  (integrable_toReal_measureEntropy_kernel hT hfin hκ).fun_add
    (Measure.integrable_integral_bind κ.aemeasurable (φ.integrable _))

/-- With finite topological entropy, the real free energy of an average of invariant probabilities
is the average of their real free energies. -/
theorem toReal_measureEntropy_add_integral_kernel_comp (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) :
    (measureEntropy (κ ∘ₘ ρ) T).toReal + ∫ x, φ x ∂(κ ∘ₘ ρ) =
      ∫ s, ((measureEntropy (κ s) T).toReal + ∫ x, φ x ∂κ s) ∂ρ := by
  rw [integral_add (integrable_toReal_measureEntropy_kernel hT hfin hκ)
      (Measure.integrable_integral_bind κ.aemeasurable (φ.integrable _)),
    integral_toReal (aemeasurable_measureEntropy_kernel hT.measurable hκ),
    ← measureEntropy_kernel_comp hT.measurable hκ,
    Measure.integral_bind κ.aemeasurable (φ.integrable _)]
  filter_upwards [hκ] with s h
  exact (measureEntropy_ne_top_of_coverEntropy_lt_top h hfin).lt_top

end TauCeti
