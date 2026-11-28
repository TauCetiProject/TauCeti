/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Condexp
public import TauCeti.InformationTheory.CondExpPartitionEntropy.Countable
public import TauCeti.InformationTheory.PartitionEntropy.Kernel

/-!
# The conditional-kernel formula for partition entropy

On a standard Borel space, the conditional entropy of a countable label given a sub-σ-algebra
equals the average of the label entropy under the conditional law given that σ-algebra.
The two pointwise entropy functions agree almost everywhere, since the conditional kernel
gives the conditional probabilities of all atoms simultaneously.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory

namespace TauCeti

variable {X ι : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [Countable ι] {a : X → ι}

/-- The entropy under the conditional law agrees almost everywhere with the sum computed from
conditional probabilities, for a countable label with measurable atoms. -/
theorem ae_countablePartitionEntropy_condExpKernel_eq (hm : m ≤ mX)
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    (fun x ↦ countablePartitionEntropy (condExpKernel μ m x) a) =ᵐ[μ]
      fun x ↦ ∑' i, ENNReal.ofReal (negMulLog (condAtomProb μ m a i x)) := by
  have ha' (i : ι) : (fun x ↦ (condExpKernel μ m x).real (a ⁻¹' {i})) =ᵐ[μ]
      condAtomProb μ m a i := by
    rw [condAtomProb_def]
    exact condExpKernel_ae_eq_condExp hm (ha i)
  filter_upwards [ae_all_iff.2 ha'] with x hx
  rw [countablePartitionEntropy_def]
  exact tsum_congr fun i ↦ by rw [hx i]

/-- The conditional entropy given a sub-σ-algebra is the integral of the label entropy under
its conditional law. -/
theorem condExpCountablePartitionEntropy_eq_lintegral_condExpKernel (hm : m ≤ mX)
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    condExpCountablePartitionEntropy μ m a =
      ∫⁻ x, countablePartitionEntropy (condExpKernel μ m x) a ∂μ := by
  rw [condExpCountablePartitionEntropy_def]
  exact lintegral_congr_ae (ae_countablePartitionEntropy_condExpKernel_eq hm ha).symm

end TauCeti
