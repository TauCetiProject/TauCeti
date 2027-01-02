/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.LevyEquivalence

/-!
# Convergence in probability of random scalar multiples

For a series of fixed vectors multiplied by random scalars, convergence in probability gives
an a.e. strongly measurable limit. With independent coefficients, Lévy's equivalence theorem
also gives almost sure convergence. Neither conclusion requires a separable target.
-/

public section

open MeasureTheory Filter Topology
open TauCeti.Probability (partialSum aestronglyMeasurable_partialSum)

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [TopologicalSpace 𝕜]
  [TopologicalSpace.PseudoMetrizableSpace 𝕜] [SecondCountableTopology 𝕜]
  [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SeminormedAddCommGroup E]
  [SMul 𝕜 E] [ContinuousSMul 𝕜 E] {μ : Measure Ω} {a : ℕ → Ω → 𝕜} {x : ℕ → E} {S : Ω → E}

/-- The limit in probability of a series of random scalar multiples of fixed vectors is
almost everywhere strongly measurable. -/
theorem MeasureTheory.TendstoInMeasure.aestronglyMeasurable_of_partialSum_smul
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S)
    (ha : ∀ i, AEMeasurable (a i) μ) : AEStronglyMeasurable S μ :=
  hc.aestronglyMeasurable fun _ ↦
    aestronglyMeasurable_partialSum fun i _ ↦ (ha i).aestronglyMeasurable.smul_const (x i)

namespace ProbabilityTheory

/-- If the partial sums of a series with independent scalar coefficients converge in
probability, they also converge almost surely to the same limit. -/
theorem iIndepFun.ae_tendsto_partialSum_smul_of_tendstoInMeasure (hi : iIndepFun a μ)
    (ha : ∀ i, AEMeasurable (a i) μ)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum (fun i ω ↦ a i ω • x i) n ω) atTop (𝓝 (S ω)) := by
  borelize E
  have hind : iIndepFun (fun i ω ↦ a i ω • x i) μ :=
    hi.comp (fun i z ↦ z • x i) fun i ↦ (continuous_id.smul continuous_const).measurable
  exact hind.ae_tendsto_partialSum_of_tendstoInMeasure_of_aestronglyMeasurable
    (fun i ↦ (ha i).aestronglyMeasurable.smul_const (x i)) hc

end ProbabilityTheory
