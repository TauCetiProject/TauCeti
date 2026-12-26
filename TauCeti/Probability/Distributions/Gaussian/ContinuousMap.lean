/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Convex.PartitionOfUnity
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.MeasureTheory.Measure.Comap
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Limit
import TauCeti.Probability.RandomField.GaussianField.Basic

/-!
# Continuous Gaussian processes as Gaussian vectors in the space of continuous maps

Let `K` be a compact metrizable space and `F` a separable normed space. A random continuous map
`X : Ω → C(K, F)` whose evaluations form a Gaussian process has a Gaussian law on `C(K, F)`: every
continuous linear functional of `X`, not only the finite combinations of evaluations, is a real
Gaussian variable. This makes the theory of Gaussian measures on Banach spaces, such as Fernique's
theorem and the description of the support, available for the laws of continuous Gaussian
processes.

The proof approximates a path `x` by the finite combinations `∑ i, ρ i • x (t i)` of its values,
where `ρ` is a partition of unity subordinate to a cover by small balls centred at the `t i`
(`ContinuousMap.exists_tendsto_sum_smul_eval`).

The law on `C(T, ℝ)` of a random continuous map whose evaluations form a real Gaussian process is
determined by the means and covariances of these evaluations; here `T` is second countable and
locally compact, but need not be compact.

## Main results

* `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_continuousMap`: a continuous Gaussian process
  has a Gaussian law on `C(K, F)`.
* `ProbabilityTheory.IsGaussianProcess.continuousLinearMap_apply`: a continuous linear map between
  spaces of continuous maps sends continuous Gaussian processes to continuous Gaussian processes.
* `ProbabilityTheory.IsGaussianProcess.map_continuousMap_eq`: two continuous real Gaussian processes
  with the same means and covariances have the same law on `C(T, ℝ)`, for `T` second countable and
  locally compact.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

/-- **A continuous Gaussian process is a Gaussian vector.** If the evaluations of a random
continuous map `X` on a compact metrizable space form a Gaussian process, then `X` has a Gaussian
law on `C(K, F)`. -/
theorem ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_continuousMap {K F : Type*}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → C(K, F)} (hX : IsGaussianProcess (fun t ω ↦ X ω t) P) : HasGaussianLaw X P := by
  obtain ⟨J, ρ, hρ⟩ := ContinuousMap.exists_tendsto_sum_smul_eval K F
  let L (n : ℕ) : (J n → F) →L[ℝ] C(K, F) :=
    { toFun := fun v ↦ ∑ i, ρ n i • ContinuousMap.const K (v i)
      map_add' := fun v w ↦ by
        ext t
        simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext t
        simp [Finset.smul_sum, smul_comm c]
      cont := ContinuousMap.continuous_of_continuous_uncurry _ (by
        simp only [Function.uncurry_def, FunLike.coe_sum, Finset.sum_apply,
          ContinuousMap.smul_apply', ContinuousMap.const_apply]
        fun_prop) }
  exact hasGaussianLaw_of_ae_tendsto (fun n ↦ (hX.hasGaussianLaw (J n)).map_fun (L n))
    (ContinuousMap.aemeasurable_iff_eval.2 hX.aemeasurable)
    (ae_of_all P fun ω ↦ hρ (X ω))

/-- A continuous linear map `L : C(K, F) → C(K', F')` sends continuous Gaussian processes to
Gaussian processes. The map `L` may depend on the whole path, as an integral operator does. -/
theorem ProbabilityTheory.IsGaussianProcess.continuousLinearMap_apply {K K' F F' : Type*}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    [TopologicalSpace K']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [MeasurableSpace F'] [BorelSpace F']
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → C(K, F)} (hX : IsGaussianProcess (fun t ω ↦ X ω t) P)
    (L : C(K, F) →L[ℝ] C(K', F')) : IsGaussianProcess (fun t ω ↦ L (X ω) t) P :=
  hX.hasGaussianLaw_continuousMap.isGaussianProcess_apply fun t ↦ ContinuousMap.evalCLM ℝ t ∘L L

/-- **The law of a continuous Gaussian process is determined by its means and covariances.** Let `X`
and `X'` be random continuous real maps on a second countable locally compact space, possibly on
different probability spaces. If their evaluations form Gaussian processes with the same means and
the same covariances, then `X` and `X'` have the same law on `C(T, ℝ)`. -/
theorem ProbabilityTheory.IsGaussianProcess.map_continuousMap_eq {T : Type*} [TopologicalSpace T]
    [SecondCountableTopology T] [LocallyCompactSpace T] {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} {X : Ω → C(T, ℝ)}
    {X' : Ω' → C(T, ℝ)} (hX : IsGaussianProcess (fun t ω ↦ X ω t) P)
    (hX' : IsGaussianProcess (fun t ω ↦ X' ω t) P')
    (hmean : ∀ t, ∫ ω, X ω t ∂P = ∫ ω, X' ω t ∂P')
    (hcov : ∀ s t, cov[fun ω ↦ X ω s, fun ω ↦ X ω t; P] =
      cov[fun ω ↦ X' ω s, fun ω ↦ X' ω t; P']) :
    P.map X = P'.map X' := by
  have hm : AEMeasurable X P := ContinuousMap.aemeasurable_iff_eval.2 hX.aemeasurable
  have hm' : AEMeasurable X' P' := ContinuousMap.aemeasurable_iff_eval.2 hX'.aemeasurable
  have hcoe : Measurable fun γ : C(T, ℝ) ↦ (γ : T → ℝ) := ContinuousMap.measurable_coeFun
  -- It suffices that the laws agree on `T → ℝ`, where they are laws of Gaussian fields.
  refine Measure.map_injective_of_comap ContinuousMap.measurableSpace_eq_comap_coe ?_
  rw [AEMeasurable.map_map_of_aemeasurable hcoe.aemeasurable hm,
    AEMeasurable.map_map_of_aemeasurable hcoe.aemeasurable hm']
  exact TauCeti.map_eq_of_isGaussianProcess (hcoe.comp_aemeasurable hm)
    (hcoe.comp_aemeasurable hm') hX hX' hmean hcov
