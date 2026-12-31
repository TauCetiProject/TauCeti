/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.Independence.IdenticallyDistributed
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Moments
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.Probability.Distributions.Stable.LevyMeasure.SpectrallyPositiveStableTriplet
/-!
# Centered offspring sums with a stable limit

For an offspring law `ν` on `ℕ`, the centered coordinates `X i ω = ω i - 1` of the infinite product
law `Measure.infinitePi (fun _ => ν)` are independent and identically distributed with law
`ν.map (fun k => (k : ℝ) - 1)`. When the integrals of bounded continuous functions of the
normalized partial sums converge to those of a probability law `Q`, the sums converge in
distribution to `Q`. For the spectrally positive stable law `S₀(α, 1, s_α, m_α)`, this implies that
an eventually positive norming tends to infinity, the offspring mean is `1`, and `ν` is not the
point mass at `1`.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.iIndepFun Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-- The centered coordinates `(ω i : ℝ) - 1` of the infinite product law of `ν` are independent
and identically distributed with law `ν.map (fun k => (k : ℝ) - 1)`. -/
theorem isIndependentIdenticallyDistributed_centered_infinitePi {ν : Measure ℕ}
    [IsProbabilityMeasure ν] :
    IsIndependentIdenticallyDistributed (Measure.infinitePi fun _ : ℕ => ν)
      (fun i (ω : ℕ → ℕ) => (ω i : ℝ) - 1)
      (ν.map fun k : ℕ => (k : ℝ) - 1) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hhiid : IsIndependentIdenticallyDistributed P (fun i (ω : ℕ → ℕ) => ω i) ν :=
    Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) ν
  simpa only [P, X, Function.comp_def] using
    hhiid.comp (f := fun k : ℕ => (k : ℝ) - 1) Measurable.of_discrete
/-- The normalized partial sums of the centered infinite-product walk converge in distribution to
a law `Q` whenever their bounded-continuous test-function integrals converge to those of `Q`. -/
theorem tendstoInDistribution_sum_centered_infinitePi {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {B : ℕ → ℝ}
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1))
      / B n) ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) :
    TendstoInDistribution (fun n (ω : ℕ → ℕ) =>
      (∑ i ∈ Finset.range n, ((ω i : ℝ) - 1)) / B n) atTop id
      (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν) Q := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  refine tendstoInDistribution_of_forall_integral_tendsto ?_ ?_
  · intro n
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hhiid.identDistrib i 0).aemeasurable_fst).div_const (B n)
  · intro F; simpa only [P, X, id_eq] using hconv F
/-- If the sums of `x i - 1` for an offspring law `ν` converge in distribution to a stable law `Q`
with index `α > 1` along an eventually positive norming `B`, then `B → ∞`, the centered
coordinate `ω ↦ (ω 0 : ℝ) - 1` is integrable against the infinite product law of `ν`, and its
integral vanishes. -/
theorem
    tendsto_norming_atTop_and_integrable_centered_and_integral_eq_zero_of_tendstoInDistribution
    {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {B : ℕ → ℝ} (hQ : IsStableLawWithIndex α Q) (hα : 1 < α)
    (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1))
      / B n) ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) :
    Tendsto B atTop atTop ∧
      Integrable (fun ω : ℕ → ℕ => (ω 0 : ℝ) - 1) (Measure.infinitePi fun _ : ℕ => ν) ∧
      ∫ ω : ℕ → ℕ, ((ω 0 : ℝ) - 1) ∂(Measure.infinitePi fun _ : ℕ => ν) = 0 := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n)
      atTop id (fun _ : ℕ => P) Q := by
    have h := tendstoInDistribution_sum_centered_infinitePi (Q := Q) hconv
    simpa only [P, X] using h
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hindep : iIndepFun X P := by simpa only [P, X] using hhiid.iIndepFun
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => by
    simpa only [P, X] using hhiid.identDistrib i 0
  obtain ⟨hBtop, hX0int, hmean⟩ :=
    tendsto_norming_atTop_and_integrable_and_integral_eq_zero_of_tendstoInDistribution
      hindep hident hQ hα hB hconvQ
  refine ⟨hBtop, ?_, ?_⟩
  · simpa only [P, X] using hX0int
  · simpa only [P, X] using hmean
/-- If the sums of `x i - 1` for an offspring law `ν` converge in distribution to a stable law `Q`
with index `α > 1` along an eventually positive norming `B`, then `ν` is critical. -/
theorem offspringMean_eq_one_of_tendstoInDistribution {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} {Q : Measure ℝ} {B : ℕ → ℝ}
    (hQ : IsStableLawWithIndex α Q) (hα : 1 < α) (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1))
      / B n) ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) :
    ν.offspringMean = 1 := by
  have hQprob : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let : IsProbabilityMeasure Q := hQprob
  obtain ⟨_, hX0int, hX0mean⟩ :=
    tendsto_norming_atTop_and_integrable_centered_and_integral_eq_zero_of_tendstoInDistribution
      hQ hα hB hconv
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  have hcast_mean : ∫ ω : ℕ → ℕ, (ω 0 : ℝ) ∂P = 1 := by
    have h1 : (fun ω : ℕ → ℕ => (ω 0 : ℝ)) = fun ω => ((ω 0 : ℝ) - 1) + 1 := by
      funext ω; ring
    rw [h1, integral_add hX0int (integrable_const (1 : ℝ)), hX0mean]
    simp
  have hν_eq : ∫ k : ℕ, (k : ℝ) ∂ν = 1 := by
    rw [← Measure.integral_natCast_eval_infinitePi ν 0]
    simpa only [P] using hcast_mean
  have hintν : Integrable (fun k : ℕ => (k : ℝ)) ν :=
    Integrable.of_integral_ne_zero (by rw [hν_eq]; norm_num)
  rw [Measure.offspringMean_eq_ofReal_integral hintν, hν_eq]
  simp
/-- Let `ν` be an offspring law whose centered Łukasiewicz walk has the spectrally positive
`α`-stable limit `S₀(α, 1, s_α, m_α)` along an eventually positive norming `B`, for `1 < α < 2`.
Then `B → ∞`, the centered coordinate `ω ↦ (ω 0 : ℝ) - 1` is integrable against the infinite
product law of `ν`, and its integral vanishes. -/
theorem
    tendsto_norming_atTop_and_integrable_centered_and_integral_eq_zero_of_tendsto_stableMeasure
    {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ}
    (hα : α ∈ Ioo 1 2) (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1))
      / B n) ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y
        ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) :
    Tendsto B atTop atTop ∧
      Integrable (fun ω : ℕ → ℕ => (ω 0 : ℝ) - 1) (Measure.infinitePi fun _ : ℕ => ν) ∧
      ∫ ω : ℕ → ℕ, ((ω 0 : ℝ) - 1) ∂(Measure.infinitePi fun _ : ℕ => ν) = 0 := by
  have hQ : IsStableLawWithIndex α
      (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    isStableLawWithIndex_stableMeasure_stableScale hα
  let : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    hQ.isProbabilityMeasure
  exact tendsto_norming_atTop_and_integrable_centered_and_integral_eq_zero_of_tendstoInDistribution
    hQ hα.1 hB hconv
/-- An offspring law with a nondegenerate limit in distribution for its centered infinite-product
walk is not the point mass at `1`. -/
theorem measure_singleton_one_ne_one_of_tendstoInDistribution {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {Q : Measure ℝ} [IsProbabilityMeasure Q] {B : ℕ → ℝ}
    (hQ : ¬ IsDegenerate Q) (hconv : ∀ F : ℝ →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
      ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) : ν {1} ≠ 1 := by
  intro h1eq
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_centered_infinitePi (ν := ν) (Q := Q) hconv
  have hconvQ0 : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n)
      atTop id (fun _ : ℕ => P) Q := by
    simpa only [sub_zero, P, X] using hconvQ
  have hndegMap := hconvQ0.not_isDegenerate_map (b := fun _ : ℕ => (0 : ℝ))
    (fun i => hhiid.identDistrib i 0) hQ
  have hdeg : IsDegenerate (P.map (X 0)) := by
    rw [hhiid.map_eq 0, Measure.eq_dirac_of_measure_singleton_eq_one h1eq]
    exact (isDegenerate_dirac (1 : ℕ)).map (f := fun k : ℕ => (k : ℝ) - 1)
  exact hndegMap hdeg
end TauCeti.Probability
