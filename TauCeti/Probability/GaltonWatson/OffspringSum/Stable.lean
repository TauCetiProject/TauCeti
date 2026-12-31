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
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
public import TauCeti.Probability.GaltonWatson.Kernel
/-!
# Centered offspring sums with a stable limit

The centered coordinates `ω i - 1` of the infinite product walk are i.i.d.; convergence of their
normalized sums forces a divergent positive norming, mean `1`, and `ν ≠ δ₁`.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.iIndepFun Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-- The coordinates `ω i - 1` of the infinite product law are i.i.d. with law `ν.map (k - 1)`. -/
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
/-- The normalized centered sums converge to `Q` if their bounded-continuous integrals do. -/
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
/-- The centered coordinates of `ν` are i.i.d. and their normalized sums converge. -/
theorem iIndepFun_centered_infinitePi_and_tendstoInDistribution {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {Q : Measure ℝ} [IsProbabilityMeasure Q] {B : ℕ → ℝ}
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1))
      / B n) ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) :
    iIndepFun (fun i (ω : ℕ → ℕ) => (ω i : ℝ) - 1) (Measure.infinitePi fun _ : ℕ => ν) ∧
      (∀ i, IdentDistrib (fun (ω : ℕ → ℕ) => (ω i : ℝ) - 1)
        (fun (ω : ℕ → ℕ) => (ω 0 : ℝ) - 1)
        (Measure.infinitePi fun _ : ℕ => ν) (Measure.infinitePi fun _ : ℕ => ν)) ∧
      TendstoInDistribution (fun n (ω : ℕ → ℕ) =>
        (∑ i ∈ Finset.range n, ((ω i : ℝ) - 1)) / B n) atTop id
        (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν) Q := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_centered_infinitePi (ν := ν) (Q := Q) hconv
  refine ⟨?_, ?_, ?_⟩
  · simpa only [P, X] using hhiid.iIndepFun
  · intro i; simpa only [P, X] using hhiid.identDistrib i 0
  · simpa only [P, X] using hconvQ
/-- Stable convergence (`α > 1`) gives `B → ∞`, integrable `ω 0 - 1`, and zero mean. -/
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
  have hwalk := iIndepFun_centered_infinitePi_and_tendstoInDistribution (ν := ν) (Q := Q)
    (B := B) hconv
  have hindep : iIndepFun X P := by simpa only [P, X] using hwalk.1
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => by
    simpa only [P, X] using hwalk.2.1 i
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n)
      atTop id (fun _ : ℕ => P) Q := by simpa only [P, X] using hwalk.2.2
  have hconvQ0 : TendstoInDistribution
      (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n) atTop id (fun _ : ℕ => P) Q := by
    simpa only [sub_zero] using hconvQ
  refine ⟨?_, ?_, ?_⟩
  · exact ProbabilityTheory.iIndepFun.tendsto_norming_atTop hindep (b := fun _ : ℕ => (0 : ℝ))
      hident hB hQ.not_isDegenerate hconvQ0
  · simpa only [P, X] using
      ProbabilityTheory.iIndepFun.integrable_of_tendstoInDistribution hindep hident hQ hα hconvQ
  · simpa only [P, X] using
      ProbabilityTheory.iIndepFun.integral_eq_zero_of_tendstoInDistribution hindep hident hQ hα
        hconvQ
/-- Convergence of centered sums to a stable law with `α > 1` gives `ν.offspringMean = 1`. -/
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
/-- If the centered sums of `ν` have a nondegenerate limit, then `ν ≠ δ₁`. -/
theorem measure_singleton_one_ne_one_of_tendstoInDistribution {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {Q : Measure ℝ} [IsProbabilityMeasure Q] {B : ℕ → ℝ}
    (hQ : ¬ IsDegenerate Q) (hconv : ∀ F : ℝ →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
      ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) : ν {1} ≠ 1 := by
  intro h1eq
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hwalk := iIndepFun_centered_infinitePi_and_tendstoInDistribution (ν := ν) (Q := Q)
    (B := B) hconv
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => by
    simpa only [P, X] using hwalk.2.1 i
  have hconvQ : TendstoInDistribution
      (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n) atTop id (fun _ : ℕ => P) Q := by
    simpa only [sub_zero, P, X] using hwalk.2.2
  have hndegMap := hconvQ.not_isDegenerate_map (b := fun _ : ℕ => (0 : ℝ)) hident hQ
  have hdeg : IsDegenerate (P.map (X 0)) := by
    have hmap := (isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)).map_eq 0
    rw [show P.map (X 0) = ν.map (fun k : ℕ => (k : ℝ) - 1) from by
      simpa only [P, X] using hmap, Measure.eq_dirac_of_measure_singleton_eq_one h1eq]
    exact (isDegenerate_dirac (1 : ℕ)).map (f := fun k : ℕ => (k : ℝ) - 1)
  exact hndegMap hdeg
end TauCeti.Probability
