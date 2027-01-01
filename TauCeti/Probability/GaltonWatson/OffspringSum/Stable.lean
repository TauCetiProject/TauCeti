/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.OffspringSum.Basic
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Moments
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
public import TauCeti.Probability.GaltonWatson.Kernel
/-! # Shifted offspring sums with a stable limit
The shifted coordinates `ω i - 1` of the infinite product walk are i.i.d. Stable-limit
convergence of index `α > 1` gives offspring mean `1`; nondegenerate convergence gives `ν ≠ δ₁`.
With `B n > 0` for large `n`, the norming `B` satisfies `B → ∞` for a nondegenerate limit
(`tendsto_norming_atTop_of_tendstoInDistribution`), `B (n + 1) / B n → 1` for a stable limit
(`tendsto_norming_succ_div_of_tendstoInDistribution`), and `n / B n → ∞` for a stable limit of
index `α > 1` (`tendsto_natCast_div_norming_atTop_of_tendstoInDistribution`). -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.iIndepFun Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-- Convergence of the normalized shifted sums to a nondegenerate law `Q`, with an eventually
positive norming `B`, forces `B → ∞`. -/
theorem tendsto_norming_atTop_of_tendstoInDistribution {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {B : ℕ → ℝ} (hQ : ¬ IsDegenerate Q)
    (hB : ∀ᶠ n : ℕ in atTop, 0 < B n) (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
        ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) : Tendsto B atTop atTop := by
  have hhiid := isIndependentIdenticallyDistributed_sub_one_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_sub_one_infinitePi (ν := ν) (Q := Q) hconv
  exact ProbabilityTheory.iIndepFun.tendsto_norming_atTop hhiid.iIndepFun
    (b := fun _ : ℕ => (0 : ℝ)) (fun i => hhiid.identDistrib i 0) hB hQ hconvQ
/-- If `B n > 0` for large `n`, the consecutive ratio of a norming sequence of shifted sums
with a stable limit tends to `1`. -/
theorem tendsto_norming_succ_div_of_tendstoInDistribution {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {α : ℝ} {Q : Measure ℝ} {B : ℕ → ℝ}
    (hQ : IsStableLawWithIndex α Q) (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
        ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) :
    Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1) := by
  let : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hhiid := isIndependentIdenticallyDistributed_sub_one_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_sub_one_infinitePi (ν := ν) (Q := Q) hconv
  have h := ProbabilityTheory.iIndepFun.tendsto_norming_succ_div hhiid.iIndepFun
    (fun i => hhiid.identDistrib i 0) hB hQ hconvQ
  simpa only [Function.comp_apply] using h
/-- For shifted sums with a stable limit of index `α > 1` and eventually positive `B`,
`n / B n → ∞`. -/
theorem tendsto_natCast_div_norming_atTop_of_tendstoInDistribution {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {α : ℝ} {Q : Measure ℝ} {B : ℕ → ℝ}
    (hQ : IsStableLawWithIndex α Q) (hα : 1 < α) (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
        ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) :
    Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop := by
  let : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hhiid := isIndependentIdenticallyDistributed_sub_one_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_sub_one_infinitePi (ν := ν) (Q := Q) hconv
  have hX0int := ProbabilityTheory.iIndepFun.integrable_of_tendstoInDistribution (a := B)
    (b := fun _ : ℕ => (0 : ℝ)) hhiid.iIndepFun (fun i => hhiid.identDistrib i 0)
    hQ hα hconvQ 0
  exact Pairwise.tendsto_natCast_div_norming_atTop
    (fun _ _ hij => hhiid.iIndepFun.indepFun hij) (fun i => hhiid.identDistrib i 0)
    hX0int hB hQ.not_isDegenerate hconvQ
/-- Convergence of shifted sums to a stable law with `α > 1` gives `ν.offspringMean = 1`. -/
theorem offspringMean_eq_one_of_tendstoInDistribution {ν : Measure ℕ} [IsProbabilityMeasure ν] {α :
  ℝ} {Q : Measure ℝ} {B : ℕ → ℝ} (hQ : IsStableLawWithIndex α Q) (hα : 1 < α) (hconv : ∀ F : ℝ →ᵇ ℝ,
  Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi
  fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) : ν.offspringMean = 1 := by
  let : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hhiid := isIndependentIdenticallyDistributed_sub_one_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_sub_one_infinitePi (ν := ν) (Q := Q) hconv
  have hX0int : Integrable (fun ω : ℕ → ℕ => (ω 0 : ℝ) - 1) (Measure.infinitePi fun _ : ℕ => ν) :=
    ProbabilityTheory.iIndepFun.integrable_of_tendstoInDistribution (a := B)
      (b := fun _ : ℕ => (0 : ℝ)) hhiid.iIndepFun (fun i => hhiid.identDistrib i 0)
      hQ hα hconvQ 0
  have hX0mean : ∫ ω : ℕ → ℕ, ((ω 0 : ℝ) - 1) ∂(Measure.infinitePi fun _ : ℕ => ν) = 0 :=
    Pairwise.integral_eq_zero_of_tendstoInDistribution
      (fun _ _ hij => hhiid.iIndepFun.indepFun hij) (fun i => hhiid.identDistrib i 0)
      hX0int hQ.not_isDegenerate (by simpa only [sub_zero] using hconvQ)
  have hcast_mean : ∫ ω : ℕ → ℕ, (ω 0 : ℝ) ∂(Measure.infinitePi fun _ : ℕ => ν) = 1 := by
    have h1 : (fun ω : ℕ → ℕ => (ω 0 : ℝ)) = fun ω => ((ω 0 : ℝ) - 1) + 1 := by funext ω; ring
    rw [h1, integral_add hX0int (integrable_const (1 : ℝ)), hX0mean]; simp
  have hν_eq : ∫ k : ℕ, (k : ℝ) ∂ν = 1 := by
    rw [← Measure.integral_natCast_eval_infinitePi ν 0]; simpa using hcast_mean
  have hintν : Integrable (fun k : ℕ => (k : ℝ)) ν :=
    Integrable.of_integral_ne_zero (by rw [hν_eq]; norm_num)
  rw [Measure.offspringMean_eq_ofReal_integral hintν, hν_eq]; simp
/-- If the shifted sums of `ν` have a nondegenerate limit, then `ν ≠ δ₁`. -/
theorem measure_singleton_one_ne_one_of_tendstoInDistribution {ν : Measure ℕ} [IsProbabilityMeasure
  ν] {Q : Measure ℝ} [IsProbabilityMeasure Q] {B : ℕ → ℝ} (hQ : ¬ IsDegenerate Q) (hconv : ∀ F : ℝ
  →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
  ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) : ν {1} ≠ 1 := by
  intro h1eq
  have hhiid := isIndependentIdenticallyDistributed_sub_one_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_sub_one_infinitePi (ν := ν) (Q := Q) hconv
  have hndegMap := hconvQ.not_isDegenerate_map (b := fun _ : ℕ => (0 : ℝ))
    (fun i => hhiid.identDistrib i 0) hQ
  have hdeg : IsDegenerate ((Measure.infinitePi fun _ : ℕ => ν).map
      fun ω : ℕ → ℕ => (ω 0 : ℝ) - 1) := by
    rw [show (Measure.infinitePi fun _ : ℕ => ν).map (fun ω : ℕ → ℕ => (ω 0 : ℝ) - 1) =
        ν.map (fun k : ℕ => (k : ℝ) - 1) from by
      simpa only using hhiid.map_eq 0, Measure.eq_dirac_of_measure_singleton_eq_one h1eq]
    exact (isDegenerate_dirac (1 : ℕ)).map (f := fun k : ℕ => (k : ℝ) - 1)
  exact hndegMap hdeg
end TauCeti.Probability
