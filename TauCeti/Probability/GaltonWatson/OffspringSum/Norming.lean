/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.OffspringSum.Basic
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
/-!
# Norming consequences for shifted offspring sums
If the shifted sums `∑ i < n, (ω i - 1)` divided by `B n` converge to a nondegenerate law, then
the offspring law `ν` is not `δ₁`; if also `B n > 0` eventually, then `B n → ∞`. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
private theorem isProbabilityMeasure_of_forall_integral_tendsto {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {Q : Measure ℝ} {B : ℕ → ℝ}
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
        ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) :
    IsProbabilityMeasure Q := by
  have h := hconv (BoundedContinuousFunction.const ℝ (1 : ℝ))
  simp only [BoundedContinuousFunction.const_apply] at h
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂Q)) := by
    simpa only [integral_const, probReal_univ, one_smul] using h
  have h2 : Q.real Set.univ = 1 := by
    simpa [integral_const, smul_eq_mul, mul_one] using tendsto_nhds_unique h1 tendsto_const_nhds
  exact isProbabilityMeasure_iff_real.2 h2
/-- Convergence of the normalized shifted sums to a nondegenerate law `Q`, with an eventually
positive norming `B`, forces `B → ∞`. -/
theorem tendsto_norming_atTop_of_forall_integral_tendsto {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {Q : Measure ℝ} {B : ℕ → ℝ} (hQ : ¬ IsDegenerate Q)
    (hB : ∀ᶠ n : ℕ in atTop, 0 < B n) (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
        ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) : Tendsto B atTop atTop := by
  let : IsProbabilityMeasure Q := isProbabilityMeasure_of_forall_integral_tendsto hconv
  have hhiid := isIndependentIdenticallyDistributed_sub_one_eval_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_sub_one_eval_infinitePi_of_forall_integral_tendsto (ν :=
    ν) (Q := Q) hconv
  exact ProbabilityTheory.iIndepFun.tendsto_norming_atTop hhiid.iIndepFun
    (b := fun _ : ℕ => (0 : ℝ)) (fun i => hhiid.identDistrib i 0) hB hQ hconvQ
/-- If the shifted sums of `ν` divided by `B n` have a nondegenerate limit, then `ν ≠ δ₁`. -/
theorem measure_singleton_one_ne_one_of_forall_integral_tendsto {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {Q : Measure ℝ} {B : ℕ → ℝ}
  (hQ : ¬ IsDegenerate Q) (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
    ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
      ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) : ν {1} ≠ 1 := by
  let : IsProbabilityMeasure Q := isProbabilityMeasure_of_forall_integral_tendsto hconv
  intro h1eq; have hhiid := isIndependentIdenticallyDistributed_sub_one_eval_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_sub_one_eval_infinitePi_of_forall_integral_tendsto (ν :=
    ν) (Q := Q) hconv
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
