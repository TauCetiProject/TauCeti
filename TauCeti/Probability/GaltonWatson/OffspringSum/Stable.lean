/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.Independence.IdenticallyDistributed
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
public import TauCeti.Probability.Distributions.Stable.Classification
public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.Probability.Distributions.Stable.PDF
/-!
# Centered offspring sums with a stable limit

For an offspring law `ν` on `ℕ`, the centered coordinates `X i ω = ω i - 1` of the infinite product
law `Measure.infinitePi (fun _ => ν)` are independent and identically distributed with law
`ν.map (fun k => (k : ℝ) - 1)`. When the normalized partial sums converge to the spectrally
positive stable law `S₀(α, 1, s_α, m_α)`, they converge in distribution to it, the norming tends to
infinity, and `ν` cannot be the point mass at `1`.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
private theorem measurable_centered_natCast : Measurable (fun k : ℕ => (k : ℝ) - 1) := by
  have hc : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  exact hc.sub measurable_const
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
  simpa only [P, X, Function.comp_def] using hhiid.comp measurable_centered_natCast
/-- The normalized partial sums of the centered infinite-product walk converge in distribution to
the spectrally positive stable law whenever their bounded-continuous test-function integrals do. -/
theorem tendstoInDistribution_sum_centered_infinitePi {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ}
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1))
      / B n) ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y
      ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) :
    letI : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
      isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self (show α ∈ Ioo (0 : ℝ) 2 from
        ⟨by linarith [hα.1], hα.2⟩)) (by simp) _ _
    TendstoInDistribution (fun n (ω : ℕ → ℕ) =>
      (∑ i ∈ Finset.range n, ((ω i : ℝ) - 1)) / B n) atTop id
      (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν)
      (stableMeasure α 1 (stableScale α) (stableLocation α)) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hα0 : α ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hα.1], hα.2⟩
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  refine tendstoInDistribution_of_forall_integral_tendsto ?_ ?_
  · intro n
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hhiid.identDistrib i 0).aemeasurable_fst).div_const (B n)
  · intro F; simpa only [P, X, Q, id_eq] using hconv F
/-- The positive norming of a nondegenerate stable limit of the centered infinite-product walk
tends to infinity. -/
theorem tendsto_norming_atTop_of_centered_infinitePi {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ} (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1))
      / B n) ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y
      ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) :
    Tendsto B atTop atTop := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hα0 : α ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hα.1], hα.2⟩
  have hαIoc : α ∈ Ioc (1 : ℝ) 2 := ⟨hα.1, hα.2.le⟩
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  have hndegQ : ¬ IsDegenerate Q := by
    dsimp only [Q]; exact not_isDegenerate_stableMeasure (α := α) (β := 1)
      (stableScale_pos hαIoc) (stableLocation α)
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_centered_infinitePi hα hconv
  have hconvQ' : TendstoInDistribution (fun n (ω : ℕ → ℕ) =>
      (∑ i ∈ Finset.range n, (X i ω - (0 : ℝ))) / B n) atTop id (fun _ : ℕ => P) Q := by
    simpa only [sub_zero, P, X, Q] using hconvQ
  refine hhiid.iIndepFun.tendsto_norming_atTop (ν := Q) (b := fun _ : ℕ => (0 : ℝ))
    (fun i => hhiid.identDistrib i 0) hB hndegQ ?_
  simpa only [sub_zero, P, X, Q] using hconvQ'
/-- An offspring law with a positive-scale stable limit is not the point mass at `1`. -/
theorem measure_singleton_one_ne_one_of_tendsto_stableMeasure {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ}
    (hα : α ∈ Ioo 1 2) (hconv : ∀ F : ℝ →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
      ∂(Measure.infinitePi fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y
      ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) : ν {1} ≠ 1 := by
  intro h1eq
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hα0 : α ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hα.1], hα.2⟩
  have hαIoc : α ∈ Ioc (1 : ℝ) 2 := ⟨hα.1, hα.2.le⟩
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  have hndegQ : ¬ IsDegenerate Q := by
    dsimp only [Q]; exact not_isDegenerate_stableMeasure (α := α) (β := 1)
      (stableScale_pos hαIoc) (stableLocation α)
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_centered_infinitePi hα hconv
  have hconvQ0 : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n)
      atTop id (fun _ : ℕ => P) Q := by
    simpa only [sub_zero, P, X, Q] using hconvQ
  have hndegMap := hconvQ0.not_isDegenerate_map (b := fun _ : ℕ => (0 : ℝ))
    (fun i => hhiid.identDistrib i 0) hndegQ
  have hdeg : IsDegenerate (P.map (X 0)) := by
    rw [hhiid.map_eq 0, Measure.eq_dirac_of_measure_singleton_eq_one h1eq]
    exact (isDegenerate_dirac (1 : ℕ)).map (f := fun k : ℕ => (k : ℝ) - 1)
  exact hndegMap hdeg
end TauCeti.Probability
