/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.Independence.IdenticallyDistributed
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
/-!
# Shifted offspring sums
The coordinates `ω i - 1` of the infinite product walk with law `ν` are i.i.d. with law
`ν.map (k - 1)`, and convergence in distribution is checked through bounded-continuous integrals. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.iIndepFun Filter Set Topology
open TauCeti
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti
namespace Probability
/-- The coordinates `ω i - 1` of the infinite product law are i.i.d. with law `ν.map (k - 1)`. -/
theorem isIndependentIdenticallyDistributed_sub_one_eval_infinitePi {ν : Measure ℕ}
  [IsProbabilityMeasure ν] : IsIndependentIdenticallyDistributed (Measure.infinitePi fun _ : ℕ => ν)
    (fun i (ω : ℕ → ℕ) => (ω i : ℝ) - 1) (ν.map fun k : ℕ => (k : ℝ) - 1) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hhiid : IsIndependentIdenticallyDistributed P (fun i (ω : ℕ → ℕ) => ω i) ν :=
    Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) ν
  simpa only [P, X, Function.comp_def] using
    hhiid.comp (f := fun k : ℕ => (k : ℝ) - 1) Measurable.of_discrete
/-- The normalized shifted sums converge to `Q` if their bounded-continuous integrals do. -/
theorem tendstoInDistribution_sum_sub_one_eval_infinitePi_of_forall_integral_tendsto
  {ν : Measure ℕ} [IsProbabilityMeasure ν] {Q : Measure ℝ} [IsProbabilityMeasure Q]
  {B : ℕ → ℝ} (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F
  ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫
  y, F y ∂Q))) : TendstoInDistribution (fun n (ω : ℕ → ℕ) => (∑ i ∈ Finset.range n, ((ω i : ℝ) - 1)
  - (0 : ℝ)) / B n) atTop id (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν) Q := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hhiid := isIndependentIdenticallyDistributed_sub_one_eval_infinitePi (ν := ν)
  refine tendstoInDistribution_of_forall_integral_tendsto ?_ ?_
  · intro n
    simpa only [sub_zero] using (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hhiid.identDistrib i 0).aemeasurable_fst).div_const (B n)
  · intro F; simpa only [P, X, id_eq, sub_zero] using hconv F
end Probability
end TauCeti
