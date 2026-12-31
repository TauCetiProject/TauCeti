/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.Independence.IdenticallyDistributed
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Moments
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
public import TauCeti.Probability.GaltonWatson.Kernel
/-!
# Centered offspring sums with a stable limit
The centered coordinates `ω i - 1` of the infinite product walk are i.i.d. Convergence of their
normalized sums to a stable law of index `α > 1` gives offspring mean `1`, and convergence to any
nondegenerate law gives `ν ≠ δ₁`. -/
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
      (fun i (ω : ℕ → ℕ) => (ω i : ℝ) - 1) (ν.map fun k : ℕ => (k : ℝ) - 1) := by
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
/-- Convergence of the normalized centered sums to a nondegenerate law `Q`, with an eventually
positive norming `B`, forces `B → ∞`. -/
theorem tendsto_norming_atTop_centered_infinitePi {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {B : ℕ → ℝ} (hQ : ¬ IsDegenerate Q)
    (hB : ∀ᶠ n : ℕ in atTop, 0 < B n) (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
        ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) : Tendsto B atTop atTop := by
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_centered_infinitePi (ν := ν) (Q := Q) hconv
  have hconvQ0 : TendstoInDistribution
      (fun n (ω : ℕ → ℕ) => (∑ i ∈ Finset.range n, ((ω i : ℝ) - 1) - (0 : ℝ)) / B n)
      atTop id (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν) Q := by
    simpa only [sub_zero] using hconvQ
  exact ProbabilityTheory.iIndepFun.tendsto_norming_atTop hhiid.iIndepFun
    (b := fun _ : ℕ => (0 : ℝ)) (fun i => hhiid.identDistrib i 0) hB hQ hconvQ0
/-- The consecutive ratio of a norming sequence of centered sums with a stable limit tends
 to `1`. -/
theorem tendsto_norming_div_succ_centered_infinitePi {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {α : ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q] {B : ℕ → ℝ}
    (hQ : IsStableLawWithIndex α Q) (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
        ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) :
    Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1) := by
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_centered_infinitePi (ν := ν) (Q := Q) hconv
  have hconvQ0 : TendstoInDistribution
      (fun n (ω : ℕ → ℕ) => (∑ i ∈ Finset.range n, ((ω i : ℝ) - 1) - (0 : ℝ)) / B n)
      atTop id (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν) Q := by
    simpa only [sub_zero] using hconvQ
  have hratio : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) / (j : ℝ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_div, Nat.cast_add, Nat.cast_one, inv_one] using
      (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
  have h := ProbabilityTheory.iIndepFun.tendsto_norming_div hhiid.iIndepFun (a := B)
    (ν := Q) (b := fun _ : ℕ => (0 : ℝ)) (fun i => hhiid.identDistrib i 0) hB hQ hconvQ0
    (m := fun n : ℕ => n + 1) (n := fun n : ℕ => n) tendsto_id hratio
  rw [Real.one_rpow] at h
  simpa only [Function.comp_apply] using h
/-- For centered sums with a stable limit of index `α > 1`, `n / B n → ∞`. -/
theorem tendsto_natCast_div_norming_centered_infinitePi {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {α : ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q] {B : ℕ → ℝ}
    (hQ : IsStableLawWithIndex α Q) (hα : 1 < α) (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n)
        ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) :
    Tendsto (fun n : ℕ => (n : ℝ) / B n) atTop atTop := by
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_centered_infinitePi (ν := ν) (Q := Q) hconv
  have hconvQ0 : TendstoInDistribution
      (fun n (ω : ℕ → ℕ) => (∑ i ∈ Finset.range n, ((ω i : ℝ) - 1) - (0 : ℝ)) / B n)
      atTop id (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν) Q := by
    simpa only [sub_zero] using hconvQ
  have hX0int := ProbabilityTheory.iIndepFun.integrable_of_tendstoInDistribution (a := B)
    (b := fun _ : ℕ => (0 : ℝ)) hhiid.iIndepFun (fun i => hhiid.identDistrib i 0)
    hQ hα hconvQ0 0
  have hBdivn : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 0) :=
    Pairwise.tendsto_norming_div_natCast_of_integrable
      (fun _ _ hij => hhiid.iIndepFun.indepFun hij) (fun i => hhiid.identDistrib i 0)
      hX0int hQ.not_isDegenerate hconvQ0
  have hBdivn_pos : Tendsto (fun n : ℕ => B n / n) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hBdivn, ?_⟩
    filter_upwards [eventually_gt_atTop 0, hB] with n hn hBn
    exact div_pos hBn (by exact_mod_cast hn)
  have h := hBdivn_pos.inv_tendsto_nhdsGT_zero
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.inv_apply, inv_div]
/-- Convergence of centered sums to a stable law with `α > 1` gives `ν.offspringMean = 1`. -/
theorem offspringMean_eq_one_of_tendstoInDistribution {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} {Q : Measure ℝ} {B : ℕ → ℝ} (hQ : IsStableLawWithIndex α Q) (hα : 1 < α)
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1))
      / B n) ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 (∫ y, F y ∂Q))) :
    ν.offspringMean = 1 := by
  let : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_centered_infinitePi (ν := ν) (Q := Q) hconv
  have hconvQ0 : TendstoInDistribution
      (fun n (ω : ℕ → ℕ) => (∑ i ∈ Finset.range n, ((ω i : ℝ) - 1) - (0 : ℝ)) / B n)
      atTop id (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν) Q := by
    simpa only [sub_zero] using hconvQ
  have hX0int : Integrable (fun ω : ℕ → ℕ => (ω 0 : ℝ) - 1)
      (Measure.infinitePi fun _ : ℕ => ν) :=
    ProbabilityTheory.iIndepFun.integrable_of_tendstoInDistribution (a := B)
      (b := fun _ : ℕ => (0 : ℝ)) hhiid.iIndepFun (fun i => hhiid.identDistrib i 0)
      hQ hα hconvQ0 0
  have hX0mean : ∫ ω : ℕ → ℕ, ((ω 0 : ℝ) - 1) ∂(Measure.infinitePi fun _ : ℕ => ν) = 0 :=
    ProbabilityTheory.iIndepFun.integral_eq_zero_of_tendstoInDistribution hhiid.iIndepFun
      (fun i => hhiid.identDistrib i 0) hQ hα (by simpa only [sub_zero] using hconvQ0)
  have hcast_mean : ∫ ω : ℕ → ℕ, (ω 0 : ℝ) ∂(Measure.infinitePi fun _ : ℕ => ν) = 1 := by
    have h1 : (fun ω : ℕ → ℕ => (ω 0 : ℝ)) =
        fun ω => ((ω 0 : ℝ) - 1) + 1 := by funext ω; ring
    rw [h1, integral_add hX0int (integrable_const (1 : ℝ)), hX0mean]; simp
  have hν_eq : ∫ k : ℕ, (k : ℝ) ∂ν = 1 := by
    rw [← Measure.integral_natCast_eval_infinitePi ν 0]; simpa using hcast_mean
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
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hconvQ := tendstoInDistribution_sum_centered_infinitePi (ν := ν) (Q := Q) hconv
  have hconvQ0 : TendstoInDistribution
      (fun n (ω : ℕ → ℕ) => (∑ i ∈ Finset.range n, ((ω i : ℝ) - 1) - (0 : ℝ)) / B n)
      atTop id (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν) Q := by
    simpa only [sub_zero] using hconvQ
  have hndegMap := hconvQ0.not_isDegenerate_map (b := fun _ : ℕ => (0 : ℝ))
    (fun i => hhiid.identDistrib i 0) hQ
  have hdeg : IsDegenerate ((Measure.infinitePi fun _ : ℕ => ν).map
      fun ω : ℕ → ℕ => (ω 0 : ℝ) - 1) := by
    rw [show (Measure.infinitePi fun _ : ℕ => ν).map (fun ω : ℕ → ℕ => (ω 0 : ℝ) - 1) =
        ν.map (fun k : ℕ => (k : ℝ) - 1) from by
      simpa only using hhiid.map_eq 0, Measure.eq_dirac_of_measure_singleton_eq_one h1eq]
    exact (isDegenerate_dirac (1 : ℕ)).map (f := fun k : ℕ => (k : ℝ) - 1)
  exact hndegMap hdeg
end TauCeti.Probability
