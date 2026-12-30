/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Defect
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Laplace
public import TauCeti.Probability.Independence.IdenticallyDistributed
public import TauCeti.Analysis.Convex.Function.Topology
/-!
# The generating-function defect and its Laplace limit

This module proves the fixed-scale limit `n D (y / B n) → y ^ α` for the generating-function
defect `D u = f (1 - u) - (1 - u)` when the Łukasiewicz walk of a critical offspring law has the
spectrally positive `α`-stable limit `S₀(α, 1, s_α, m_α)` with Laplace exponent `λ ^ α`, for
`1 < α < 2`, along a positive norming. A nondegenerate stable limit excludes the point mass at one,
which ensures strict positivity of the defect for a critical offspring law.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-! ### The stable limit law -/
/-- An offspring law with a positive-scale stable limit is not the point mass at `1`. -/
theorem offspring_singleton_one_ne_one {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ → ℝ}
  (hα : α ∈ Ioo 1 2) (hconv : ∀ F : ℝ →ᵇ ℝ,
  Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi
  fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) : ν
  {1} ≠ 1 := by
  intro h1eq
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hstep : Measurable (fun k : ℕ => (k : ℝ) - 1) := by
    have hc : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
    exact hc.sub measurable_const
  have hhiid : IsIndependentIdenticallyDistributed P (fun i (ω : ℕ → ℕ) => ω i) ν :=
    Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) ν
  have hhiidX : IsIndependentIdenticallyDistributed P X (ν.map fun k : ℕ => (k : ℝ) - 1) := by
    simpa only [X, Function.comp_def] using hhiid.comp hstep
  have hXmap : ∀ i : ℕ, P.map (X i) = ν.map (fun k : ℕ => (k : ℝ) - 1) := hhiidX.map_eq
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => hhiidX.identDistrib i 0
  have hQprob : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self (show α ∈ Ioo (0 : ℝ) 2 from ⟨by
      linarith [hα.1], hα.2⟩)) (by simp) _ _
  let : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) := hQprob
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) (stableMeasure α 1 (stableScale α) (stableLocation α)) := by
    refine tendstoInDistribution_of_forall_integral_boundedContinuous (X := X) (B := B)
      (fun i => (hident i).aemeasurable_fst) ?_
    intro F; simpa only [P, X] using hconv F
  have hαIoc : α ∈ Ioc (1 : ℝ) 2 := ⟨hα.1, hα.2.le⟩
  have hndegQ : ¬ IsDegenerate (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    not_isDegenerate_stableMeasure (α := α) (β := 1) (stableScale_pos hαIoc) (stableLocation α)
  have hconvQ0 : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n)
      atTop id (fun _ : ℕ => P) (stableMeasure α 1 (stableScale α) (stableLocation α)) := by
    simpa only [sub_zero] using hconvQ
  have hndegMap := hconvQ0.not_isDegenerate_map (b := fun _ : ℕ => (0 : ℝ)) hident hndegQ
  have hdeg : IsDegenerate (P.map (X 0)) := by
    rw [hXmap 0, Measure.eq_dirac_of_measure_singleton_eq_one h1eq]
    exact (isDegenerate_dirac (1 : ℕ)).map (f := fun k : ℕ => (k : ℝ) - 1) hstep.aemeasurable
  exact hndegMap hdeg
/-- **Fixed-scale defect limit.** For a critical offspring law `ν` whose Łukasiewicz walk has the
spectrally positive `α`-stable limit `S₀(α, 1, s_α, m_α)`, with Laplace exponent `λ ^ α` and
`1 < α < 2`, along the positive norming `B`, `n D (y / B n) → y ^ α` for every fixed `y > 0`. -/
theorem tendsto_natCast_mul_pgfDefect_div {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ →
  ℝ} (hα : α ∈ Ioo 1 2) (hcrit : ν.offspringMean = 1) (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
  (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
    ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi
  fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {y :
  ℝ} (hy : 0 < y) : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α)) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hstep : Measurable (fun k : ℕ => (k : ℝ) - 1) := by
    have hc : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
    exact hc.sub measurable_const
  have hhiid : IsIndependentIdenticallyDistributed P (fun i (ω : ℕ → ℕ) => ω i) ν :=
    Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) ν
  have hhiidX : IsIndependentIdenticallyDistributed P X (ν.map fun k : ℕ => (k : ℝ) - 1) := by
    simpa only [X, Function.comp_def] using hhiid.comp hstep
  have hindep : iIndepFun X P := hhiidX.iIndepFun
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => hhiidX.identDistrib i 0
  have hIIDeval : HasLaw (fun ω : ℕ → ℕ => ω 0) ν P := hhiid.hasLaw 0
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self (show α ∈ Ioo (0 : ℝ) 2 from ⟨by
      linarith [hα.1], hα.2⟩)) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id (fun
    _ : ℕ => P) Q := by
    refine tendstoInDistribution_of_forall_integral_boundedContinuous (X := X) (B := B)
      (fun i => (hident i).aemeasurable_fst) ?_
    intro F; simpa only [P, X, Q] using hconv F
  have hint_cast : Integrable (fun ω : ℕ → ℕ => (ω 0 : ℝ)) P := by
    have h := hIIDeval.integrable_comp
      (f := fun k : ℕ => (k : ℝ))
      (MeasureTheory.Measure.integrable_natCast_of_offspringMean_eq_one hcrit)
    simpa only [Function.comp_def, P] using h
  have hX0int : Integrable (X 0) P := by
    have h : Integrable (fun ω : ℕ → ℕ => (ω 0 : ℝ) - 1) P :=
      hint_cast.sub (integrable_const (1 : ℝ))
    exact h
  have hlower : ∀ᵐ ω ∂P, -1 ≤ X 0 ω :=
    ae_of_all _ fun ω => by
      simp only [X]; have : (0 : ℝ) ≤ (ω 0 : ℝ) := Nat.cast_nonneg _; linarith
  have hαIoc : α ∈ Ioc (1 : ℝ) 2 := ⟨hα.1, hα.2.le⟩
  have hndegQ : ¬ IsDegenerate Q := by
    dsimp only [Q]; exact not_isDegenerate_stableMeasure (α := α) (β := 1)
      (stableScale_pos hαIoc) (stableLocation α)
  have hBtop : Tendsto B atTop atTop := by
    refine hindep.tendsto_norming_atTop (ν := Q) (b := fun _ : ℕ => (0 : ℝ)) hident
      hB hndegQ ?_
    simpa only [sub_zero, X] using hconvQ
  have hconvF : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F ((∑ i ∈ Finset.range n, X i x) / B n) ∂P)
    atTop (𝓝 (∫ y, F y ∂Q)) := by
    intro F; simpa only [P, X, Q] using hconv F
  let T : ℕ → ℝ → ℝ := fun n z =>
    (n : ℝ) * ∫ ω, phiKernel z (X 0 ω / B n) ∂P
  have hphi : ∀ z : ℝ, 0 < z → Tendsto (fun n : ℕ => T n z) atTop (𝓝 (z ^ α)) := by
    intro z hz; have h := ProbabilityTheory.iIndepFun.tendsto_natCast_mul_integral_phiKernel hindep
      hident hlower hα hB hconvF hz
    simpa only [T, Q, TauCeti.phiKernel_def] using h
  have hconvT : ∀ᶠ n : ℕ in atTop, ConvexOn ℝ (Set.Ioi (0 : ℝ)) (T n) := by
    filter_upwards [hB] with n hBn
    exact MeasureTheory.convexOn_phiKernel_integral hX0int hlower hBn n
  have hu_event : ∀ᶠ n : ℕ in atTop, 0 < y / B n ∧ y / B n < 1 := by
    filter_upwards [hBtop.eventually_gt_atTop y] with n hn
    have hBn : 0 < B n := lt_trans hy hn
    exact ⟨div_pos hy hBn, (div_lt_one hBn).2 hn⟩
  have hu0 : Tendsto (fun n : ℕ => y / B n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hBtop
  let z : ℕ → ℝ := fun n => -B n * Real.log (1 - y / B n)
  have hratio : Tendsto (fun n : ℕ => -Real.log (1 - y / B n) / (y / B n)) atTop (𝓝 1) := by
    have h := (((Real.tendsto_mul_log_one_add_div_atTop (-y)).comp hBtop).neg).div_const y
    have hlim : Tendsto (fun n : ℕ => -(B n * Real.log (1 + (-y) / B n)) / y) atTop (𝓝 1) := by
      have hval : (-(-y)) / y = 1 := by field_simp [hy.ne']
      simpa only [Function.comp_apply, hval] using h
    refine hlim.congr' ?_
    filter_upwards [hB] with n hBn
    have hBn' : (B n) ≠ 0 := hBn.ne'
    field_simp [hy.ne', hBn']
    ring_nf
  have hzlim : Tendsto z atTop (𝓝 y) := by
    have h := hratio.const_mul y
    rw [mul_one] at h; refine h.congr' ?_
    filter_upwards [hu_event, hB] with n _hn hBn; dsimp only [z]
    field_simp [hy.ne', hBn.ne']
  have hTz : Tendsto (fun n : ℕ => T n (z n)) atTop (𝓝 (y ^ α)) := by
    refine TauCeti.tendsto_of_convexOn_pointwise (f := T) (z := z)
      (a := y / 2) (b := 2 * y) (A := (y / 2) ^ α) (Y := y ^ α) (B := (2 * y) ^ α)
      (by positivity) hy (by positivity) (by linarith) (by linarith)
      (hphi (y / 2) (by positivity)) (hphi y hy) (hphi (2 * y) (by positivity))
      hzlim hconvT
  have hDeq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ν.pgfDefect (y / B n) = (1 - y / B n) * T n (z n) := by
    filter_upwards [hu_event, hB] with n hn hBpos
    have hD := ν.pgfDefect_eq_mul_integral hcrit (div_pos hy hBpos) hn.2
    have hi_eq : (∫ k : ℕ, phiKernel (-Real.log (1 - y / B n)) ((k : ℝ) - 1) ∂ν) =
        ∫ ω, phiKernel (z n) (X 0 ω / B n) ∂P := by
      have hp : (∫ ω : ℕ → ℕ, phiKernel (-Real.log (1 - y / B n)) (X 0 ω) ∂P) =
          ∫ k : ℕ, phiKernel (-Real.log (1 - y / B n)) ((k : ℝ) - 1) ∂ν := by
        have h := hIIDeval.integral_comp
          (f := fun k : ℕ => phiKernel (-Real.log (1 - y / B n)) ((k : ℝ) - 1))
          (Measurable.of_discrete.aestronglyMeasurable)
        simpa [Function.comp_def, X] using h
      rw [← hp]
      apply integral_congr_ae
      filter_upwards with ω
      have hz_eq : z n = B n * (-Real.log (1 - y / B n)) := by dsimp only [z]; ring
      rw [hz_eq]
      simp only [TauCeti.phiKernel_def]
      have h1 : -(B n * -Real.log (1 - y / B n)) * (X 0 ω / B n) =
          -(-Real.log (1 - y / B n)) * X 0 ω := by field_simp [hBpos.ne']
      have h2 : (B n * -Real.log (1 - y / B n)) * (X 0 ω / B n) =
          (-Real.log (1 - y / B n)) * X 0 ω := by field_simp [hBpos.ne']
      rw [h1, h2]
    have hval : ν.pgfDefect (y / B n) = (1 - y / B n) * (∫ ω, phiKernel (z n) (X 0 ω / B n) ∂P) :=
      by
      rw [hD, hi_eq]
    rw [hval]; dsimp only [T]; ring
  have hlim_mul : Tendsto (fun n : ℕ => (1 - y / B n) * T n (z n)) atTop (𝓝 (y ^ α)) := by
    have h1 : Tendsto (fun n : ℕ => 1 - y / B n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu0
    simpa using h1.mul hTz
  refine hlim_mul.congr' ?_
  filter_upwards [hDeq] with n hn; exact hn.symm
end TauCeti.Probability
