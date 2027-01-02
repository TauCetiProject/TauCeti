/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Defect.Basic
public import TauCeti.Probability.GaltonWatson.OffspringSum.Stable
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Laplace
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Uncentered
public import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Topology.Order.Monotone.JointContinuity
/-!
# The generating-function defect and its Laplace limit
Let `f = pgf id ν`. If the Łukasiewicz walk `∑ i < n, (x i - 1)` divided by a norming `B n`
converges in distribution to `S₀(α, 1, s_α, m_α)` with `1 < α < 2`, then
`D u = f (1 - u) - (1 - u)` satisfies `n D (y / B n) → y ^ α` for `y > 0`.
## References
* I. Kortchemski, *random-trees-lean*, theorem `Survival.tendsto_realGF_expansion`. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
private theorem pgfDefect_eq_mul_integral_infinitePi {ν : Measure ℕ} [IsProbabilityMeasure ν] (hcrit
  : ν.offspringMean = 1) {B u : ℝ} (hB : B ≠ 0) (hu0 : 0 < u) (hu1 : u < 1) : ν.pgfDefect u = (1 -
  u) * ∫ ω : ℕ → ℕ, Real.expNegRemainder (-B * Real.log (1 - u)) (((ω 0 : ℝ) - 1) / B)
  ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hIIDeval : HasLaw (fun ω : ℕ → ℕ => ω 0) ν P :=
    (Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) ν).hasLaw 0
  have hD := ν.pgfDefect_eq_mul_integral hcrit hu0 hu1
  have hp : (∫ ω : ℕ → ℕ, Real.expNegRemainder (-Real.log (1 - u)) (X 0 ω) ∂P) =
      ∫ k : ℕ, Real.expNegRemainder (-Real.log (1 - u)) ((k : ℝ) - 1) ∂ν := by
    have h := hIIDeval.integral_comp (f := fun k : ℕ => Real.expNegRemainder (-Real.log (1 - u)) ((k
      : ℝ) - 1)) (Measurable.of_discrete.aestronglyMeasurable)
    simpa [Function.comp_def, P, X] using h
  have hscale : (∫ ω : ℕ → ℕ, Real.expNegRemainder (-B * Real.log (1 - u)) (X 0 ω / B) ∂P) =
      ∫ k : ℕ, Real.expNegRemainder (-Real.log (1 - u)) ((k : ℝ) - 1) ∂ν := by
    rw [← hp]; apply integral_congr_ae
    filter_upwards with ω; rw [show -B * Real.log (1 - u) = B * (-Real.log (1 - u)) by ring,
      Real.expNegRemainder_mul_div _ _ B hB]
  rw [hD, hscale]
private theorem tendsto_one_sub_div_mul_change_of_variable {α y : ℝ} {T : ℕ → ℝ → ℝ} {B : ℕ → ℝ}
  (hBtop : Tendsto B atTop atTop) (hy : 0 < y) (hTmono : ∀ᶠ n : ℕ in atTop, MonotoneOn (T n)
  (Set.Ioi (0 : ℝ))) (hphi : ∀ z : ℝ, 0 < z → Tendsto (fun n : ℕ => T n z) atTop (𝓝 (z ^ α))) :
  Tendsto (fun n : ℕ => (1 - y / B n) * T n (-B n * Real.log (1 - y / B n))) atTop
      (𝓝 (y ^ α)) := by
  have hu0 : Tendsto (fun n : ℕ => y / B n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hBtop
  have hzlim : Tendsto (fun n : ℕ => -B n * Real.log (1 - y / B n)) atTop (𝓝 y) :=
    hBtop.neg_mul_log_one_sub_div
  have hTz : Tendsto (fun n : ℕ => T n (-B n * Real.log (1 - y / B n))) atTop (𝓝 (y ^ α)) :=
    TauCeti.tendsto_comp_nhds_of_monotoneOn (t := y) (g := fun s : ℝ => s ^ α) (F := fun z n => T n
    z) (I := Set.Ioi (0 : ℝ)) (Ioi_mem_nhds hy) hTmono (Real.continuousAt_rpow_const y α (Or.inl
    hy.ne')) ((eventually_gt_nhds hy).mono fun z hz => hphi z hz) hzlim tendsto_id
  have h1 : Tendsto (fun n : ℕ => 1 - y / B n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu0
  simpa using h1.mul hTz
/-- **Fixed-scale defect limit:** if the Łukasiewicz walk `∑ i < n, (x i - 1)` divided by `B n`
converges in distribution to `S₀(α, 1, s_α, m_α)` (`1 < α < 2`), then `n D (y / B n) → y ^ α`
for `y > 0`. -/
theorem tendsto_natCast_mul_pgfDefect_div {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ} {B : ℕ →
  ℝ} (hα : α ∈ Ioo 1 2) (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ
  ↦ ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi fun _ : ℕ ↦ ν))
  atTop (𝓝 (∫ y, F y ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {y : ℝ} (hy : 0 < y)
  : Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α)) := by
  -- Stage 1: consequences of convergence in distribution: positivity and divergence of B,
  -- integrability of the shifted coordinate, and criticality.
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQstable : IsStableLawWithIndex α Q := by
    simpa only [Q] using isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩
  let : IsProbabilityMeasure Q := hQstable.isProbabilityMeasure
  have hhiid := isIndependentIdenticallyDistributed_sub_one_eval_infinitePi (ν := ν)
  have hindep : iIndepFun X P := by simpa only [P, X] using hhiid.iIndepFun
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => by
    simpa only [P, X] using hhiid.identDistrib i 0
  have hconvQ :=
    tendstoInDistribution_sum_sub_one_eval_infinitePi_of_forall_integral_tendsto (ν := ν)
      (Q := Q) (by simpa only [Q] using hconv)
  have hlower : ∀ᵐ ω ∂P, -1 ≤ X 0 ω := ae_of_all _ fun ω => by
      simp only [X]; have : (0 : ℝ) ≤ (ω 0 : ℝ) := Nat.cast_nonneg _; linarith
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n :=
    hindep.eventually_norming_pos_of_tendstoInDistribution hident hlower hα
      (by simpa only [P, X, Q, sub_zero] using hconvQ)
  have hBtop : Tendsto B atTop atTop :=
    tendsto_norming_atTop_of_forall_integral_tendsto hQstable.not_isDegenerate hB
      (by simpa only [Q] using hconv)
  have hX0int : Integrable (X 0) P := iIndepFun.integrable_of_tendstoInDistribution (a := B) (b :=
    fun _ : ℕ => (0 : ℝ)) hindep hident hQstable hα.1 hconvQ 0
  have hcrit : ν.offspringMean = 1 :=
    offspringMean_eq_one_of_forall_integral_tendsto hQstable hα.1 hconv
  -- Stage 2: the exponential-remainder integral `T n z` and its monotonicity in the scale variable.
  let T : ℕ → ℝ → ℝ := fun n z => (n : ℝ) * ∫ ω, Real.expNegRemainder z (X 0 ω / B n) ∂P
  have hphi : ∀ z : ℝ, 0 < z → Tendsto (fun n : ℕ => T n z) atTop (𝓝 (z ^ α)) := by
    intro z hz
    have h := ProbabilityTheory.iIndepFun.tendsto_natCast_mul_integral_expNegRemainder hindep
      hident hlower hα (by simpa only [P, X, Q, sub_zero] using hconvQ) hz
    simpa only [T, Q] using h
  have hTmono : ∀ᶠ n : ℕ in atTop, MonotoneOn (T n) (Set.Ioi (0 : ℝ)) := by
    filter_upwards [hB] with n hBn; intro z hz w hw hzw
    dsimp only [T]; exact mul_le_mul_of_nonneg_left
      ((((hX0int.div_const (B n)).monotoneOn_integral_expNegRemainder
        (hlower.mono fun _ h => div_le_div_of_nonneg_right h hBn.le)).mono
          Set.Ioi_subset_Ici_self) hz hw hzw) (Nat.cast_nonneg n)
  -- Stage 3: change variable to z n = -B n log (1 - y / B n) and use the moving-point limit.
  have hu_event : ∀ᶠ n : ℕ in atTop, 0 < y / B n ∧ y / B n < 1 := by
    filter_upwards [hBtop.eventually_gt_atTop y] with n hn; have hBn : 0 < B n := lt_trans hy hn
    exact ⟨div_pos hy hBn, (div_lt_one hBn).2 hn⟩
  have hlim_mul : Tendsto (fun n : ℕ => (1 - y / B n) * T n (-B n * Real.log (1 - y / B n))) atTop
    (𝓝 (y ^ α)) := tendsto_one_sub_div_mul_change_of_variable hBtop hy hTmono hphi
  have hDeq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ν.pgfDefect (y / B n) =
      (1 - y / B n) * T n (-B n * Real.log (1 - y / B n)) := by
    filter_upwards [hu_event, hB] with n hn hBpos
    have h := pgfDefect_eq_mul_integral_infinitePi hcrit hBpos.ne' (div_pos hy hBpos) hn.2
    have h' : ν.pgfDefect (y / B n) = (1 - y / B n) *
        ∫ ω, Real.expNegRemainder (-B n * Real.log (1 - y / B n)) (X 0 ω / B n) ∂P := by
      simpa only [P, X] using h
    rw [h']; dsimp only [T]; ring
  refine hlim_mul.congr' ?_; filter_upwards [hDeq] with n hn; exact hn.symm
end TauCeti.Probability
