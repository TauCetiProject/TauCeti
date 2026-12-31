/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Defect
public import TauCeti.Probability.GaltonWatson.OffspringSum.Stable
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Laplace
public import TauCeti.Topology.Order.Monotone.JointContinuity
/-!
# The generating-function defect and its Laplace limit

This module proves the fixed-scale limit `n D (y / B n) → y ^ α` for the generating-function
defect `D u = f (1 - u) - (1 - u)` when the Łukasiewicz walk of a critical offspring law has the
spectrally positive `α`-stable limit `S₀(α, 1, s_α, m_α)` with Laplace exponent `λ ^ α`, for
`1 < α < 2`, along a positive norming. A nondegenerate stable limit excludes the point mass at one,
which ensures strict positivity of the defect for a critical offspring law.

## References

* I. Kortchemski, *random-trees-lean* v1.0.1,
  github.com/igor-kortchemski/random-trees-lean, `BGW.StableTrees`, in particular
  `Survival.tendsto_realGF_expansion`; the proof of the expansion here is independent.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281, Société Mathématique de France, 2002, Theorem 2.3.2 and condition (2.28), p. 53.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-- **Fixed-scale defect limit.** For a critical offspring law `ν` whose Łukasiewicz walk has the
spectrally positive `α`-stable limit `S₀(α, 1, s_α, m_α)`, with Laplace exponent `λ ^ α` and
`1 < α < 2`, along the positive norming `B`, `n D (y / B n) → y ^ α` for every fixed `y > 0`. -/
theorem tendsto_natCast_mul_pgfDefect_div {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
    {B : ℕ → ℝ} (hα : α ∈ Ioo 1 2) (hcrit : ν.offspringMean = 1)
    (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi
        fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y
          ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α)) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hα0 : α ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hα.1], hα.2⟩
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα0) (by simp) _ _
  let : IsProbabilityMeasure Q := hQprob
  have hconvQ := tendstoInDistribution_sum_centered_infinitePi hα hconv
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hindep : iIndepFun X P := by simpa only [P, X] using hhiid.iIndepFun
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => by
    simpa only [P, X] using hhiid.identDistrib i 0
  have hconvQ' : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n)
      atTop id (fun _ : ℕ => P) Q := by
    simpa only [P, X, Q] using hconvQ
  have hIIDeval : HasLaw (fun ω : ℕ → ℕ => ω 0) ν P :=
    (Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) ν).hasLaw 0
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
  have hBtop : Tendsto B atTop atTop :=
    tendsto_norming_atTop_of_centered_infinitePi hα hB hconv
  let T : ℕ → ℝ → ℝ := fun n z =>
    (n : ℝ) * ∫ ω, laplaceKernel z (X 0 ω / B n) ∂P
  have hphi : ∀ z : ℝ, 0 < z → Tendsto (fun n : ℕ => T n z) atTop (𝓝 (z ^ α)) := by
    intro z hz
    have h := ProbabilityTheory.iIndepFun.tendsto_natCast_mul_integral_laplaceKernel hindep
      hident hlower hα hB hconvQ' hz
    simpa only [T, Q] using h
  have hTmono : ∀ᶠ n : ℕ in atTop, MonotoneOn (T n) (Set.Ioi (0 : ℝ)) := by
    filter_upwards [hB] with n hBn
    intro z hz w hw hzw
    have hz0 : 0 < z := hz
    have hw0 : 0 < w := hw
    have hzint : Integrable (fun ω => laplaceKernel z (X 0 ω / B n)) P :=
      hX0int.laplaceKernel_comp (b := -1) hlower hBn hz0.le
    have hwint : Integrable (fun ω => laplaceKernel w (X 0 ω / B n)) P :=
      hX0int.laplaceKernel_comp (b := -1) hlower hBn hw0.le
    have hle : (∫ ω, laplaceKernel z (X 0 ω / B n) ∂P) ≤
        (∫ ω, laplaceKernel w (X 0 ω / B n) ∂P) :=
      integral_mono_ae hzint hwint (Eventually.of_forall fun ω =>
        monotoneOn_laplaceKernel (X 0 ω / B n) hz0.le hw0.le hzw)
    dsimp only [T]
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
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
    have hI : Set.Ioo (y / 2) (2 * y) ∈ 𝓝 y :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hgcont : ContinuousAt (fun z : ℝ => z ^ α) y :=
      Real.continuousAt_rpow_const y α (Or.inl hy.ne')
    have hlt : ∃ᶠ s in 𝓝[<] y, Tendsto (fun n : ℕ => T n s) atTop (𝓝 (s ^ α)) := by
      have hpos : ∀ᶠ s : ℝ in 𝓝[<] y, 0 < s :=
        (eventually_gt_nhds hy).filter_mono nhdsWithin_le_nhds
      exact (hpos.mono fun s hs => hphi s hs).frequently
    have hgt : ∃ᶠ s in 𝓝[>] y, Tendsto (fun n : ℕ => T n s) atTop (𝓝 (s ^ α)) := by
      have hpos : ∀ᶠ s : ℝ in 𝓝[>] y, 0 < s :=
        (eventually_gt_nhds hy).filter_mono nhdsWithin_le_nhds
      exact (hpos.mono fun s hs => hphi s hs).frequently
    have hjoint := TauCeti.tendsto_uncurry_nhds_prod_of_monotoneOn
      (f := fun z : ℝ => fun n : ℕ => T n z) (g := fun z : ℝ => z ^ α)
      (I := Set.Ioo (y / 2) (2 * y)) hI
      (hTmono.mono fun n hn => hn.mono fun z hz => lt_trans (by linarith : 0 < y / 2) hz.1)
      hgcont hlt hgt
    have hcomp := hjoint.comp (hzlim.prodMk tendsto_id)
    refine hcomp.congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply, Function.uncurry, id_eq]
  have hDeq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ν.pgfDefect (y / B n) = (1 - y / B n) * T n (z n) := by
    filter_upwards [hu_event, hB] with n hn hBpos
    have hD := ν.pgfDefect_eq_mul_integral hcrit (div_pos hy hBpos) hn.2
    have hi_eq : (∫ k : ℕ, laplaceKernel (-Real.log (1 - y / B n)) ((k : ℝ) - 1) ∂ν) =
        ∫ ω, laplaceKernel (z n) (X 0 ω / B n) ∂P := by
      have hp : (∫ ω : ℕ → ℕ, laplaceKernel (-Real.log (1 - y / B n)) (X 0 ω) ∂P) =
          ∫ k : ℕ, laplaceKernel (-Real.log (1 - y / B n)) ((k : ℝ) - 1) ∂ν := by
        have h := hIIDeval.integral_comp
          (f := fun k : ℕ => laplaceKernel (-Real.log (1 - y / B n)) ((k : ℝ) - 1))
          (Measurable.of_discrete.aestronglyMeasurable)
        simpa [Function.comp_def, X] using h
      rw [← hp]
      apply integral_congr_ae
      filter_upwards with ω
      have hz_eq : z n = B n * (-Real.log (1 - y / B n)) := by dsimp only [z]; ring
      rw [hz_eq]
      simp only [TauCeti.laplaceKernel_def]
      have h1 : -(B n * -Real.log (1 - y / B n)) * (X 0 ω / B n) =
          -(-Real.log (1 - y / B n)) * X 0 ω := by field_simp [hBpos.ne']
      have h2 : (B n * -Real.log (1 - y / B n)) * (X 0 ω / B n) =
          (-Real.log (1 - y / B n)) * X 0 ω := by field_simp [hBpos.ne']
      rw [h1, h2]
    have hval : ν.pgfDefect (y / B n) =
        (1 - y / B n) * (∫ ω, laplaceKernel (z n) (X 0 ω / B n) ∂P) := by
      rw [hD, hi_eq]
    rw [hval]; dsimp only [T]; ring
  have hlim_mul : Tendsto (fun n : ℕ => (1 - y / B n) * T n (z n)) atTop (𝓝 (y ^ α)) := by
    have h1 : Tendsto (fun n : ℕ => 1 - y / B n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu0
    simpa using h1.mul hTz
  refine hlim_mul.congr' ?_
  filter_upwards [hDeq] with n hn; exact hn.symm
end TauCeti.Probability
