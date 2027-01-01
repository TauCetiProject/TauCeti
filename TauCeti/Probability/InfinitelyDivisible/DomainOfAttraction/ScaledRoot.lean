/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
public import TauCeti.Probability.InfinitelyDivisible.ScaledRoot
/-!
# Convergence away from zero for scaled roots
If `(S n - b n) / a n` converges in distribution to a law `ν` with Lévy–Khintchine triplet `T`,
then `n` times the expectation of a bounded continuous `f` vanishing near `0` at
`(X 0 - b n / n) / a n` tends to `∫ f dT.levyMeasure`. The uncentered case states the same for
`X 0 / B n` when `S n / B n` converges to `ν`. These limits pass from convergence of sums to
one-summand expectations. -/
public section
noncomputable section
open MeasureTheory Filter Set TauCeti Real
open scoped ENNReal NNReal Topology
namespace ProbabilityTheory.iIndepFun
/-- Let `X 0, X 1, …` be independent identically distributed real random variables with sums `S n`,
norming constants `a n` and centering constants `b n`. If `(S n - b n) / a n` converges in
distribution to a law `ν` with triplet `T`, then `n` times the expectation of a bounded continuous
`f` vanishing near `0` at `(X 0 - b n / n) / a n` tends to `∫ f dT.levyMeasure`. -/
theorem tendsto_natCast_mul_integral_comp_sub_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X
  i) (X 0) P P) {ν : Measure ℝ} [IsProbabilityMeasure ν] {T : LevyTriplet} (hT : HasLevyTriplet ν T)
  {a b : ℕ → ℝ} (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - b n) / a
  n) atTop id (fun _ : ℕ => P) ν) {f : ℝ → ℝ} (hf : Continuous f) {C ε : ℝ} (hC : ∀ r, |f r| ≤ C)
  (hε : 0 < ε) (hf0 : ∀ r, |r| < ε → f r = 0) : Tendsto (fun n : ℕ => n * ∫ ω, f ((X 0 ω - b n / n)
  / a n) ∂P) atTop (𝓝 (∫ r, f r ∂T.levyMeasure)) := by
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  let ρ : ℕ → Measure ℝ := fun n => (P.map (X 0)).map fun x => (x - b n / n) / a n
  have hrows := (hindep.tendstoInDistribution_sum_range_sub_div_iff_iid hident (ν := ν) (a := a)
    (b := b)).1 hconv
  have hρprob (n : ℕ) : IsProbabilityMeasure (ρ n) := by unfold ρ; infer_instance
  have hav : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0∞) • ρ n) T.levyMeasure :=
    hrows.tendstoAwayFromZero_of_iid tendsto_id hT
  -- Stage 1: rescaled laws and their vague convergence away from zero.
  have hfin := hav.tendsto_integral (f := f) hf hC hε hf0
  -- Stage 2: identify the rescaled integral with the sample integral.
  have hmap : Tendsto (fun n : ℕ => n * ∫ ω, f ((X 0 ω - b n / n) / a n) ∂P) atTop
      (𝓝 (∫ r, f r ∂T.levyMeasure)) := by
    refine hfin.congr' ?_; filter_upwards with n
    rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
    congr 1
    have hint_eq : (∫ r, f r ∂ρ n) = ∫ ω, f ((X 0 ω - b n / n) / a n) ∂P := by
      have hg : Measurable fun x : ℝ => (x - b n / n) / a n := by fun_prop
      have hmap_eq : ρ n = P.map fun ω => (X 0 ω - b n / n) / a n := by
        dsimp only [ρ]; exact AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX
      rw [hmap_eq]; exact integral_map (hg.comp_aemeasurable hX) hf.measurable.aestronglyMeasurable
    rw [hint_eq]
  exact hmap
/-- Let `X 0, X 1, …` be independent identically distributed real random variables with sums `S n`
and norming constants `B n`. If `S n / B n` converges in distribution to a law `ν` with triplet
`T`, then `n E[f (X 0 / B n)] → ∫ f dT.levyMeasure` for bounded continuous `f` vanishing near
`0` (on some `|r| < ε`). -/
theorem tendsto_natCast_mul_integral_comp_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X
  i) (X 0) P P) {ν : Measure ℝ} [IsProbabilityMeasure ν] {T : LevyTriplet} (hT : HasLevyTriplet ν T)
  {B : ℕ → ℝ} (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop
  id (fun _ : ℕ => P) ν) {f : ℝ → ℝ} (hf : Continuous f) {C ε : ℝ} (hC : ∀ r, |f r| ≤ C) (hε : 0 <
  ε) (hf0 : ∀ r, |r| < ε → f r = 0) : Tendsto (fun n : ℕ => n * ∫ ω, f (X 0 ω / B n) ∂P) atTop (𝓝 (∫
  r, f r ∂T.levyMeasure)) := by
  have h := tendsto_natCast_mul_integral_comp_sub_div hindep hident hT (a := B)
    (b := fun _ : ℕ => (0 : ℝ)) (by simpa only [sub_zero] using hconv) hf hC hε hf0
  simpa only [sub_zero, zero_div] using h
end ProbabilityTheory.iIndepFun
