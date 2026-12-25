/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Asymptotics.RegularVariation.TruncatedMoment
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TruncatedMoment
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Moments.Tail.Basic

/-!
# The central limit theorem under a slowly varying truncated second moment

Let `X 0, X 1, …` be independent identically distributed real random variables with sums `S n`, and
let `L₀ x = E[(X 0 - m)²; |X 0 - m| ≤ x]` be the truncated second moment of the centred law,
`m = E[X 0]`. If `L₀` is slowly varying, the sums are asymptotically normal, even when the variance
is infinite: for every `a n → ∞` with `n L₀(a n) / a n² → v`,

`(S n - n m) / a n → N(0, v)` in distribution.

This is the sufficient half of the classical description of the domain of attraction of the normal
law, for any constants `a n` that satisfy the relation above; their existence is not proved here.

A basic case of infinite variance is that of tails of order `x⁻²`: if
`x² P(|X 0| > x) → c > 0`, then `L₀ x ∼ 2 c log x`, so that `a n = √(n log n)` gives `v = c`. This
form of the theorem also holds for `c = 0`, where `L₀` need not vary slowly.

## Main results

* `ProbabilityTheory.iIndepFun.tendstoInDistribution_gaussianReal_of_truncSecondMoment`: the
  theorem for a slowly varying truncated second moment.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_gaussianReal_of_tendsto_sq_mul_tail`: the case
  of tails of order `x⁻²`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, Theorem 6.18, p. 139.
* V. V. Petrov, *Sums of Independent Random Variables*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 82, Springer, 1975, Theorem IV.13, p. 90.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For a centred law `μ` with slowly varying truncated second moment `L₀`, characteristic function
`φ`, and constants `a n → ∞` with `n L₀(a n) / a n² → v`, `n (φ(t / a n) - 1) → -v t² / 2`. -/
private theorem tendsto_mul_charFun_div_sub_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL : IsRegularlyVarying 0 (truncSecondMoment μ)) (hmean : ∫ x, x ∂μ = 0) {a : ℕ → ℝ} {v : ℝ}
    (ha : Tendsto a atTop atTop)
    (hav : Tendsto (fun n : ℕ ↦ n * truncSecondMoment μ (a n) / a n ^ 2) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * (charFun μ (t / a n) - 1)) atTop (𝓝 (-(v * t ^ 2 / 2))) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hinv : Tendsto (fun n ↦ t / a n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ha.const_div_atTop t, (ha.eventually_gt_atTop 0).mono fun n hn ↦
      div_ne_zero ht hn.ne'⟩
  have hφ := (tendsto_charFun_sub_div_truncSecondMoment hL).comp hinv
  have hratio := (hL.tendsto_div |t|⁻¹ (by positivity)).comp ha
  rw [Real.rpow_zero] at hratio
  have hlim := ((continuous_ofReal.tendsto _).comp ((hav.mul hratio).const_mul (t ^ 2))).mul hφ
  have hval : ((t ^ 2 * (v * 1) : ℝ) : ℂ) * (-1 / 2) = -(v * t ^ 2 / 2) := by
    push_cast
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0, ha.eventually hL.eventually_pos,
    (ha.atTop_mul_const (inv_pos.2 (abs_pos.2 ht))).eventually hL.eventually_pos] with n hn h1 h2
  have habs : |t / a n|⁻¹ = a n * |t|⁻¹ := by
    rw [abs_div, abs_of_pos hn, inv_div, div_eq_mul_inv]
  simp only [Function.comp_apply, habs, hmean, probReal_univ]
  generalize truncSecondMoment μ (a n) = A at h1 ⊢
  generalize truncSecondMoment μ (a n * |t|⁻¹) = B at h2 ⊢
  generalize charFun μ (t / a n) = z
  have hA := ofReal_ne_zero.2 h1.ne'
  have hB := ofReal_ne_zero.2 h2.ne'
  have hn' := ofReal_ne_zero.2 hn.ne'
  have ht' := ofReal_ne_zero.2 ht
  push_cast
  field_simp
  ring

/-- For a centred law `μ` with `x² μ {|y| > x} → c`, characteristic function `φ`, and
`a n = √(n log n)`, `n (φ(t / a n) - 1) → -c t² / 2`. -/
private theorem tendsto_mul_charFun_div_sqrt_sub_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℝ} (h : Tendsto (fun x : ℝ ↦ x ^ 2 * μ.real {y | x < |y|}) atTop (𝓝 c))
    (hmean : ∫ x, x ∂μ = 0) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * (charFun μ (t / √(n * Real.log n) : ℝ) - 1)) atTop
      (𝓝 (-(c * t ^ 2 / 2))) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have ha : Tendsto (fun n : ℕ ↦ √(n * Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_mul_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ t / √(n * Real.log n)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ha.const_div_atTop t, (ha.eventually_gt_atTop 0).mono fun n hn ↦
      div_ne_zero ht hn.ne'⟩
  -- `n s² log (1 / |s|) = t² (log a n - log |t|) / log n → t² / 2` at `s = t / a n`.
  have hscale := (((Real.tendsto_log_sqrt_mul_log_div_log.comp tendsto_natCast_atTop_atTop).sub
    ((tendsto_const_nhds (x := Real.log |t|)).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).const_mul (t ^ 2))
  have hlim := ((continuous_ofReal.tendsto _).comp hscale).mul (h.charFun_sub_div_log.comp hinv)
  rw [show ((t ^ 2 * (1 / 2 - 0) : ℝ) : ℂ) * -c = -(c * t ^ 2 / 2) by push_cast; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1, ha.eventually_gt_atTop |t|] with n hn hnt
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.2 hn
  have hlogn := Real.log_pos hn1
  have ht0 : 0 < |t| := abs_pos.2 ht
  have ha0 : 0 < √(n * Real.log n) := ht0.trans hnt
  have hlogs : Real.log |t / √(n * Real.log n)|⁻¹ = Real.log √(n * Real.log n) - Real.log |t| := by
    rw [abs_div, abs_of_pos ha0, inv_div, Real.log_div ha0.ne' ht0.ne']
  have hsq : (t / √(n * Real.log n)) ^ 2 = t ^ 2 / (n * Real.log n) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hdiff : 0 < Real.log √(n * Real.log n) - Real.log |t| := sub_pos.2 (Real.log_lt_log ht0 hnt)
  simp only [Function.comp_apply, hlogs, hsq, hmean, probReal_univ]
  rw [← sub_div]
  generalize Real.log √(n * Real.log n) - Real.log |t| = A at hdiff ⊢
  generalize charFun μ (t / √(n * Real.log n)) = z
  generalize Real.log n = B at hlogn ⊢
  have hA := ofReal_ne_zero.2 hdiff.ne'
  have hB := ofReal_ne_zero.2 hlogn.ne'
  have ht' := ofReal_ne_zero.2 ht
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast
  field_simp
  ring

/-- The convergence of `n (φ(t / a n) - 1)`, with `φ` the characteristic function of the centred
summand, gives the convergence in distribution of the normalized sums to `N(0, v)`. The mean of the
centred summand is `0` even when `X 0` is not integrable, where `P[X 0] = 0`. -/
private theorem tendstoInDistribution_of_tendsto_mul_charFun_sub_one [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {a : ℕ → ℝ} {v : ℝ≥0}
    (h : IsProbabilityMeasure (P.map fun ω ↦ X 0 ω - P[X 0]) →
      ∫ x, x ∂(P.map fun ω ↦ X 0 ω - P[X 0]) = 0 → ∀ t : ℝ,
        Tendsto (fun n : ℕ ↦ (n : ℂ) * (charFun (P.map fun ω ↦ X 0 ω - P[X 0]) (t / a n) - 1)) atTop
          (𝓝 (-(v * t ^ 2 / 2)))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - n * P[X 0]) / a n) atTop
      id (fun _ ↦ P) (gaussianReal 0 v) := by
  have hX (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  set m := P[X 0]
  set Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - m
  set μ := P.map (Y 0)
  have hY0 : AEMeasurable (Y 0) P := (hX 0).sub_const m
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hY0).2 ‹_›
  have hmean : ∫ x, x ∂μ = 0 := by
    rw [integral_map hY0 (by fun_prop)]
    by_cases hint : Integrable (X 0) P
    · simp [Y, integral_sub hint, m]
    · simp [Y, m, integral_undef hint]
  have hYindep : iIndepFun Y P := hindep.comp (fun _ x ↦ x - m) fun _ ↦ by fun_prop
  have hYident (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    (hident i).comp (u := fun x ↦ x - m) (by fun_prop)
  rw [tendstoInDistribution_iff_tendsto_charFun (fun _ ↦ by fun_prop) aemeasurable_id,
    Measure.map_id]
  intro t
  have hchar (n : ℕ) : charFun (P.map fun ω ↦ (∑ i ∈ Finset.range n, X i ω - n * m) / a n) t =
      (1 + (charFun μ (t / a n) - 1)) ^ n := by
    have := hYindep.charFun_map_sum_range_sub_div hYident n (a n) 0 t
    simpa [Y, Finset.sum_sub_distrib] using this
  simp only [hchar]
  rw [charFun_gaussianReal]
  refine tendsto_one_add_pow_exp_of_tendsto ?_
  simpa using h ‹_› hmean t

/-- **The central limit theorem under slow variation.** Let `X 0, X 1, …` be independent identically
distributed real random variables such that the truncated second moment `L₀` of the law of
`X 0 - E[X 0]` is slowly varying. If `a n → ∞` and `n L₀(a n) / a n² → v`, then
`(X 0 + ⋯ + X (n - 1) - n E[X 0]) / a n` converges in distribution to `N(0, v)`; for `v = 0` this
is the point mass at `0`. The variance may be infinite. The mean is finite by slow variation. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_gaussianReal_of_truncSecondMoment
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL : IsRegularlyVarying 0 (truncSecondMoment (P.map fun ω ↦ X 0 ω - P[X 0]))) {a : ℕ → ℝ}
    {v : ℝ≥0} (ha : Tendsto a atTop atTop)
    (hav : Tendsto (fun n : ℕ ↦ n * truncSecondMoment (P.map fun ω ↦ X 0 ω - P[X 0]) (a n) /
      a n ^ 2) atTop (𝓝 v)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - n * P[X 0]) / a n) atTop
      id (fun _ ↦ P) (gaussianReal 0 v) := by
  refine tendstoInDistribution_of_tendsto_mul_charFun_sub_one hindep hident fun _ hmean t ↦ ?_
  simpa using tendsto_mul_charFun_div_sub_one hL hmean ha hav t

/-- **The central limit theorem for tails of order `x⁻²`.** Let `X 0, X 1, …` be independent
identically distributed real random variables with `x² P(|X 0| > x) → c` as `x → ∞`. Then
`(X 0 + ⋯ + X (n - 1) - n E[X 0]) / √(n log n)` converges in distribution to `N(0, c)`. For `c > 0`
the variance is infinite; for `c = 0` the limit is the point mass at `0`. No balance between the two
tails is needed. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_gaussianReal_of_tendsto_sq_mul_tail
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : ℝ≥0}
    (htail : Tendsto (fun x : ℝ ↦ x ^ 2 * P.real {ω | x < |X 0 ω|}) atTop (𝓝 c)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (∑ i ∈ Finset.range n, X i ω - n * P[X 0]) / √(n * Real.log n)) atTop id (fun _ ↦ P)
      (gaussianReal 0 c) := by
  have hX0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  refine tendstoInDistribution_of_tendsto_mul_charFun_sub_one hindep hident fun _ hmean t ↦ ?_
  have hcentred := tendsto_rpow_mul_measureReal_abs_add_gt (X := X 0) (Y := fun _ ↦ -P[X 0])
    two_pos (by simpa using htail) (integrable_const _)
  simp only [Real.rpow_two, ← sub_eq_add_neg] at hcentred
  simpa using tendsto_mul_charFun_div_sqrt_sub_one (hcentred.congr fun x ↦ by
    rw [map_measureReal_apply_of_aemeasurable (by fun_prop)
      (measurableSet_lt (by fun_prop) (by fun_prop))]
    simp only [Set.preimage_ofPred_eq]) hmean t

end TauCeti
