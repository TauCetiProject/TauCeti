/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Asymptotics.RegularVariation.TruncatedMoment
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TruncatedMoment
import TauCeti.Probability.CentralLimitTheorem.CharFun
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

/-- Let `ℓ` be slowly varying and let `φ` satisfy `φ(0) = 1` and
`(φ(t) - 1) / (t² ℓ(1 / |t|)) → -κ` as `t → 0`, `t ≠ 0`. If `a n → ∞` and `n ℓ(a n) / a n² → w`,
then `n (φ(t / a n) - 1) → -κ w t²`. -/
private theorem tendsto_mul_comp_div_sub_one {φ : ℝ → ℂ} {ℓ : ℝ → ℝ} {κ w : ℝ}
    (hφ0 : φ 0 = 1) (hℓ : IsRegularlyVarying 0 ℓ)
    (hφ : Tendsto (fun t : ℝ ↦ (φ t - 1) / ((t ^ 2 * ℓ |t|⁻¹ : ℝ) : ℂ)) (𝓝[≠] 0)
      (𝓝 (-κ))) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (haw : Tendsto (fun n : ℕ ↦ n * ℓ (a n) / a n ^ 2) atTop (𝓝 w)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * (φ (t / a n) - 1)) atTop (𝓝 (-(κ * w * t ^ 2))) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [hφ0]
  have hinv : Tendsto (fun n ↦ t / a n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ha.const_div_atTop t, (ha.eventually_gt_atTop 0).mono fun n hn ↦
      div_ne_zero ht hn.ne'⟩
  have hratio := (hℓ.tendsto_div |t|⁻¹ (by positivity)).comp ha
  rw [Real.rpow_zero] at hratio
  have hlim := ((continuous_ofReal.tendsto _).comp
    ((haw.mul hratio).const_mul (t ^ 2))).mul (hφ.comp hinv)
  rw [show ((t ^ 2 * (w * 1) : ℝ) : ℂ) * -κ = -(κ * w * t ^ 2) by push_cast; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0, ha.eventually hℓ.eventually_pos,
    (ha.atTop_mul_const (inv_pos.2 (abs_pos.2 ht))).eventually hℓ.eventually_pos] with n hn h1 h2
  have habs : |t / a n|⁻¹ = a n * |t|⁻¹ := by
    rw [abs_div, abs_of_pos hn, inv_div, div_eq_mul_inv]
  simp only [Function.comp_apply, habs]
  generalize ℓ (a n) = A at h1 ⊢
  generalize ℓ (a n * |t|⁻¹) = B at h2 ⊢
  have hA := ofReal_ne_zero.2 h1.ne'
  have hB := ofReal_ne_zero.2 h2.ne'
  have hn' := ofReal_ne_zero.2 hn.ne'
  have ht' := ofReal_ne_zero.2 ht
  push_cast
  field_simp

/-- The central limit theorem for summands whose centred law has characteristic function `φ` with
`(φ(t) - (1 + i m t)) / (t² ℓ(1 / |t|)) → -κ` as `t → 0`, where `ℓ` is slowly varying and `m` is the
mean of the centred law, which is `0`. -/
private theorem tendstoInDistribution_gaussianReal_of_tendsto_charFun_sub_div
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {μ : Measure ℝ}
    (hμ : P.map (fun ω ↦ X 0 ω - P[X 0]) = μ) {ℓ : ℝ → ℝ} {κ w : ℝ} {v : ℝ≥0}
    (hℓ : IsRegularlyVarying 0 ℓ)
    (hφ : Tendsto (fun t : ℝ ↦ (charFun μ t - (μ.real Set.univ + t * (∫ x, x ∂μ : ℝ) * I)) /
      ((t ^ 2 * ℓ |t|⁻¹ : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 (-κ))) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (haw : Tendsto (fun n : ℕ ↦ n * ℓ (a n) / a n ^ 2) atTop (𝓝 w)) (hv : κ * w = v / 2) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - n * P[X 0]) / a n) atTop
      id (fun _ ↦ P) (gaussianReal 0 v) := by
  have hX0 : AEMeasurable (fun ω ↦ X 0 ω - P[X 0]) P := (hident 0).aemeasurable_fst.sub_const _
  have : IsProbabilityMeasure μ := hμ ▸ (Measure.isProbabilityMeasure_map_iff hX0).2 ‹_›
  -- The mean is `0` also when `X 0` is not integrable, where `P[X 0] = 0`.
  have hmean : ∫ x, x ∂μ = 0 := by
    rw [← hμ, integral_map hX0 (by fun_prop)]
    by_cases hint : Integrable (X 0) P
    · simp [integral_sub hint]
    · simp [integral_undef hint]
  refine hindep.tendstoInDistribution_gaussianReal_of_tendsto_mul_charFun_sub_one hident fun t ↦ ?_
  have h := tendsto_mul_comp_div_sub_one (φ := charFun μ) (by simp) hℓ
    (by simpa [hmean] using hφ) ha haw t
  rw [← ofReal_mul, hv] at h
  rw [hμ]
  convert h using 2
  push_cast
  ring

/-- **The central limit theorem under slow variation.** Let `X 0, X 1, …` be independent identically
distributed real random variables such that the truncated second moment `L₀` of the law of
`X 0 - E[X 0]` is slowly varying. If `a n → ∞` and `n L₀(a n) / a n² → v`, then
`(X 0 + ⋯ + X (n - 1) - n E[X 0]) / a n` converges in distribution to `N(0, v)`; for `v = 0` this
is the point mass at `0`. The variance may be infinite. The mean is finite, by
`TauCeti.integrable_id_of_isRegularlyVarying_truncSecondMoment`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_gaussianReal_of_truncSecondMoment
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL : IsRegularlyVarying 0 (truncSecondMoment (P.map fun ω ↦ X 0 ω - P[X 0]))) {a : ℕ → ℝ}
    {v : ℝ≥0} (ha : Tendsto a atTop atTop)
    (hav : Tendsto (fun n : ℕ ↦ n * truncSecondMoment (P.map fun ω ↦ X 0 ω - P[X 0]) (a n) /
      a n ^ 2) atTop (𝓝 v)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - n * P[X 0]) / a n) atTop
      id (fun _ ↦ P) (gaussianReal 0 v) := by
  have := (Measure.isProbabilityMeasure_map_iff
    ((hident 0).aemeasurable_fst.sub_const P[X 0])).2 ‹_›
  exact tendstoInDistribution_gaussianReal_of_tendsto_charFun_sub_div hindep hident rfl hL
    (κ := 1 / 2) (by simpa [neg_div] using tendsto_charFun_sub_div_truncSecondMoment hL) ha hav
    (by ring)

/-- **The central limit theorem for tails of order `x⁻²`.** Let `X 0, X 1, …` be independent
identically distributed real random variables with `x² P(|X 0| > x) → c` as `x → ∞`. Then
`(X 0 + ⋯ + X (n - 1) - n E[X 0]) / √(n log n)` converges in distribution to `N(0, c)`. For `c > 0`
the variance is infinite; for `c = 0` the limit is the point mass at `0`. The mean is finite, by
`AEMeasurable.integrable_of_tendsto_weighted_tail`. No balance between the two tails is needed. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_gaussianReal_of_tendsto_sq_mul_tail
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : ℝ≥0}
    (htail : Tendsto (fun x : ℝ ↦ x ^ 2 * P.real {ω | x < |X 0 ω|}) atTop (𝓝 c)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (∑ i ∈ Finset.range n, X i ω - n * P[X 0]) / √(n * Real.log n)) atTop id (fun _ ↦ P)
      (gaussianReal 0 c) := by
  have hX0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hcentred := hX0.tendsto_rpow_mul_measureReal_map_sub_const (α := 2)
    (by simpa using htail) P[X 0]
  -- `n log (a n) / a n² = log (a n) / log n → 1 / 2` for `a n = √(n log n)`.
  have haw : Tendsto (fun n : ℕ ↦ n * Real.log √(n * Real.log n) / √(n * Real.log n) ^ 2) atTop
      (𝓝 (1 / 2)) := by
    refine (Real.tendsto_log_sqrt_mul_log_div_log.comp tendsto_natCast_atTop_atTop).congr'
      ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    simp only [Function.comp_apply]
    rw [Real.sq_sqrt (mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg n)),
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hn.ne')]
  exact tendstoInDistribution_gaussianReal_of_tendsto_charFun_sub_div hindep hident rfl
    isRegularlyVarying_log (Tendsto.charFun_sub_div_log (by simpa using hcentred))
    (Real.tendsto_sqrt_mul_log_atTop.comp tendsto_natCast_atTop_atTop) haw (by ring)

end TauCeti
