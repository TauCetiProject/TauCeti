/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Asymptotics.RegularVariation.TruncatedMoment
public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Law
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.CentralLimitTheorem.SlowVariation
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.LocalLimit.Norming
import TauCeti.Probability.LocalLimit.Stable.CharFun
import TauCeti.Probability.LocalLimit.Stable.Nonlattice
import TauCeti.Probability.Moments.Tail.Basic

/-!
# Local limit theorems under a slowly varying truncated second moment

Let `X 0, X 1, …` be independent identically distributed integer random variables whose common law
has maximal span `d` on `c + dℤ`, with sums `S n` and mean `m`. Suppose that the truncated second
moment `L₀` of the law of `X 0 - m` is slowly varying and that `n L₀(a n) / a n² → v > 0`. For
integer variables this forces `a n → ∞`. Then `(S n - n m) / a n` converges in distribution to
`N(0, v)`, also when the variance is infinite. This file proves the local form of this convergence:
uniformly over the `k` in `n c + dℤ`,

`a n / d · P(S n = k) - g((k - n m) / a n) → 0`,

where `g` is the density of `N(0, v)`.

If `x² P(|X 0| > x) → v > 0`, the variance is infinite, `L₀ x ∼ 2 v log x`, and the theorem applies
with `a n = √(n log n)`. This norming is larger than the `√n` of a finite variance by the slowly
varying factor `√(log n)`, so in particular `√n P(S n = k) → 0` uniformly in `k`.

For real variables with a nonlattice law, one not carried by any `c + dℤ` with `d > 0`, the local
form concerns intervals: if `a n → ∞`, then for every `H`, uniformly in the real `x` and in
`h ∈ [0, H]`,

`a n · P(S n ∈ [x, x + h]) - h g((x - n m) / a n) → 0`.

This is Stone's theorem, `ProbabilityTheory.iIndepFun.localLimit_stable_nonlattice`, for the same
convergence in distribution. Here `a n → ∞` has to be assumed: if `X 0` is uniform on `[-1, 1]`,
then `n L₀(a n) / a n² → 1` for `a n = 3 / n`.

The lattice case is the general lattice theorem
`ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendstoInDistribution`. The convergence in
distribution is the central limit theorem under slow variation, and the bound on the characteristic
function is the one that holds in the domain of attraction of every stable law, here of index `2`.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_truncSecondMoment`: the local limit theorem
  for a slowly varying truncated second moment.
* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_sq_mul_tail`: the case of tails of
  order `x⁻²`.
* `ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_truncSecondMoment` and
  `ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_tendsto_sq_mul_tail`: the same two theorems
  for nonlattice laws.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121.
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of Mathematics
  and its Applications 27, Cambridge University Press, 1989, Theorem 8.4.2, p. 351.
* C. Stone, *A local limit theorem for nonlattice multi-dimensional distribution functions*,
  Ann. Math. Statist. 36 (1965), 546–551.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The truncated second moments about `m` of a measure on `ℤ`, at levels `x ≤ M`, take finitely
many values. -/
private theorem finite_image_truncSecondMoment_map_intCast_sub (ν : Measure ℤ) (m M : ℝ) :
    (truncSecondMoment (ν.map fun k : ℤ ↦ (k : ℝ) - m) '' Iic M).Finite := by
  have hg : Measurable fun k : ℤ ↦ (k : ℝ) - m := measurable_of_countable _
  have hfin : {k : ℤ | (k : ℝ) - m ∈ Icc (-M) M}.Finite := by
    refine (finite_Icc ⌈m - M⌉ ⌊m + M⌋).subset fun k hk ↦ ?_
    rw [mem_ofPred_eq, mem_Icc] at hk
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  refine (hfin.finite_subsets.image fun s ↦ ∫ k in s, ((k : ℝ) - m) ^ 2 ∂ν).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨{k : ℤ | (k : ℝ) - m ∈ Icc (-x) x}, fun k hk ↦ ?_, ?_⟩
  · exact Icc_subset_Icc (neg_le_neg hx) hx hk
  · rw [truncSecondMoment_def, setIntegral_map measurableSet_Icc (by fun_prop) hg.aemeasurable]
    rfl

/-- For the truncated second moment `L₀` about any `m` of a measure on `ℤ`, the relation
`n L₀(a n) / a n² → v > 0` forces `a n → ∞`: on bounded levels `L₀` takes finitely many values, so
its positive values are bounded below. -/
private theorem tendsto_atTop_of_tendsto_mul_truncSecondMoment_div_sq {ν : Measure ℤ}
    {m v : ℝ} (hv : 0 < v) {a : ℕ → ℝ}
    (hav : Tendsto (fun n : ℕ ↦ n * truncSecondMoment (ν.map fun k : ℤ ↦ (k : ℝ) - m) (a n) /
      a n ^ 2) atTop (𝓝 v)) : Tendsto a atTop atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  set L := truncSecondMoment (ν.map fun k : ℤ ↦ (k : ℝ) - m)
  have hfin := (finite_image_truncSecondMoment_map_intCast_sub ν m M).subset
    (sdiff_subset (t := {0}))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl 0 (by simp)
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 * v * M ^ 2 / ε)
  filter_upwards [hav.eventually_const_lt hv, hav.eventually_lt_const (by linarith : v < 2 * v),
    hlarge] with n hpos hlt hn
  by_contra! hM
  have ha0 : a n ≠ 0 := fun h ↦ by simp [h] at hpos
  have hsq : 0 < a n ^ 2 := by positivity
  have hL0 : L (a n) ≠ 0 := fun h ↦ by simp [h] at hpos
  have han : 0 ≤ a n := by
    by_contra! h
    exact hL0 (truncSecondMoment_of_neg _ h)
  have hLε : ε ≤ L (a n) := by
    by_contra! h
    exact hball (by simpa [abs_of_nonneg (truncSecondMoment_nonneg _ _)] using h)
      ⟨⟨a n, hM.le, rfl⟩, hL0⟩
  rw [div_lt_iff₀ hsq] at hlt
  rw [div_lt_iff₀ hε] at hn
  have h1 : a n ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ han hM.le 2
  nlinarith [mul_le_mul_of_nonneg_left hLε (Nat.cast_nonneg (α := ℝ) n)]

/-- **The lattice local limit theorem under slow variation.** Let `X 0, X 1, …` be independent
identically distributed integer random variables whose law has maximal span `d` on `c + dℤ`, and
such that the truncated second moment `L₀` of the law of `X 0 - E[X 0]` is slowly varying. If
`n L₀(a n) / a n² → v > 0`, then, uniformly over the integers `k` in `n c + dℤ`,
`a n / d · P(X 0 + ⋯ + X (n - 1) = k) - g((k - n E[X 0]) / a n) → 0`, where `g` is the density of
`N(0, v)`. The hypotheses force `a n → ∞`, so this is not assumed. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_lattice_of_truncSecondMoment
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d)
    (hL : IsRegularlyVarying 0
      (truncSecondMoment (P.map fun ω ↦ (X 0 ω : ℝ) - ∫ ω, (X 0 ω : ℝ) ∂P)))
    {a : ℕ → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hav : Tendsto (fun n : ℕ ↦ n * truncSecondMoment
      (P.map fun ω ↦ (X 0 ω : ℝ) - ∫ ω, (X 0 ω : ℝ) ∂P) (a n) / a n ^ 2) atTop (𝓝 v)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |a n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        gaussianPDFReal 0 v ((k - n * ∫ ω, (X 0 ω : ℝ) ∂P) / a n)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hindep' : iIndepFun (fun i ω ↦ (X i ω : ℝ)) P := hindep.comp (fun _ ↦ Int.cast) fun _ ↦ hcast
  have hident' (i : ℕ) : IdentDistrib (fun ω ↦ (X i ω : ℝ)) (fun ω ↦ (X 0 ω : ℝ)) P P :=
    (hident i).comp hcast
  have hmap := AEMeasurable.map_map_of_aemeasurable (μ := P)
    (hcast.sub_const (∫ ω, (X 0 ω : ℝ) ∂P)).aemeasurable (hident 0).aemeasurable_fst
  rw [Function.comp_def] at hmap
  have ha : Tendsto a atTop atTop := tendsto_atTop_of_tendsto_mul_truncSecondMoment_div_sq
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)) (by rwa [hmap])
  have hconv := hindep'.tendstoInDistribution_gaussianReal_of_truncSecondMoment hident' hL ha hav
  -- A stable law of index `2` gives the bound `exp (-κ |t|)` for `1 ≤ |t| ≤ δ a n`.
  obtain ⟨δ, hδ, κ, hκ, hbound⟩ := hindep'.exists_norm_charFun_pow_le_exp hident'
    (isStableLawWithIndex_two_gaussianReal 0 hv) hconv one_half_lt_one
  have hG : Integrable fun t : ℝ ↦ (Icc (-1 : ℝ) 1).indicator 1 t + Real.exp (-(κ * |t|)) :=
    ((integrable_indicator_iff measurableSet_Icc).2
      continuousOn_const.integrableOn_Icc).add (integrable_exp_neg_mul_abs hκ)
  rw [← charFunDensity_gaussianReal]
  refine hindep.localLimit_lattice_of_tendstoInDistribution hident hspan ha hconv hδ hG ?_
  filter_upwards [hbound] with n hn t ht
  rcases le_or_gt 1 |t| with h1 | h1
  · refine (hn t h1 (ht.trans (by gcongr; exact le_abs_self _))).trans ?_
    rw [one_div_mul_cancel two_ne_zero, Real.rpow_one]
    exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ ↦ zero_le_one) t)
  · rw [indicator_of_mem (abs_le.1 h1.le)]
    refine (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)).trans ?_
    simp [(Real.exp_pos _).le]

/-- **Stone's local limit theorem under slow variation.** Let `X 0, X 1, …` be independent
identically distributed real random variables with a nonlattice law, such that the truncated second
moment `L₀` of the law of `X 0 - E[X 0]` is slowly varying. If `a n → ∞` and
`n L₀(a n) / a n² → v > 0`, then, uniformly in the real `x` and in `h ∈ [0, H]`,
`a n · P(X 0 + ⋯ + X (n - 1) ∈ [x, x + h]) - h g((x - n E[X 0]) / a n) → 0`, where `g` is the
density of `N(0, v)`. The variance may be infinite. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_truncSecondMoment
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw)
    (hL : IsRegularlyVarying 0 (truncSecondMoment (P.map fun ω ↦ X 0 ω - P[X 0])))
    {a : ℕ → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (ha : Tendsto a atTop atTop)
    (hav : Tendsto (fun n : ℕ ↦ n * truncSecondMoment (P.map fun ω ↦ X 0 ω - P[X 0]) (a n) /
      a n ^ 2) atTop (𝓝 v)) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |a n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * gaussianPDFReal 0 v ((x - n * P[X 0]) / a n)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  rw [← charFunDensity_gaussianReal]
  exact hindep.localLimit_stable_nonlattice hident hlattice (ha.eventually_gt_atTop 0)
    (isStableLawWithIndex_two_gaussianReal 0 hv).not_isDegenerate
    (hindep.tendstoInDistribution_gaussianReal_of_truncSecondMoment hident hL ha hav) H

/-- **Stone's local limit theorem for tails of order `x⁻²`.** Let `X 0, X 1, …` be independent
identically distributed real random variables with a nonlattice law, with `x² P(|X 0| > x) → v > 0`
as `x → ∞`. Then, uniformly in the real `x` and in `h ∈ [0, H]`,
`√(n log n) · P(X 0 + ⋯ + X (n - 1) ∈ [x, x + h]) - h g((x - n E[X 0]) / √(n log n)) → 0`, where `g`
is the density of `N(0, v)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_tendsto_sq_mul_tail
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw) {v : ℝ≥0} (hv : v ≠ 0)
    (htail : Tendsto (fun x : ℝ ↦ x ^ 2 * P.real {ω | x < |X 0 ω|}) atTop (𝓝 v)) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |√(n * Real.log n) * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * gaussianPDFReal 0 v ((x - n * P[X 0]) / √(n * Real.log n))| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have ha : Tendsto (fun n : ℕ ↦ √(n * Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_mul_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [← charFunDensity_gaussianReal]
  exact hindep.localLimit_stable_nonlattice hident hlattice (ha.eventually_gt_atTop 0)
    (isStableLawWithIndex_two_gaussianReal 0 hv).not_isDegenerate
    (hindep.tendstoInDistribution_gaussianReal_of_tendsto_sq_mul_tail hident htail) H

/-- **The lattice local limit theorem for tails of order `x⁻²`.** Let `X 0, X 1, …` be independent
identically distributed integer random variables whose law has maximal span `d` on `c + dℤ`, with
`x² P(|X 0| > x) → v > 0` as `x → ∞`. Then, uniformly over the integers `k` in `n c + dℤ`,
`√(n log n) / d · P(X 0 + ⋯ + X (n - 1) = k) - g((k - n E[X 0]) / √(n log n)) → 0`, where `g` is the
density of `N(0, v)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_sq_mul_tail
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) {v : ℝ≥0} (hv : v ≠ 0)
    (htail : Tendsto (fun x : ℝ ↦ x ^ 2 * P.real {ω | x < |(X 0 ω : ℝ)|}) atTop (𝓝 v)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |√(n * Real.log n) / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        gaussianPDFReal 0 v ((k - n * ∫ ω, (X 0 ω : ℝ) ∂P) / √(n * Real.log n))| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp_aemeasurable (hident 0).aemeasurable_fst
  have hlog := (Tendsto.truncSecondMoment_div_log (by
    simpa using hX0.tendsto_rpow_mul_measureReal_map_sub_const two_pos (by simpa using htail)
      (∫ ω, (X 0 ω : ℝ) ∂P)) :
    Tendsto (fun x ↦ truncSecondMoment (P.map fun ω ↦ (X 0 ω : ℝ) - ∫ ω, (X 0 ω : ℝ) ∂P) x /
      Real.log x) atTop (𝓝 (2 * v)))
  have : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have ha : Tendsto (fun n : ℕ ↦ √(n * Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_mul_log_atTop.comp tendsto_natCast_atTop_atTop
  refine hindep.localLimit_lattice_of_truncSecondMoment hident hspan
    (isRegularlyVarying_log.of_tendsto_div hlog (by positivity)) hv ?_
  -- For `a n = √(n log n)`,
  -- `n L₀(a n) / a n² = (L₀(a n) / log (a n)) (log (a n) / log n) → 2 v / 2`.
  have hlim := (hlog.comp ha).mul
    (Real.tendsto_log_sqrt_mul_log_div_log.comp tendsto_natCast_atTop_atTop)
  rw [show 2 * (v : ℝ) * (1 / 2) = v by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0, ha.eventually_gt_atTop 1] with n hn han
  simp only [Function.comp_apply]
  rw [Real.sq_sqrt (mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg n)),
    div_mul_div_cancel₀ (Real.log_pos han).ne', mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hn.ne')]

end TauCeti.Probability
