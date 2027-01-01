/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.GeneratingFunction.Endpoint
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The critical Galton–Watson generating function

For an offspring law of mean one, the reciprocal defect of its generating function
converges at one from the left to half the extended variance. This includes infinite
variance and the point mass at one. With finite variance the same limit holds as the argument
tends to one in the closed unit disc of `ℝ` or `ℂ`
(`TauCeti.Probability.tendsto_inv_one_sub_integral_pow_sub_inv_one_sub_of_offspringMean_eq_one`).
A mean-one law with a second moment, other than the point mass at one, has positive variance
(`TauCeti.Probability.variance_pos_of_offspringMean_eq_one`).

An expansion `f(s) = s + c (1 - s) ^ α + o((1 - s) ^ α)` as `s ↑ 1`, with `α > 1`, forces a
measure on `ℕ` to be a probability measure of mean one, with `c ≥ 0`
(`TauCeti.Probability.isProbabilityMeasure_of_tendsto_pgf_sub_div_rpow`,
`TauCeti.Probability.offspringMean_eq_one_of_tendsto_pgf_sub_div_rpow`,
`TauCeti.Probability.nonneg_of_tendsto_pgf_sub_div_rpow`). For `α < 2` and `c ≠ 0` the variance is
infinite (`TauCeti.Probability.evariance_eq_top_of_tendsto_pgf_sub_div_rpow`).

The comparison of the factorial moment with the extended variance adapts the algebra in
[Axiom Math's variance formula][variance]. The reciprocal difference
`(1 - f(s))⁻¹ - (1 - s)⁻¹` is used in the classical generating-function proof of
Kolmogorov's survival estimate. See [Kesten, Ney and Spitzer (1966), §2][kesten-ney-spitzer]
for the finite-variance argument.

[variance]: https://github.com/AxiomMath/BSDTamagawa/blob/5cdbc198a58eea13830614854ab60b7579f78112/BSDTamagawa/Analysis/PGFVariance.lean#L62-L103
[kesten-ney-spitzer]: https://doi.org/10.1137/1111059
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace TauCeti.Probability

private theorem integral_natCast_rclike_eq_one_of_offspringMean_eq_one {𝕜 : Type*} [RCLike 𝕜]
    {ν : Measure ℕ} (h : ν.offspringMean = 1) : ∫ k : ℕ, (k : 𝕜) ∂ν = 1 := by
  rw [← RCLike.ofReal_one, ← Measure.integral_natCast_eq_one_of_offspringMean_eq_one h,
    ← integral_ofReal]
  simp only [RCLike.ofReal_natCast]

/-- For a mean-one law the extended variance equals the extended second factorial moment. -/
theorem evariance_eq_lintegral_descFactorial_two_of_offspringMean_eq_one {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hmean : ν.offspringMean = 1) :
    eVar[(fun k : ℕ ↦ (k : ℝ)); ν] = ∫⁻ k, (k.descFactorial 2 : ℝ≥0∞) ∂ν := by
  rw [evariance_eq_lintegral_ofReal, Measure.integral_natCast_eq_one_of_offspringMean_eq_one hmean]
  have he (k : ℕ) : (k.descFactorial 2 : ℝ≥0∞) + 1 =
      ENNReal.ofReal (((k : ℝ) - 1) ^ 2) + (k : ℝ≥0∞) := by
    have hreal : (k.descFactorial 2 : ℝ) + 1 = ((k : ℝ) - 1) ^ 2 + k := by
      rw [Nat.cast_descFactorial_two]
      ring
    simpa (disch := positivity) [ENNReal.ofReal_add] using congrArg ENNReal.ofReal hreal
  have h := congrArg (fun f : ℕ → ℝ≥0∞ ↦ ∫⁻ k, f k ∂ν) (funext he)
  rw [lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one,
    lintegral_add_left (by fun_prop), ← Measure.offspringMean_def, hmean] at h
  exact ((ENNReal.add_left_inj (by simp : (1 : ℝ≥0∞) ≠ ∞)).mp h).symm

/-- For a mean-one law with a second moment, the second factorial moment, read in `𝕜 = ℝ` or `ℂ`,
is the variance. -/
private theorem integral_descFactorial_two_of_offspringMean_eq_one {𝕜 : Type*} [RCLike 𝕜]
    {ν : Measure ℕ} [IsProbabilityMeasure ν] (hmean : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∫ k, (k.descFactorial 2 : 𝕜) ∂ν = (Var[(fun k : ℕ ↦ (k : ℝ)); ν] : 𝕜) := by
  have hm := Measure.integral_natCast_eq_one_of_offspringMean_eq_one hmean
  have he (k : ℕ) : (k.descFactorial 2 : ℝ) = (k : ℝ) ^ 2 - k := by
    rw [Nat.cast_descFactorial_two]
    ring
  have hreal : ∫ k, (k.descFactorial 2 : ℝ) ∂ν = Var[(fun k : ℕ ↦ (k : ℝ)); ν] := by
    simp only [he, variance_eq_sub hν, Pi.pow_apply, hm, one_pow]
    rw [integral_sub hν.integrable_sq (Measure.integrable_natCast_of_offspringMean_eq_one hmean),
      hm]
  rw [← hreal, ← integral_ofReal]
  simp only [RCLike.ofReal_natCast]

/-- A mean-one offspring law has extended variance zero exactly when it is the point mass at one. -/
theorem evariance_eq_zero_iff_of_offspringMean_eq_one {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hmean : ν.offspringMean = 1) :
    eVar[(fun k : ℕ ↦ (k : ℝ)); ν] = 0 ↔ ν {1} = 1 := by
  rw [evariance_eq_zero_iff (by fun_prop),
    Measure.integral_natCast_eq_one_of_offspringMean_eq_one hmean,
    ← prob_compl_eq_zero_iff (measurableSet_singleton 1)]
  simp only [EventuallyEq, Nat.cast_eq_one, ae_iff, Set.compl_def, Set.mem_singleton_iff]

/-- A mean-one offspring law with a second moment that is not the point mass at one has positive
variance. -/
theorem variance_pos_of_offspringMean_eq_one {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean = 1) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (h1 : ν {1} ≠ 1) :
    0 < Var[(fun k : ℕ ↦ (k : ℝ)); ν] := by
  rw [← ENNReal.ofReal_pos, ofReal_variance hν, pos_iff_ne_zero, ne_eq,
    evariance_eq_zero_iff_of_offspringMean_eq_one hmean]
  exact h1

/-- At criticality the generating function lies above the identity on `[-1, 1]`. -/
theorem self_le_pgf_of_offspringMean_eq_one {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hmean : ν.offspringMean = 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    s ≤ pgf id ν s := by
  have hm := Measure.integral_natCast_eq_one_of_offspringMean_eq_one hmean
  have hk := Measure.integrable_natCast_of_offspringMean_eq_one hmean
  simpa only [hm, pgf_one, probReal_univ, one_mul, add_sub_cancel] using tangent_one_le_pgf hk hs

/-- The reciprocal defect of a critical PGF is nonnegative on `(-1, 1]`. -/
theorem inv_one_sub_pgf_sub_inv_one_sub_nonneg_of_offspringMean_eq_one {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hmean : ν.offspringMean = 1) {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 1) :
    0 ≤ (1 - pgf id ν s)⁻¹ - (1 - s)⁻¹ := by
  rcases hs.2.lt_or_eq with hs' | rfl
  · have hpos := pgf_lt_one_of_offspringMean_ne_zero (hmean.trans_ne one_ne_zero)
      (abs_lt.mpr ⟨hs.1, hs'⟩)
    rw [sub_nonneg]
    exact inv_anti₀ (sub_pos.mpr hpos)
      (sub_le_sub_left (self_le_pgf_of_offspringMean_eq_one hmean ⟨hs.1.le, hs.2⟩) 1)
  · simp only [pgf_one, probReal_univ, sub_self, le_refl]

/-- For a mean-one offspring law, the second-order PGF remainder divided by `(1 - s)²`
converges from the left to half its extended variance. -/
theorem tendsto_ofReal_pgf_quadratic_of_offspringMean_eq_one {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hmean : ν.offspringMean = 1) :
    Tendsto (fun s ↦ ENNReal.ofReal ((pgf id ν s - s) / (1 - s) ^ 2)) (𝓝[<] 1)
      (𝓝 (eVar[(fun k : ℕ ↦ (k : ℝ)); ν] / 2)) := by
  have hm := Measure.integral_natCast_eq_one_of_offspringMean_eq_one hmean
  have hk := Measure.integrable_natCast_of_offspringMean_eq_one hmean
  have he (s : ℝ) : pgf id ν s - 1 + (1 - s) = pgf id ν s - s := by ring
  simpa only [hm, pgf_one, probReal_univ, one_mul, he,
    evariance_eq_lintegral_descFactorial_two_of_offspringMean_eq_one hmean] using
    tendsto_ofReal_pgf_quadratic_nhdsLT_one hk

/-- For a mean-one offspring law, the reciprocal defect of its generating function tends to half
the extended variance as its argument approaches one from the left. This includes infinite
variance and the point mass at one, whose defect and variance are both zero. -/
theorem tendsto_ofReal_inv_one_sub_pgf_sub_inv_one_sub_of_offspringMean_eq_one {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hmean : ν.offspringMean = 1) :
    Tendsto (fun s ↦ ENNReal.ofReal ((1 - pgf id ν s)⁻¹ - (1 - s)⁻¹)) (𝓝[<] 1)
      (𝓝 (eVar[(fun k : ℕ ↦ (k : ℝ)); ν] / 2)) := by
  have hsec := tendsto_ofReal_pgf_secant_nhdsLT_one ν
  rw [pgf_one, probReal_univ, ← Measure.offspringMean_def, hmean] at hsec
  have hdiv := ENNReal.Tendsto.div (tendsto_ofReal_pgf_quadratic_of_offspringMean_eq_one hmean)
    (Or.inr one_ne_zero) hsec (Or.inl ENNReal.one_ne_top)
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  have hpos := hsec.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1), hpos] with s hs hp
  have hs' := sub_pos.mpr hs.2
  have hp' := ENNReal.ofReal_pos.mp hp
  have hf := sub_pos.mpr (pgf_lt_one_of_offspringMean_ne_zero (hmean.trans_ne one_ne_zero)
    ((abs_of_nonneg hs.1).trans_lt hs.2))
  rw [← ENNReal.ofReal_div_of_pos hp']
  congr 1
  field_simp [hs'.ne', hf.ne']
  ring

/-- With infinite extended variance, the real-valued reciprocal defect diverges to infinity. -/
theorem tendsto_inv_one_sub_pgf_sub_inv_one_sub_atTop_of_offspringMean_eq_one {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hmean : ν.offspringMean = 1)
    (hvar : eVar[(fun k : ℕ ↦ (k : ℝ)); ν] = ∞) :
    Tendsto (fun s ↦ (1 - pgf id ν s)⁻¹ - (1 - s)⁻¹) (𝓝[<] 1) atTop := by
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  simpa only [hvar, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)] using
    tendsto_ofReal_inv_one_sub_pgf_sub_inv_one_sub_of_offspringMean_eq_one hmean

/-- The generating function `w ↦ ∫ k, w ^ k ∂ν` of a mean-one offspring law has derivative `1` at
`1` within the closed unit disc of `𝕜 = ℝ` or `ℂ`. -/
theorem hasDerivWithinAt_integral_pow_one_of_offspringMean_eq_one
    {𝕜 : Type*} [RCLike 𝕜] {ν : Measure ℕ} [IsFiniteMeasure ν] (hmean : ν.offspringMean = 1) :
    HasDerivWithinAt (fun w : 𝕜 ↦ ∫ k, w ^ k ∂ν) 1 (Metric.closedBall 0 1) 1 := by
  simpa only [integral_natCast_rclike_eq_one_of_offspringMean_eq_one hmean] using
    hasDerivWithinAt_integral_pow_one (𝕜 := 𝕜)
      (Measure.integrable_natCast_of_offspringMean_eq_one hmean)

/-- **The reciprocal defect on the closed unit disc.** For an offspring law `ν` of mean one and
finite variance `σ²`, the generating function `f w = ∫ k, w ^ k ∂ν` satisfies
`(1 - f w)⁻¹ - (1 - w)⁻¹ → σ² / 2` as `w → 1` in the closed unit disc of `𝕜 = ℝ` or `ℂ`. -/
theorem tendsto_inv_one_sub_integral_pow_sub_inv_one_sub_of_offspringMean_eq_one
    {𝕜 : Type*} [RCLike 𝕜] {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean = 1) (hvar : eVar[(fun k : ℕ ↦ (k : ℝ)); ν] ≠ ∞) :
    Tendsto (fun w : 𝕜 ↦ (1 - ∫ k, w ^ k ∂ν)⁻¹ - (1 - w)⁻¹)
      (𝓝[Metric.closedBall 0 1 \ {1}] 1)
      (𝓝 ((Var[(fun k : ℕ ↦ (k : ℝ)); ν] : 𝕜) / 2)) := by
  have hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν := (evariance_lt_top_iff_memLp
    (Measure.integrable_natCast_of_offspringMean_eq_one hmean).aestronglyMeasurable).mp hvar.lt_top
  have hm' := integral_natCast_rclike_eq_one_of_offspringMean_eq_one (𝕜 := 𝕜) hmean
  -- With `q w = (f w - w) / (1 - w) ^ 2`, the reciprocal defect is `q w / (1 - (1 - w) q w)`.
  have hq := tendsto_integral_pow_quadratic_nhdsWithin_one (𝕜 := 𝕜) hL2.integrable_sq
  rw [integral_descFactorial_two_of_offspringMean_eq_one hmean hL2] at hq
  have hw : Tendsto (fun w : 𝕜 ↦ 1 - w) (𝓝[Metric.closedBall 0 1 \ {1}] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub tendsto_id : Tendsto (fun w : 𝕜 ↦ 1 - w) (𝓝 1) _).mono_left
      nhdsWithin_le_nhds
  have hden := tendsto_const_nhds (x := (1 : 𝕜)).sub (hw.mul hq)
  rw [zero_mul, sub_zero] at hden
  have hdiv := hq.div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hden.eventually_ne one_ne_zero, self_mem_nhdsWithin] with w hne hmem
  have hu : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ hmem.2 h.symm
  simp only [hm', probReal_univ, RCLike.ofReal_one, one_mul] at hne ⊢
  set F := ∫ k, w ^ k ∂ν
  have hfac : 1 - F = (1 - w) * (1 - (1 - w) * ((F - 1 + (1 - w)) / (1 - w) ^ 2)) := by
    field_simp
    ring
  have hF : 1 - F ≠ 0 := hfac ▸ mul_ne_zero hu hne
  simp only [Pi.div_apply]
  rw [div_eq_iff hne]
  field_simp
  ring

/-- With finite extended variance, the real-valued reciprocal defect tends to half the variance. -/
theorem tendsto_inv_one_sub_pgf_sub_inv_one_sub_of_offspringMean_eq_one {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hmean : ν.offspringMean = 1)
    (hvar : eVar[(fun k : ℕ ↦ (k : ℝ)); ν] ≠ ∞) :
    Tendsto (fun s ↦ (1 - pgf id ν s)⁻¹ - (1 - s)⁻¹) (𝓝[<] 1)
      (𝓝 (Var[(fun k : ℕ ↦ (k : ℝ)); ν] / 2)) := by
  -- The left neighbourhood of `1` is contained in the punctured closed unit disc.
  have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Metric.closedBall 0 1 \ {1}] 1 :=
    (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).trans
      (nhdsWithin_mono _ fun s hs ↦
        ⟨mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2.le),
          hs.2.ne⟩)
  have ht := (tendsto_inv_one_sub_integral_pow_sub_inv_one_sub_of_offspringMean_eq_one
    (𝕜 := ℝ) hmean hvar).mono_left hle
  simpa [pgf_def, RCLike.ofReal_real_eq_id] using ht

/-! ### Power expansions at one -/

section PowerExpansion

variable {ν : Measure ℕ} {α c : ℝ}

/-- If the generating function of `ν` is exactly `s + (1 - s) ^ α / d` for `s < 1` close to `1`,
then it has the expansion `s + c (1 - s) ^ α + o((1 - s) ^ α)` as `s ↑ 1`, with `c = 1 / d`. -/
theorem tendsto_pgf_sub_div_rpow_of_pgf_eq {d : ℝ}
    (hν : ∀ᶠ s in 𝓝[<] (1 : ℝ), pgf id ν s = s + (1 - s) ^ α / d) :
    Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 (1 / d)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hν, self_mem_nhdsWithin] with s h hs
  have := (Real.rpow_pos_of_pos (sub_pos.2 hs) α).ne'
  rw [h, add_sub_cancel_left]
  field_simp

/-- A measure on `ℕ` whose generating function is `s + c (1 - s) ^ α + o((1 - s) ^ α)` as `s ↑ 1`,
with `α > 0`, is a probability measure. Finiteness need not be assumed: the generating function
tends to `1`, so its integrals converge near `1`, and their limit is the total mass. -/
theorem isProbabilityMeasure_of_tendsto_pgf_sub_div_rpow (hα : 0 < α)
    (hν : Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 c)) :
    IsProbabilityMeasure ν := by
  have hpow : Tendsto (fun s : ℝ ↦ (1 - s) ^ α) (𝓝[<] 1) (𝓝 0) :=
    (((continuous_sub_left 1).tendsto' 1 0 (sub_self 1)).rpow_const_nhds_zero hα).mono_left
      nhdsWithin_le_nhds
  have hzero : Tendsto (fun s ↦ pgf id ν s - s) (𝓝[<] 1) (𝓝 0) := by
    refine (by simpa using hν.mul hpow : Tendsto _ _ (𝓝 (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (sub_pos.2 hs) α).ne'
  have hone : Tendsto (pgf id ν) (𝓝[<] 1) (𝓝 1) := by
    simpa using hzero.add (tendsto_id.mono_left nhdsWithin_le_nhds)
  -- The lower integrals of `s ^ k` tend to the total mass.
  have hmass : Tendsto (fun s : ℝ ↦ ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂ν) (𝓝[<] 1)
      (𝓝 (∫⁻ _, 1 ∂ν)) := by
    refine tendsto_lintegral_countable_of_eventually_le ?_ fun k ↦ ?_
    · filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with s hs k
      exact ENNReal.ofReal_le_one.2 (pow_le_one₀ hs.1 hs.2.le)
    · simpa using (ENNReal.tendsto_ofReal ((continuous_pow k).tendsto (1 : ℝ))).mono_left
        nhdsWithin_le_nhds
  rw [lintegral_one] at hmass
  refine ⟨tendsto_nhds_unique hmass ?_⟩
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.tendsto_ofReal hone).congr' ?_
  -- Where the generating function is not zero, `s ^ k` is integrable.
  filter_upwards [hone.eventually_ne one_ne_zero, Ico_mem_nhdsLT (zero_lt_one' ℝ)] with s hne hs
  rw [pgf_def] at hne ⊢
  exact ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero hne)
    (.of_forall fun k ↦ pow_nonneg hs.1 k)

/-- A measure on `ℕ` whose generating function is `s + c (1 - s) ^ α + o((1 - s) ^ α)` as `s ↑ 1`,
with `α > 1`, has mean one. -/
theorem offspringMean_eq_one_of_tendsto_pgf_sub_div_rpow (hα : 1 < α)
    (hν : Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 c)) :
    ν.offspringMean = 1 := by
  have := isProbabilityMeasure_of_tendsto_pgf_sub_div_rpow (zero_lt_one.trans hα) hν
  have hpow : Tendsto (fun s : ℝ ↦ (1 - s) ^ (α - 1)) (𝓝[<] 1) (𝓝 0) :=
    (((continuous_sub_left 1).tendsto' 1 0 (sub_self 1)).rpow_const_nhds_zero
      (sub_pos.2 hα)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s ↦ ENNReal.ofReal ((pgf id ν 1 - pgf id ν s) / (1 - s))) (𝓝[<] 1)
      (𝓝 1) := by
    have h := ENNReal.tendsto_ofReal ((hν.mul hpow).const_sub 1)
    rw [mul_zero, sub_zero, ENNReal.ofReal_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < 1 - s := sub_pos.2 hs
    congr 1
    rw [Real.rpow_sub_one hs'.ne', pgf_one, probReal_univ]
    have := (Real.rpow_pos_of_pos hs' α).ne'
    field_simp
    ring
  rw [Measure.offspringMean_def]
  exact tendsto_nhds_unique (tendsto_ofReal_pgf_secant_nhdsLT_one ν) hlim

/-- If the generating function of a measure on `ℕ` is `s + c (1 - s) ^ α + o((1 - s) ^ α)` as
`s ↑ 1`, with `α > 1`, then `c ≥ 0`, since a generating function of mean one lies above the
identity. -/
theorem nonneg_of_tendsto_pgf_sub_div_rpow (hα : 1 < α)
    (hν : Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 c)) : 0 ≤ c := by
  have := isProbabilityMeasure_of_tendsto_pgf_sub_div_rpow (zero_lt_one.trans hα) hν
  refine ge_of_tendsto hν ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with s hs
  exact div_nonneg (sub_nonneg.2 (self_le_pgf_of_offspringMean_eq_one
    (offspringMean_eq_one_of_tendsto_pgf_sub_div_rpow hα hν) ⟨hs.1.le, hs.2.le⟩))
    (Real.rpow_nonneg (sub_nonneg.2 hs.2.le) _)

/-- A measure on `ℕ` whose generating function is `s + c (1 - s) ^ α + o((1 - s) ^ α)` as `s ↑ 1`,
with `1 < α < 2` and `c ≠ 0`, has infinite variance. -/
theorem evariance_eq_top_of_tendsto_pgf_sub_div_rpow (hα : α ∈ Ioo 1 2) (hc : c ≠ 0)
    (hν : Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 c)) :
    eVar[(fun k : ℕ ↦ (k : ℝ)); ν] = ∞ := by
  have := isProbabilityMeasure_of_tendsto_pgf_sub_div_rpow (zero_lt_one.trans hα.1) hν
  have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    simp only [Tendsto, Filter.map_subLeft_nhdsLT, sub_self, le_refl]
  have hlim : Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ 2) (𝓝[<] 1) atTop := by
    have hpow := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.2 hα.2)).comp hsub
    have hc' : 0 < c := (nonneg_of_tendsto_pgf_sub_div_rpow hα.1 hν).lt_of_ne' hc
    refine (hν.pos_mul_atTop hc' hpow).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < 1 - s := sub_pos.2 hs
    rw [Function.comp_apply, Real.rpow_sub hs', Real.rpow_two]
    have := (Real.rpow_pos_of_pos hs' α).ne'
    field_simp
  have h := tendsto_nhds_unique (tendsto_ofReal_pgf_quadratic_of_offspringMean_eq_one
    (offspringMean_eq_one_of_tendsto_pgf_sub_div_rpow hα.1 hν)) (ENNReal.tendsto_ofReal_nhds_top.2
      hlim)
  simpa [ENNReal.div_eq_top_iff] using h

end PowerExpansion

end TauCeti.Probability
