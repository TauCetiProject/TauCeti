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

/-!
# The critical Galton–Watson generating function

For an offspring law of mean one, the reciprocal defect of its generating function
converges at one from the left to half the extended variance. This includes infinite
variance and the point mass at one.

The comparison of the factorial moment with the extended variance adapts the algebra in
[Axiom Math's variance formula][variance]. The reciprocal defect is the input for the
survival-probability telescoping argument in the [critical branching roadmap][roadmap].

[variance]: https://github.com/AxiomMath/BSDTamagawa/blob/5cdbc198a58eea13830614854ab60b7579f78112/BSDTamagawa/Analysis/PGFVariance.lean#L62-L103
[roadmap]: https://github.com/TauCetiProject/TauCetiRoadmap/blob/50c2071497bc5cacb7c547eb50a910c601594f05/TauCetiRoadmap/KestenStigumAndCriticalBranching/README.md#L353-L360
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace TauCeti.Probability

private theorem integral_natCast_eq_one_of_offspringMean_eq_one {ν : Measure ℕ}
    (h : ν.offspringMean = 1) : ∫ k : ℕ, (k : ℝ) ∂ν = 1 := by
  have hi := (Measure.offspringMean_lt_top_iff (ν := ν)).mp (h ▸ ENNReal.one_lt_top)
  have heq := (Measure.offspringMean_eq_ofReal_integral hi).symm.trans h
  have := congrArg ENNReal.toReal heq
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun k ↦ Nat.cast_nonneg k),
    ENNReal.toReal_one] at this

/-- For a mean-one law the extended variance equals the extended second factorial moment. -/
theorem evariance_eq_lintegral_second_factorial_of_offspringMean_eq_one {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hmean : ν.offspringMean = 1) :
    eVar[(fun k : ℕ ↦ (k : ℝ)); ν] = ∫⁻ k, ENNReal.ofReal ((k : ℝ) * (k - 1)) ∂ν := by
  rw [evariance_eq_lintegral_ofReal, integral_natCast_eq_one_of_offspringMean_eq_one hmean]
  have he (k : ℕ) : ENNReal.ofReal ((k : ℝ) * (k - 1)) + 1 =
      ENNReal.ofReal (((k : ℝ) - 1) ^ 2) + (k : ℝ≥0∞) := by
    have hnonneg : 0 ≤ (k : ℝ) * (k - 1) := by
      cases k with
      | zero => simp
      | succ k => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hnonneg zero_le_one,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (sq_nonneg _) (Nat.cast_nonneg _)]
    congr 1
    ring
  have h := congrArg (fun f : ℕ → ℝ≥0∞ ↦ ∫⁻ k, f k ∂ν) (funext he)
  rw [lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one,
    lintegral_add_left (by fun_prop), ← Measure.offspringMean_def, hmean] at h
  exact ((ENNReal.add_left_inj (by simp : (1 : ℝ≥0∞) ≠ ∞)).mp h).symm

/-- At criticality the generating function lies above the identity on `[-1, 1]`. -/
theorem self_le_critical_pgf {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean = 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    s ≤ pgf id ν s := by
  have hm := integral_natCast_eq_one_of_offspringMean_eq_one hmean
  have hk := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  simpa only [hm, pgf_one, probReal_univ, one_mul, add_sub_cancel] using pgf_tangent_one_le hk hs

/-- A nonzero offspring mean makes the PGF strictly below one on `(-1, 1)`. -/
theorem pgf_lt_one_of_offspringMean_ne_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hm : ν.offspringMean ≠ 0) {s : ℝ} (hs : |s| < 1) :
    pgf id ν s < 1 := by
  have hint : Integrable (fun k : ℕ ↦ s ^ k) ν :=
    integrable_pow_of_abs_le_one (μ := ν) (X := id) aemeasurable_id hs.le
  have hmass : 0 < ν {k | k ≠ 0} := by
    by_contra! h
    have hae := measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp h)
    have heq : ∀ᵐ k : ℕ ∂ν, (k : ℝ≥0∞) = 0 := hae.mono fun k hk ↦ by simpa using hk
    apply hm
    rw [Measure.offspringMean_def, lintegral_congr_ae heq, lintegral_zero]
  have hn : 0 ≤ (fun k : ℕ ↦ 1 - s ^ k) := fun k ↦
    sub_nonneg.mpr ((le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs.le))
  have hint' : Integrable (fun k : ℕ ↦ 1 - s ^ k) ν := (integrable_const 1).sub hint
  have hsubset : {k : ℕ | k ≠ 0} ⊆ Function.support (fun k : ℕ ↦ 1 - s ^ k) := by
    intro k hk
    exact (sub_pos.mpr ((le_abs_self _).trans_lt (by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) hs hk))).ne'
  have h := (integral_pos_iff_support_of_nonneg hn hint').mpr
    (hmass.trans_le (measure_mono hsubset))
  rw [integral_sub (integrable_const 1) hint, ← pgf_def, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at h
  exact sub_pos.mp h

/-- The reciprocal defect of a critical PGF is nonnegative on `(-1, 1]`. -/
theorem critical_pgf_reciprocal_defect_nonneg {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean = 1) {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 1) :
    0 ≤ (1 - pgf id ν s)⁻¹ - (1 - s)⁻¹ := by
  rcases hs.2.lt_or_eq with hs' | rfl
  · have hpos := pgf_lt_one_of_offspringMean_ne_zero (hmean.trans_ne one_ne_zero)
      (abs_lt.mpr ⟨hs.1, hs'⟩)
    rw [sub_nonneg]
    exact inv_anti₀ (sub_pos.mpr hpos)
      (sub_le_sub_left (self_le_critical_pgf hmean ⟨hs.1.le, hs.2⟩) 1)
  · simp only [pgf_one, probReal_univ, sub_self, le_refl]

/-- For a mean-one offspring law, the second-order PGF remainder divided by `(1 - s)²`
converges from the left to half its extended variance. -/
theorem tendsto_ofReal_critical_pgf_quadratic {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean = 1) :
    Tendsto (fun s ↦ ENNReal.ofReal ((pgf id ν s - s) / (1 - s) ^ 2)) (𝓝[<] 1)
      (𝓝 (eVar[(fun k : ℕ ↦ (k : ℝ)); ν] / 2)) := by
  have hm := integral_natCast_eq_one_of_offspringMean_eq_one hmean
  have hk := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have he (s : ℝ) : pgf id ν s - 1 + (1 - s) = pgf id ν s - s := by ring
  simpa only [hm, pgf_one, probReal_univ, one_mul, he,
    evariance_eq_lintegral_second_factorial_of_offspringMean_eq_one hmean] using
    tendsto_ofReal_pgf_quadratic_nhdsLT_one hk

/-- For a mean-one offspring law, the reciprocal defect of its generating function tends to half
the extended variance as its argument approaches one from the left. This includes infinite
variance and the point mass at one, whose defect and variance are both zero. -/
theorem tendsto_critical_pgf_reciprocal_defect {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean = 1) :
    Tendsto (fun s ↦ ENNReal.ofReal ((1 - pgf id ν s)⁻¹ - (1 - s)⁻¹)) (𝓝[<] 1)
      (𝓝 (eVar[(fun k : ℕ ↦ (k : ℝ)); ν] / 2)) := by
  have hsec := tendsto_ofReal_pgf_secant_nhdsLT_one ν
  rw [pgf_one, probReal_univ, ← Measure.offspringMean_def, hmean] at hsec
  have hdiv := ENNReal.Tendsto.div (tendsto_ofReal_critical_pgf_quadratic hmean)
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

/-- With finite extended variance, the real-valued reciprocal defect tends to half the variance. -/
theorem tendsto_critical_pgf_reciprocal_defect_real {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean = 1) (hvar : eVar[(fun k : ℕ ↦ (k : ℝ)); ν] ≠ ∞) :
    Tendsto (fun s ↦ (1 - pgf id ν s)⁻¹ - (1 - s)⁻¹) (𝓝[<] 1)
      (𝓝 (Var[(fun k : ℕ ↦ (k : ℝ)); ν] / 2)) := by
  have hd : eVar[(fun k : ℕ ↦ (k : ℝ)); ν] / 2 ≠ ∞ :=
    ENNReal.div_ne_top hvar (by norm_num)
  have ht := (ENNReal.tendsto_toReal hd).comp (tendsto_critical_pgf_reciprocal_defect hmean)
  rw [ENNReal.toReal_div, ENNReal.toReal_ofNat] at ht
  refine ht.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  exact ENNReal.toReal_ofReal
    (critical_pgf_reciprocal_defect_nonneg hmean ⟨by linarith [hs.1], hs.2.le⟩)

/-- With infinite extended variance, the real-valued reciprocal defect diverges to infinity. -/
theorem tendsto_critical_pgf_reciprocal_defect_atTop {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean = 1) (hvar : eVar[(fun k : ℕ ↦ (k : ℝ)); ν] = ∞) :
    Tendsto (fun s ↦ (1 - pgf id ν s)⁻¹ - (1 - s)⁻¹) (𝓝[<] 1) atTop := by
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  simpa only [hvar, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)] using
    tendsto_critical_pgf_reciprocal_defect hmean

end TauCeti.Probability
