/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.PaleyZygmund
public import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Moment bounds from small tail probabilities

A doubled-moment comparison turns a bound on one strict tail into an upper bound on the
smaller moment. The estimate applies to arbitrary random vectors, including moments below
one, without independence or symmetry assumptions. It is useful for converting convergence
in probability into convergence in moments when a uniform moment comparison is available.

The denominator is `(1 - K ^ q * √η) ^ (1 / q)` when the `2q`-moment norm is at most
`K` times the `q`-moment norm and the probability of exceeding `d` is at most `η`.
The scalar first-moment estimate is also recorded separately.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Corollary 6.2.9. The printed statement uses `K * √η` with the condition `η < 1 / K²`.
  The corrected dependence used here is `K ^ q * √η`, with `K ^ q * √η < 1`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.MemLp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A nonnegative variable with second-moment norm at most `K` times its mean has mean at
most `d / (1 - K * √η)` if its strict tail above `d` has measure at most `η`.
The measure may have any total mass at most one. -/
theorem integral_le_div_of_small_tail {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hμ : μ Set.univ ≤ 1) {K d η : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hKK : lpNorm f 2 μ ≤ K * ∫ ω, f ω ∂μ)
    (htail : μ.real {ω | d < f ω} ≤ η) (hsmall : K * Real.sqrt η < 1) :
    (∫ ω, f ω ∂μ) ≤ d / (1 - K * Real.sqrt η) := by
  set m := ∫ ω, f ω ∂μ
  have hm : 0 ≤ m := integral_nonneg_of_ae hf0
  have hη : 0 ≤ η := measureReal_nonneg.trans htail
  have hden : 0 < 1 - K * Real.sqrt η := sub_pos.mpr hsmall
  apply (le_div_iff₀ hden).2
  by_cases hmd : m ≤ d
  · nlinarith [mul_nonneg hK (Real.sqrt_nonneg η)]
  have hdm : d < m := lt_of_not_ge hmd
  have hmpos : 0 < m := hd.trans_lt hdm
  have hpz := TauCeti.one_sub_sq_mul_sq_integral_le_integral_sq_mul_measureReal_lt
    hf0 hf hμ (div_nonneg hd hm) ((div_le_one hmpos).2 hdm.le)
  have hevent : d / m * m = d := div_mul_cancel₀ d hmpos.ne'
  have hgap : (1 - d / m) ^ 2 * m ^ 2 = (m - d) ^ 2 := by
    field_simp
  rw [hevent, hgap] at hpz
  have hsecond : ∫ ω, f ω ^ 2 ∂μ = lpNorm f 2 μ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (lpNorm_natCast_pow_eq_integral_norm_pow hf.aestronglyMeasurable (by decide : 2 ≠ 0)).symm
  have hsquare : (m - d) ^ 2 ≤ (K * m * Real.sqrt η) ^ 2 := by
    calc
      _ ≤ (∫ ω, f ω ^ 2 ∂μ) * μ.real {ω | d < f ω} := hpz
      _ ≤ (K * m) ^ 2 * η := by
        rw [hsecond]
        exact mul_le_mul (pow_le_pow_left₀ lpNorm_nonneg hKK 2) htail
          measureReal_nonneg (sq_nonneg _)
      _ = _ := by simp only [mul_pow, Real.sq_sqrt hη]
  have hlinear := (sq_le_sq₀ (sub_nonneg.mpr hdm.le) (by positivity)).1 hsquare
  nlinarith

/-- A strict tail bound and a comparison of the `2q`- and `q`-moment norms bound the
`q`-moment norm explicitly. This includes `0 < q < 1` and a zero threshold, and holds
for every measure of total mass at most one. -/
theorem lpNorm_le_div_of_small_tail {E : Type*} [NormedAddCommGroup E]
    {Z : Ω → E} {q K d η : ℝ} (hZ : MemLp Z (ENNReal.ofReal (2 * q)) μ)
    (hμ : μ Set.univ ≤ 1) (hq : 0 < q) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hKK : lpNorm Z (ENNReal.ofReal (2 * q)) μ ≤ K * lpNorm Z (ENNReal.ofReal q) μ)
    (htail : μ.real {ω | d < ‖Z ω‖} ≤ η) (hsmall : K ^ q * Real.sqrt η < 1) :
    lpNorm Z (ENNReal.ofReal q) μ ≤ d / (1 - K ^ q * Real.sqrt η) ^ (1 / q) := by
  let F : Ω → ℝ := fun ω ↦ ‖Z ω‖ ^ q
  have hF : MemLp F 2 μ := by
    have h := hZ.norm_rpow_div (q := ENNReal.ofReal q) (Or.inr (by positivity)) (by simp)
    simpa [ENNReal.toReal_ofReal hq.le, ENNReal.ofReal_mul, ENNReal.mul_div_cancel_right,
      (ENNReal.ofReal_pos.mpr hq).ne', ENNReal.ofReal_ne_top] using h
  have hnorm (p : ℝ≥0∞) : lpNorm F p μ = lpNorm Z (p * ENNReal.ofReal q) μ ^ q := by
    simp only [← toReal_eLpNorm, F, eLpNorm_norm_rpow Z hZ.aestronglyMeasurable hq,
      ENNReal.toReal_rpow]
  have hmean : (∫ ω, F ω ∂μ) = lpNorm Z (ENNReal.ofReal q) μ ^ q := by
    have hnorm_one : lpNorm F 1 μ = lpNorm Z (ENNReal.ofReal q) μ ^ q := by
      simpa only [one_mul] using hnorm 1
    rw [← hnorm_one, lpNorm_one_eq_integral_norm hF.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with ω using (Real.norm_of_nonneg (by positivity : 0 ≤ F ω)).symm
  have hcompare : lpNorm F 2 μ ≤ K ^ q * ∫ ω, F ω ∂μ := by
    rw [hnorm, hmean, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    simpa only [Real.mul_rpow hK lpNorm_nonneg] using
      Real.rpow_le_rpow lpNorm_nonneg hKK hq.le
  have hevent : {ω | d ^ q < F ω} = {ω | d < ‖Z ω‖} := by
    ext ω
    exact Real.rpow_lt_rpow_iff hd (norm_nonneg _) hq
  have hbound := hF.integral_le_div_of_small_tail (.of_forall fun _ ↦ by positivity)
    hμ (Real.rpow_nonneg hK q) (Real.rpow_nonneg hd q) hcompare (hevent ▸ htail) hsmall
  rw [hmean] at hbound
  have hden : 0 < 1 - K ^ q * Real.sqrt η := sub_pos.mpr hsmall
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg lpNorm_nonneg q) hbound (inv_nonneg.mpr hq.le)
  simpa only [Real.div_rpow (Real.rpow_nonneg hd q) hden.le,
    Real.rpow_rpow_inv lpNorm_nonneg hq.ne', Real.rpow_rpow_inv hd hq.ne', one_div] using hroot

end MeasureTheory.MemLp
