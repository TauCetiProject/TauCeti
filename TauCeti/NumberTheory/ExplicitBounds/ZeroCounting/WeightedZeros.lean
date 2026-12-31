/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Data.RiemannZeta
public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
public import TauCeti.MeasureTheory.Measure.Stieltjes.WeightedSum
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Formula

/-!
# Lehman's estimate for weighted sums over zeta zeros

The sum of a continuous nonnegative nonincreasing weight over the positive ordinates of the
nontrivial zeros of the Riemann zeta function, counted with multiplicity and with half weights
at the endpoints, is approximated by the integral of the weight against the logarithmic density
of the zeros. The error is explicit in terms of a bound for the error in the Riemann–von
Mangoldt formula. Such estimates convert information about the zero count into estimates for
sums over zeros.

## References

* R. S. Lehman, *On the distribution of zeros of the Riemann zeta-function*,
  Proc. London Math. Soc. (3) 20 (1970), 303–320.
* R. P. Brent, D. J. Platt and T. S. Trudgian, *Accurate estimation of sums over zeros of the
  Riemann zeta-function*, Math. Comp. 90 (2021), Lemma 1.
-/

public section

open MeasureTheory Set Filter
open scoped Real

namespace TauCeti.LFunctions

/-- The zeta zero count at a height at most T is the sum of the multiplicities of the positive
ordinates at most that height among the zeros in the window of height T. -/
theorem zeroCountingFunction_riemannZetaData_eq_sum {T t : ℝ} (ht : t ≤ T) :
    (riemannZetaData.zeroCountingFunction t : ℝ) =
      ∑ ρ ∈ zetaZerosWithinHeight T,
        if 0 < ρ.im ∧ ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0 := by
  classical
  have hnat : riemannZetaData.zeroCountingFunction t =
      ∑ ρ ∈ (zetaZerosWithinHeight T).filter (fun ρ ↦ 0 < ρ.im ∧ ρ.im ≤ t),
        zetaZeroMult ρ := by
    rw [AnalyticLFunctionData.zeroCountingFunction_def, zeroCount_def, riemannZetaData_completed]
    simp_rw [← zetaZeroMult_def]
    refine finsum_mem_eq_sum_of_subset _ ?_ ?_
    · intro ρ hρ
      have hz : zetaZeroMult ρ ≠ 0 := hρ.2
      have hmem : ρ.re ∈ Icc (0 : ℝ) 1 ∧ ρ.im ∈ Ioc 0 t := hρ.1
      simp only [Finset.coe_filter, mem_ofPred_eq, mem_zetaZerosWithinHeight]
      exact ⟨⟨hz, abs_le.mpr ⟨by linarith [hmem.2.1, hmem.2.2], hmem.2.2.trans ht⟩⟩,
        hmem.2.1, hmem.2.2⟩
    · intro ρ hρ
      simp only [Finset.coe_filter, mem_ofPred_eq, mem_zetaZerosWithinHeight] at hρ
      have hr := re_mem_Ioo_of_zetaZeroMult_ne_zero hρ.1.1
      exact ⟨⟨hr.1.le, hr.2.le⟩, hρ.2.1, hρ.2.2⟩
  rw [hnat, Nat.cast_sum, Finset.sum_filter]

private lemma hasDerivAt_mainTerm {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t / (2 * π) * Real.log (t / (2 * π * Real.exp 1)) + 7 / 8)
      (1 / (2 * π) * Real.log (x / (2 * π))) x := by
  have hden : 0 < 2 * π * Real.exp 1 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ t / (2 * π)) (1 / (2 * π)) x :=
    (hasDerivAt_id x).div_const _
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t / (2 * π * Real.exp 1)))
      (1 / x) x := by
    have h := ((hasDerivAt_id x).div_const (2 * π * Real.exp 1)).log
      (div_ne_zero hx.ne' hden.ne')
    refine h.congr_deriv ?_
    dsimp
    field_simp
  convert (h1.mul h2).add_const (7 / 8) using 1
  have he : Real.log (x / (2 * π * Real.exp 1)) = Real.log (x / (2 * π)) - 1 := by
    rw [← div_div, Real.log_div (div_ne_zero hx.ne' (by positivity)) (Real.exp_ne_zero _),
      Real.log_exp]
  rw [he]
  field_simp
  ring

/-- **Lehman's lemma.** Suppose the number of zeta zeros of positive ordinate at most t differs
from (t / 2π) log (t / 2πe) + 7/8 by at most A log t, starting strictly below T₁.
For a continuous nonnegative nonincreasing weight φ on [T₁, T₂], the weighted sum over the
zeros, with weight one half at either endpoint, is the integral of φ against the logarithmic
density, with an explicit error. The zeros are counted with multiplicity. -/
theorem abs_sum_zetaZeros_sub_integral_le {A T₀ T₁ T₂ : ℝ}
    (hT₁ : 1 < T₁) (hT : T₁ ≤ T₂) (hT₀ : T₀ < T₁)
    (hbound : ∀ t, T₀ ≤ t → t ≤ T₂ →
      |(riemannZetaData.zeroCountingFunction t : ℝ) -
        t / (2 * π) * Real.log (t / (2 * π * Real.exp 1)) - 7 / 8| ≤ A * Real.log t)
    {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Icc T₁ T₂))
    (hφ0 : ∀ x ∈ Icc T₁ T₂, 0 ≤ φ x) (hφa : AntitoneOn φ (Icc T₁ T₂)) :
    |(∑ ρ ∈ (zetaZerosWithinHeight T₂).filter (fun ρ ↦ T₁ ≤ ρ.im),
        (zetaZeroMult ρ : ℝ) *
          (if ρ.im = T₁ ∨ ρ.im = T₂ then 1 / 2 else 1) * φ ρ.im) -
      1 / (2 * π) * ∫ t in T₁..T₂, φ t * Real.log (t / (2 * π))| ≤
      A * (2 * φ T₁ * Real.log T₁ + ∫ t in T₁..T₂, φ t / t) := by
  classical
  let s := (zetaZerosWithinHeight T₂).filter (fun ρ ↦ 0 < ρ.im)
  have hpos (x : ℝ) (hx : x ∈ Icc T₁ T₂) : 0 < x := by linarith [hx.1]
  have hg : ContinuousOn (fun x : ℝ ↦ 1 / (2 * π) * Real.log (x / (2 * π))) (Icc T₁ T₂) := by
    apply continuousOn_const.mul
    apply ContinuousOn.log (continuousOn_id.div_const _)
    intro x hx
    exact div_ne_zero (hpos x hx).ne' (by positivity)
  have h := abs_sum_weighted_sub_integral_le_of_antitoneOn s
    (fun ρ ↦ (zetaZeroMult ρ : ℝ)) Complex.im hT₁ hT hT₀ hφc hφa hφ0
    (G := fun t : ℝ ↦ t / (2 * π) * Real.log (t / (2 * π * Real.exp 1)) + 7 / 8)
    (fun x hx ↦ hasDerivAt_mainTerm (hpos x hx)) hg (fun t ht ht2 ↦ by
      have hc := zeroCountingFunction_riemannZetaData_eq_sum (T := T₂) ht2
      have hs : (∑ ρ ∈ s, if ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0) =
          (riemannZetaData.zeroCountingFunction t : ℝ) := by
        rw [hc]
        simp only [s, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        split_ifs <;> simp_all
      rw [hs]
      convert hbound t ht ht2 using 2
      ring)
  have hsum :
      (∑ ρ ∈ s, if ρ.im ∈ Icc T₁ T₂ then
        (zetaZeroMult ρ : ℝ) *
          (if ρ.im = T₁ ∨ ρ.im = T₂ then 1 / 2 else 1) * φ ρ.im else 0) =
      ∑ ρ ∈ (zetaZerosWithinHeight T₂).filter (fun ρ ↦ T₁ ≤ ρ.im),
        (zetaZeroMult ρ : ℝ) *
          (if ρ.im = T₁ ∨ ρ.im = T₂ then 1 / 2 else 1) * φ ρ.im := by
    simp only [s, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hle : ρ.im ≤ T₂ := (abs_le.mp (mem_zetaZerosWithinHeight.mp hρ).2).2
    simp only [mem_Icc]
    split_ifs <;> grind
  rw [hsum] at h
  have hint : (∫ t in T₁..T₂, φ t * (1 / (2 * π) * Real.log (t / (2 * π)))) =
      1 / (2 * π) * ∫ t in T₁..T₂, φ t * Real.log (t / (2 * π)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    ring
  rwa [hint] at h

/-- The Riemann--von Mangoldt formula supplies a constant for which Lehman's estimate holds
uniformly for every continuous nonnegative nonincreasing weight starting above height 2. -/
theorem exists_abs_sum_zetaZeros_sub_integral_le :
    ∃ A : ℝ, ∀ T₁ T₂ : ℝ, 2 < T₁ → T₁ ≤ T₂ →
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc T₁ T₂) → (∀ x ∈ Icc T₁ T₂, 0 ≤ φ x) →
        AntitoneOn φ (Icc T₁ T₂) →
        |(∑ ρ ∈ (zetaZerosWithinHeight T₂).filter (fun ρ ↦ T₁ ≤ ρ.im),
            (zetaZeroMult ρ : ℝ) *
              (if ρ.im = T₁ ∨ ρ.im = T₂ then 1 / 2 else 1) * φ ρ.im) -
          1 / (2 * π) * ∫ t in T₁..T₂, φ t * Real.log (t / (2 * π))| ≤
          A * (2 * φ T₁ * Real.log T₁ + ∫ t in T₁..T₂, φ t / t) := by
  obtain ⟨C, hC⟩ := riemannVonMangoldt
  refine ⟨C + (7 / 8) / Real.log 2, fun T₁ T₂ h1 h2 φ hc h0 ha ↦ ?_⟩
  apply abs_sum_zetaZeros_sub_integral_le (T₀ := 2) (by linarith) h2 h1 _ hc h0 ha
  intro t ht _
  have htlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfrac : (7 / 8 : ℝ) ≤ (7 / 8) / Real.log 2 * Real.log t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    nlinarith
  have h := abs_sub
    ((riemannZetaData.zeroCountingFunction t : ℝ) -
      t / (2 * π) * Real.log (t / (2 * π * Real.exp 1))) (7 / 8)
  have habs : |(7 / 8 : ℝ)| = 7 / 8 := by norm_num
  rw [habs] at h
  have := hC t ht
  rw [add_mul]
  linarith

end TauCeti.LFunctions

