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
import TauCeti.NumberTheory.LFunctions.Zeros.Counting.RiemannZeta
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

* R. S. Lehman, *On the difference π(x) − li(x)*, Acta Arith. 11 (1966), 397–410, Lemma 1,
  doi:10.4064/aa-11-4-397-410.
* R. P. Brent, D. J. Platt and T. S. Trudgian, *Accurate estimation of sums over zeros of the
  Riemann zeta-function*, Math. Comp. 90 (2021), Lemma 1.
-/

public section

open MeasureTheory Set Filter
open scoped Real

namespace TauCeti.LFunctions

private lemma sum_zetaZerosWithinHeight_filter_ite_eq {T₁ T₂ : ℝ} (hT₁ : 0 < T₁)
    (φ : ℝ → ℝ) :
    (∑ ρ ∈ (zetaZerosWithinHeight T₂).filter (fun ρ ↦ 0 < ρ.im),
      if ρ.im ∈ Icc T₁ T₂ then
        (zetaZeroMult ρ : ℝ) *
          (if ρ.im = T₁ ∨ ρ.im = T₂ then 1 / 2 else 1) * φ ρ.im else 0) =
      ∑ ρ ∈ (zetaZerosWithinHeight T₂).filter (fun ρ ↦ T₁ ≤ ρ.im),
        (zetaZeroMult ρ : ℝ) *
          (if ρ.im = T₁ ∨ ρ.im = T₂ then 1 / 2 else 1) * φ ρ.im := by
  classical
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hle : ρ.im ≤ T₂ := (abs_le.mp (mem_zetaZerosWithinHeight.mp hρ).2).2
  simp only [mem_Icc]
  split_ifs <;> grind

private lemma integral_mul_log_identities {A a b : ℝ} (φ : ℝ → ℝ) :
    ((∫ t in a..b, φ t * (1 / (2 * π) * Real.log (t / (2 * π)))) =
      1 / (2 * π) * ∫ t in a..b, φ t * Real.log (t / (2 * π))) ∧
    (2 * φ a * (A * Real.log a) + ∫ t in a..b, φ t * (A * t⁻¹) =
      A * (2 * φ a * Real.log a + ∫ t in a..b, φ t / t)) := by
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    ring
  · have : (∫ t in a..b, φ t * (A * t⁻¹)) = A * ∫ t in a..b, φ t / t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      ring
    rw [this]
    ring

/-- **Lehman's lemma.** Suppose the number of zeta zeros of positive ordinate at most t differs
from (t / 2π) log (t / 2πe) + 7/8 by at most A log t, starting strictly below T₁.
For a continuous nonnegative nonincreasing weight φ on [T₁, T₂], the weighted sum over the
zeros, with weight one half at either endpoint, is the integral of φ against the logarithmic
density, with an explicit error. The zeros are counted with multiplicity.
See Lehman (1966), Lemma 1, and Brent–Platt–Trudgian (2021), Lemma 1,
for a general bound A log t. -/
theorem abs_sum_zetaZerosWithinHeight_sub_integral_le {A T₀ T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (hT₀ : T₀ < T₁)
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
  have hE (x : ℝ) (hx : x ∈ Icc T₁ T₂) :
      HasDerivAt (fun t : ℝ ↦ A * Real.log t) (A * x⁻¹) x :=
    (Real.hasDerivAt_log (hpos x hx).ne').const_mul A
  have he : ContinuousOn (fun x : ℝ ↦ A * x⁻¹) (Icc T₁ T₂) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun x hx ↦ (hpos x hx).ne')
  have h := abs_sum_weighted_sub_integral_le_of_antitoneOn s
    (fun ρ ↦ (zetaZeroMult ρ : ℝ)) Complex.im hT hT₀ hφc hφa hφ0
    (G := fun t : ℝ ↦ t / (2 * π) * Real.log (t / (2 * π * Real.exp 1)) + 7 / 8)
    (fun x hx ↦ hasDerivAt_div_mul_log_div_add (hpos x hx).ne')
    ((by simpa [uIcc_of_le hT] using hg :
      ContinuousOn _ (uIcc T₁ T₂)).intervalIntegrable)
    (E := fun t : ℝ ↦ A * Real.log t) hE
    ((by simpa [uIcc_of_le hT] using he :
      ContinuousOn _ (uIcc T₁ T₂)).intervalIntegrable)
    (fun t ht ht2 ↦ by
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
  rw [sum_zetaZerosWithinHeight_filter_ite_eq hT₁ φ] at h
  obtain ⟨hint, hEI⟩ := integral_mul_log_identities (A := A) (a := T₁) (b := T₂) φ
  rw [hint] at h
  exact h.trans_eq hEI

/-- The Riemann--von Mangoldt formula supplies a constant for which Lehman's estimate holds
uniformly for every continuous nonnegative nonincreasing weight starting above height 2. -/
theorem exists_abs_sum_zetaZerosWithinHeight_sub_integral_le :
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
  apply abs_sum_zetaZerosWithinHeight_sub_integral_le (T₀ := 2) (by linarith) h2 h1 _ hc h0 ha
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

