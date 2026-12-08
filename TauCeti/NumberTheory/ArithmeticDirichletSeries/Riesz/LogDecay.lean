/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.SummatoryTail
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.AbelSummation
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Tail

/-!
# Logarithmic decay of the first Riesz remainder

A summatory error of order `t / (log t)^p` with `p > 1` is absolutely integrable against
`t⁻²`, including at the lower endpoint `1`. Its tail integral controls the rate of
convergence of the centered normalized first Riesz sum.

The signed-prime application is `New.eventually_abs_primeRemainder_le` in L. Sernau's
`grh-lean`, `grh/src/New/Reduction/Zeros/PrimeNumberTheorem.lean` (revision `72fead1`).
Here the rate is transferred by partial summation, rather than by a Tauberian theorem.
-/

public section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti

private theorem exists_norm_le_mul_log_rpow {E : Type*} [Norm E] {f : ℝ → E} {p : ℝ}
    (h : f =O[atTop] fun t ↦ t / log t ^ p) :
    ∃ C U : ℝ, 1 < U ∧ ∀ t ∈ Ioi U, ‖f t‖ ≤ C * t * log t ^ (-(p - 1) - 1) := by
  obtain ⟨C, -, hC⟩ := h.exists_nonneg
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hC.bound.and (eventually_gt_atTop (1 : ℝ)))
  refine ⟨C, U, (hU U le_rfl).2, fun t ht ↦ ?_⟩
  obtain ⟨hbound, ht₁⟩ := hU t ht.le
  have hlog := log_pos ht₁
  rw [Real.norm_of_nonneg (div_nonneg (zero_lt_one.trans ht₁).le (rpow_nonneg hlog.le _))]
    at hbound
  rw [show -(p - 1) - 1 = -p by ring, rpow_neg hlog.le]
  simpa only [div_eq_mul_inv, mul_assoc] using hbound

private theorem inv_sq_smul_complex_eq_div (t : ℝ) (z : ℂ) :
    (t ^ 2)⁻¹ • z = z / (t : ℂ) ^ 2 := by
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← div_eq_inv_mul]

/-- A logarithmic saving of exponent `p > 1` makes the summatory error against
`dt/t²` absolutely integrable on `(1, ∞)`. -/
theorem integrableOn_summatoryError_div_sq_of_isBigO {a : ℕ → ℂ} {A : ℂ} {p : ℝ}
    (hp : 1 < p)
    (hE : (fun t : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) =O[atTop]
      fun t ↦ t / log t ^ p) :
    IntegrableOn (fun t : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) / (t : ℂ) ^ 2)
      (Ioi 1) := by
  obtain ⟨C, U, hU, hbound⟩ := exists_norm_le_mul_log_rpow hE
  have hsum : Measurable (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) :=
    (measurable_of_countable (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, a n)).comp Nat.measurable_floor
  have hm : Measurable (fun t : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) :=
    hsum.sub (Complex.continuous_ofReal.const_mul A).measurable
  have htail := integrableOn_Ioi_inv_sq_smul_of_log_rpow hU (sub_pos.mpr hp)
    hm.aestronglyMeasurable hbound
  simp_rw [inv_sq_smul_complex_eq_div] at htail
  have hF : ContinuousOn (fun t : ℝ ↦ ((t : ℂ) ^ 2)⁻¹) (Icc 1 U) :=
    (Complex.continuous_ofReal.pow 2).continuousOn.inv₀ fun t ht ↦
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le ht.1).ne')
  have hi₁ := integrableOn_mul_sum_Icc (m := 1) a zero_le_one hF.integrableOn_Icc
  have hi₂ := (hF.mul (Complex.continuous_ofReal.const_mul A).continuousOn).integrableOn_Icc
    (μ := volume)
  have hfin := (hi₁.sub hi₂).congr_fun (g := fun t : ℝ ↦
    ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) / (t : ℂ) ^ 2)
    (fun t _ ↦ by simp only [Pi.sub_apply, Pi.mul_apply, div_eq_mul_inv]; ring) measurableSet_Icc
  exact (hfin.union htail).mono_set fun t ht ↦
    if ht' : t ≤ U then Or.inl ⟨ht.le, ht'⟩ else Or.inr (lt_of_not_ge ht')

/-- If the summatory error is `O(y / (log y)^p)`, then the normalized first Riesz sum
minus its logarithmic main term and its limiting constant is `O((log y)^(1 - p))`.
This is a decay estimate when `p > 1`; otherwise boundedness suffices. -/
theorem isBigO_rieszSum_div_sub_log_sub {a : ℕ → ℂ} {A c : ℂ} {p : ℝ}
    (hE : (fun t : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) =O[atTop]
      fun t ↦ t / log t ^ p)
    (hc : Tendsto (fun y : ℝ ↦ rieszSum a y / (y : ℂ) - A * (log y : ℂ)) atTop (𝓝 c)) :
    (fun y : ℝ ↦ rieszSum a y / (y : ℂ) - A * (log y : ℂ) - c) =O[atTop]
      fun y ↦ log y ^ (1 - p) := by
  rcases le_or_gt p 1 with hp | hp
  · refine ((hc.sub_const c).isBigO_one ℝ).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with y hy
    have hpow := one_le_rpow hy (sub_nonneg.mpr hp)
    simpa only [norm_one, one_mul, Real.norm_of_nonneg (zero_le_one.trans hpow)] using hpow
  have hi := integrableOn_summatoryError_div_sq_of_isBigO hp hE
  obtain ⟨C, U, hU, hbound⟩ := exists_norm_le_mul_log_rpow hE
  rw [tendsto_nhds_unique hc (tendsto_rieszSum_div_sub_log a A hi)]
  refine IsBigO.of_bound (C / (p - 1)) ?_
  filter_upwards [eventually_ge_atTop U] with y hy
  have hy₁ := hU.trans_le hy
  have h := norm_integral_Ioi_inv_sq_smul_le_of_log_rpow hy₁ (sub_pos.mpr hp)
    (fun t ht ↦ hbound t (hy.trans_lt ht))
  simp_rw [inv_sq_smul_complex_eq_div] at h
  rw [rieszSum_div_sub_log_sub_integral_eq_neg_integral a A hi hy₁.le, norm_neg,
    Real.norm_of_nonneg (rpow_nonneg (log_pos hy₁).le _)]
  simpa only [neg_sub] using h

end TauCeti
