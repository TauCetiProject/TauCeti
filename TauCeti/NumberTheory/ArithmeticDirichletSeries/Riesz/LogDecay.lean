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
-/

public section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti

/-- A logarithmic saving of exponent `p > 1` makes the summatory error against
`dt/t²` absolutely integrable on `(1, ∞)`. -/
theorem integrableOn_summatoryError_div_sq_of_isBigO {a : ℕ → ℂ} {A : ℂ} {p : ℝ}
    (hp : 1 < p)
    (hE : (fun t : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) =O[atTop]
      fun t ↦ t / log t ^ p) :
    IntegrableOn (fun t : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) / (t : ℂ) ^ 2)
      (Ioi 1) := by
  obtain ⟨C, hC⟩ := hE.exists_nonneg
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hC.2.bound.and (eventually_gt_atTop (1 : ℝ)))
  have hU₁ := (hU U le_rfl).2
  have hsum : Measurable (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) :=
    (measurable_of_countable (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, a n)).comp Nat.measurable_floor
  have hm : Measurable (fun t : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) :=
    hsum.sub (Complex.continuous_ofReal.const_mul A).measurable
  have htail := integrableOn_Ioi_inv_sq_smul_of_log_rpow (b := p - 1) hU₁ (sub_pos.mpr hp)
    hm.aestronglyMeasurable (C := C) fun t ht ↦ by
      have ht₁ : 1 < t := hU₁.trans ht
      have ht₀ := zero_lt_one.trans ht₁
      have htlog := log_pos ht₁
      have h := (hU t ht.le).1
      rw [Real.norm_of_nonneg (div_nonneg ht₀.le (rpow_nonneg htlog.le _))] at h
      have hexp : -(p - 1) - 1 = -p := by ring
      rw [hexp, rpow_neg htlog.le]
      simpa only [div_eq_mul_inv, mul_assoc] using h
  simp_rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← div_eq_inv_mul] at htail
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

/-- The normalized first Riesz sum, centered at its limit after removal of the logarithmic
main term, is little-o of `(log y)⁻ᴮ` if the unsmoothed error is `O(y / (log y)^(B+2))`.
The conclusion is written as convergence of the logarithmically rescaled remainder. -/
theorem tendsto_log_pow_smul_rieszSum_div_sub_log_sub {a : ℕ → ℂ} {A c : ℂ} (B : ℕ)
    (hE : (fun t : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) =O[atTop]
      fun t ↦ t / log t ^ (B + 2))
    (hc : Tendsto (fun y : ℝ ↦ rieszSum a y / (y : ℂ) - A * (log y : ℂ)) atTop (𝓝 c)) :
    Tendsto (fun y : ℝ ↦ log y ^ B • (rieszSum a y / (y : ℂ) - A * (log y : ℂ) - c))
      atTop (𝓝 0) := by
  have hi := integrableOn_summatoryError_div_sq_of_isBigO (p := (B + 2 : ℕ))
    (by exact_mod_cast (by omega : 1 < B + 2)) (by simpa only [rpow_natCast] using hE)
  obtain ⟨C, hC⟩ := hE.exists_nonneg
  obtain ⟨U, hU⟩ := eventually_atTop.mp hC.2.bound
  let b : ℝ := (B : ℝ) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  rw [tendsto_nhds_unique hc (tendsto_rieszSum_div_sub_log a A hi)]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g := fun y ↦ (C / b) * (log y)⁻¹)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop U, eventually_gt_atTop (1 : ℝ)] with y hyU hy
    have hylog := log_pos hy
    have h := norm_integral_Ioi_inv_sq_smul_le_of_log_rpow (b := b) (C := C) hy hb
      (f := fun t : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - A * t) fun t ht ↦ by
        have ht₁ : 1 < t := hy.trans ht
        have ht₀ := zero_lt_one.trans ht₁
        have htlog := log_pos ht₁
        have ht' := hU t (hyU.trans ht.le)
        rw [Real.norm_of_nonneg (div_nonneg ht₀.le (pow_nonneg htlog.le _))] at ht'
        have hexp : -b - 1 = -((B + 2 : ℕ) : ℝ) := by push_cast; dsimp [b]; ring
        simpa only [hexp, rpow_neg htlog.le, rpow_natCast, div_eq_mul_inv, mul_assoc] using ht'
    simp_rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← div_eq_inv_mul] at h
    rw [rieszSum_div_sub_log_sub_integral_eq_neg_integral a A hi hy.le, norm_smul, norm_neg,
      Real.norm_of_nonneg (pow_nonneg hylog.le _)]
    calc
      _ ≤ log y ^ B * (C / b * log y ^ (-b)) := by gcongr
      _ = (C / b) * (log y)⁻¹ := by
        have hexp : b = ((B + 1 : ℕ) : ℝ) := by simp [b]
        rw [rpow_neg hylog.le, hexp, rpow_natCast, pow_succ]
        field_simp [hylog.ne']
  · simpa only [mul_zero, Pi.inv_apply] using
      tendsto_log_atTop.inv_tendsto_atTop.const_mul (C / b)

end TauCeti
