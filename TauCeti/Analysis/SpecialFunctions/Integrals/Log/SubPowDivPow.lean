/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral of `(τ - t)ⁿ / τⁿ⁺¹`

If `0` is not between `t` and `T`, then
`∫_t^T (τ - t)ⁿ / τⁿ⁺¹ dτ = log (T / t) - ∑_{k=1}^n (1 - t / T)^k / k`. As `t → 0+` the sum tends
to the harmonic number `H_n`.

## Main results

* `TauCeti.integral_sub_pow_div_pow_succ`: the closed form.
* `TauCeti.tendsto_integral_sub_pow_div_pow_succ_add_log`: for `T > 0`,
  `∫_t^T (τ - t)ⁿ / τⁿ⁺¹ dτ + log t → log T - H_n` as `t → 0+`.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- If `0` is not between `t` and `T`, then
`∫_t^T (τ - t)ⁿ / τⁿ⁺¹ dτ = log (T / t) - ∑_{k=1}^n (1 - t / T)^k / k`. -/
theorem integral_sub_pow_div_pow_succ (n : ℕ) {t T : ℝ} (h0 : (0 : ℝ) ∉ uIcc t T) :
    ∫ τ in t..T, (τ - t) ^ n / τ ^ (n + 1) =
      Real.log (T / t) - ∑ k ∈ Finset.range n, (1 - t / T) ^ (k + 1) / (k + 1) := by
  have hne : ∀ τ ∈ uIcc t T, τ ≠ 0 := fun τ hτ h ↦ h0 (h ▸ hτ)
  have ht := hne t left_mem_uIcc
  have hT := hne T right_mem_uIcc
  have hderiv : ∀ τ ∈ uIcc t T, HasDerivAt
      (fun τ ↦ Real.log τ - ∑ k ∈ Finset.range n, (1 - t / τ) ^ (k + 1) / (k + 1))
      ((τ - t) ^ n / τ ^ (n + 1)) τ := by
    intro τ hτ
    have hτ0 : τ ≠ 0 := hne τ hτ
    have hu : HasDerivAt (fun τ ↦ 1 - t / τ) (t / τ ^ 2) τ := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_inv hτ0).const_mul t).const_sub 1
    refine ((Real.hasDerivAt_log hτ0).sub (HasDerivAt.fun_sum fun k _ ↦
      (hu.fun_pow (k + 1)).div_const ((k : ℝ) + 1))).congr_deriv ?_
    -- the derivatives of the terms form a geometric sum of ratio `1 - t / τ`
    have hterm : ∀ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * (1 - t / τ) ^ (k + 1 - 1) *
        (t / τ ^ 2) / ((k : ℝ) + 1) = (1 - t / τ) ^ k * (t / τ ^ 2) := fun k _ ↦ by
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.add_sub_cancel, Nat.cast_add_one]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hgeom := geom_sum_mul_neg (1 - t / τ) n
    rw [sub_sub_cancel] at hgeom
    have hsub : (τ - t) ^ n / τ ^ (n + 1) = (1 - t / τ) ^ n * τ⁻¹ := by
      rw [one_sub_div hτ0, div_pow, pow_succ]
      field_simp
    rw [hsub]
    linear_combination (-τ⁻¹) * hgeom
  have hcont : ContinuousOn (fun τ ↦ (τ - t) ^ n / τ ^ (n + 1)) (uIcc t T) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun τ hτ ↦ pow_ne_zero _ (hne τ hτ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    Real.log_div hT ht, div_self ht]
  simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, Finset.sum_const_zero, sub_zero]
  ring

/-- For `T > 0`, `∫_t^T (τ - t)ⁿ / τⁿ⁺¹ dτ + log t → log T - H_n` as `t → 0+`, where `H_n` is the
`n`-th harmonic number. -/
theorem tendsto_integral_sub_pow_div_pow_succ_add_log (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun t ↦ (∫ τ in t..T, (τ - t) ^ n / τ ^ (n + 1)) + Real.log t) (𝓝[>] 0)
      (𝓝 (Real.log T - harmonic n)) := by
  have hc : Continuous fun t : ℝ ↦
      Real.log T - ∑ k ∈ Finset.range n, (1 - t / T) ^ (k + 1) / (k + 1) := by fun_prop
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h0 : ∑ k ∈ Finset.range n, (1 - 0 / T) ^ (k + 1) / ((k : ℝ) + 1) = harmonic n := by
    simp [harmonic]
  rw [h0] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [integral_sub_pow_div_pow_succ n (notMem_uIcc_of_lt ht hT), Real.log_div hT.ne' ht.ne']
  ring

end TauCeti
