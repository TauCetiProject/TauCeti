/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.NumberTheory.AbelSummation.Basic

/-!
# Abel summation against a nondecreasing weight and logarithmic partial sums

Let `A(t) = ∑_{1 ≤ k ≤ t} a k` be partial sums squeezed between two logarithms,
`κ log t + cₗ ≤ A(t) ≤ κ log t + cᵤ`, as for `a k = μ(k)² / k` with `κ = 6 / π²`, or for the
harmonic sum with `κ = 1`. For a weight `w` that is nonnegative and nondecreasing on `[u, v]`,
`0 < u`, Abel summation gives

  `∑_{u < k ≤ v} a k w(k) ≤ κ ∫_u^v w(t) / t dt + (cᵤ - cₗ) w(v)`.

The main term is what the density `κ / t` would give, and the error is the width `cᵤ - cₗ` of
the band times the largest value of the weight. Only the lower bound is used inside `[u, v]`,
where it meets the nonnegative derivative of `w`; the upper bound is used at `v` alone. No sign
condition on `a`, `κ`, `cₗ` or `cᵤ` is needed.

It is the summation step of Ramaré's bound for `∑_{d ≤ D} μ(d) log² d`, where `a ℓ = μ(ℓ)² / ℓ`
meets the weight `log (D / ℓ) / √(D / ℓ)`, which increases in `ℓ` as long as `D / ℓ ≥ e²`.

## Main declarations

* `TauCeti.sum_Ioc_mul_le_integral_div_add`: the inequality above.

## References

* O. Ramaré, *From explicit estimates for the primes to explicit estimates for the Möbius
  function*, Acta Arith. 157 (2013), 365–379, proof of Lemma 7.2.
-/

public section

open Finset MeasureTheory

namespace TauCeti

/-- Integration by parts against `κ log t + c` on `[u, v]`, `0 < u`: for `w` continuous on `[u, v]`
with an integrable derivative `w'` on `(u, v)`,
`∫_u^v w'(t) (κ log t + c) dt = κ (log v w(v) - log u w(u) - ∫_u^v w(t) / t dt) + c (w(v) - w(u))`.
-/
private theorem integral_mul_log_add_eq {w w' : ℝ → ℝ} {κ c u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hwc : ContinuousOn w (Set.Icc u v)) (hw : ∀ t ∈ Set.Ioo u v, HasDerivAt w (w' t) t)
    (hw' : IntervalIntegrable w' volume u v) :
    ∫ t in u..v, w' t * (κ * Real.log t + c) =
      κ * (Real.log v * w v - Real.log u * w u - ∫ t in u..v, w t / t) + c * (w v - w u) := by
  have huIcc : Set.uIcc u v = Set.Icc u v := Set.uIcc_of_le huv
  have hne (t : ℝ) (ht : t ∈ Set.uIcc u v) : t ≠ 0 := (hu.trans_le (huIcc ▸ ht).1).ne'
  have hlog : ContinuousOn Real.log (Set.uIcc u v) := Real.continuousOn_log.mono hne
  have hparts : ∫ t in u..v, Real.log t * w' t =
      Real.log v * w v - Real.log u * w u - ∫ t in u..v, t⁻¹ * w t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hlog (huIcc ▸ hwc)
      (fun t ht ↦ Real.hasDerivAt_log (hne t (Set.Ioo_subset_Icc_self ht)))
      (by rwa [min_eq_left huv, max_eq_right huv])
      ((continuousOn_inv₀.mono hne).intervalIntegrable) hw'
  have hFTC : ∫ t in u..v, w' t = w v - w u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hwc hw hw'
  have hdiv : ∫ t in u..v, w t / t = ∫ t in u..v, t⁻¹ * w t :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [div_eq_inv_mul]
  calc ∫ t in u..v, w' t * (κ * Real.log t + c)
      = ∫ t in u..v, (κ * (Real.log t * w' t) + c * w' t) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((hw'.continuousOn_mul hlog).const_mul κ)
        (hw'.const_mul c), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hparts, hFTC, hdiv]

/-- **Abel summation against a nondecreasing weight.** Let `0 < u ≤ v`, and let `w` be
continuous on `[u, v]` with an integrable, nonnegative derivative `w'` on `(u, v)` and with
`w(u) ≥ 0`. The derivative may be singular at either end point. If the partial sums
`A(t) = ∑_{1 ≤ k ≤ t} a k` satisfy `κ log t + cₗ ≤ A(t)` on `[u, v]` and
`A(v) ≤ κ log v + cᵤ`, then
`∑_{u < k ≤ v} a k w(k) ≤ κ ∫_u^v w(t) / t dt + (cᵤ - cₗ) w(v)`. -/
theorem sum_Ioc_mul_le_integral_div_add {a : ℕ → ℝ} {w w' : ℝ → ℝ} {κ cₗ cᵤ u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hwc : ContinuousOn w (Set.Icc u v))
    (hw : ∀ t ∈ Set.Ioo u v, HasDerivAt w (w' t) t)
    (hw' : IntervalIntegrable w' volume u v) (hw'_nonneg : ∀ t ∈ Set.Ioo u v, 0 ≤ w' t)
    (hwu : 0 ≤ w u) (hlow : ∀ t ∈ Set.Icc u v, κ * Real.log t + cₗ ≤ ∑ k ∈ Icc 1 ⌊t⌋₊, a k)
    (hup : ∑ k ∈ Icc 1 ⌊v⌋₊, a k ≤ κ * Real.log v + cᵤ) :
    ∑ k ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, a k * w k ≤ κ * (∫ t in u..v, w t / t) + (cᵤ - cₗ) * w v := by
  -- Mathlib's partial sums start at `k = 0`; the value of `a` there is replaced by `0`.
  set c : ℕ → ℝ := fun k ↦ if k = 0 then 0 else a k
  have hS (t : ℝ) : ∑ k ∈ Icc 0 ⌊t⌋₊, c k = ∑ k ∈ Icc 1 ⌊t⌋₊, a k := by
    rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), ← Icc_add_one_left_eq_Ioc, zero_add]
    simp only [c, ↓reduceIte, zero_add]
    exact sum_congr rfl fun k hk ↦ ite_eq_right_iff.2 fun h ↦ by simp [h] at hk
  have hlhs : ∑ k ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, a k * w k = ∑ k ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, w k * c k :=
    sum_congr rfl fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (mem_Ioc.1 hk).1; omega
      simp [c, hk0, mul_comm]
  -- Abel summation writes the sum as `w(v) A(v) - w(u) A(u) - ∫_u^v w'(t) A(t) dt`.
  have habel := sum_mul_eq_sub_sub_integral_mul_of_hasDerivAt c huv hwc hw hw'
  simp only [hS] at habel
  -- `w(v) ≥ w(u) ≥ 0`, since `w(v) - w(u) = ∫_u^v w'`.
  have hwv : 0 ≤ w v := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo huv
      (intervalIntegrable_const (c := (0 : ℝ))) hw' hw'_nonneg
    rw [intervalIntegral.integral_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hwc hw hw'] at this
    linarith
  -- The step function may be replaced by its lower bound in the integral, as `w' ≥ 0`.
  have hint_low : IntervalIntegrable (fun t ↦ w' t * (κ * Real.log t + cₗ)) volume u v :=
    hw'.mul_continuousOn ((continuousOn_const.mul (Real.continuousOn_log.mono fun t ht ↦
      (hu.trans_le (Set.uIcc_of_le huv ▸ ht).1).ne')).add continuousOn_const)
  have hint_A : IntervalIntegrable (fun t ↦ w' t * ∑ k ∈ Icc 1 ⌊t⌋₊, a k) volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    exact integrableOn_mul_sum_Icc a hu.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mp hw')
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo huv hint_low hint_A fun t ht ↦
    mul_le_mul_of_nonneg_left (hlow t (Set.Ioo_subset_Icc_self ht)) (hw'_nonneg t ht)
  rw [integral_mul_log_add_eq hu huv hwc hw hw'] at hmono
  have hupv := mul_le_mul_of_nonneg_left hup hwv
  have hlowu := mul_le_mul_of_nonneg_left (hlow u ⟨le_rfl, huv⟩) hwu
  rw [hlhs, habel]
  linear_combination hupv + hlowu + hmono

end TauCeti
