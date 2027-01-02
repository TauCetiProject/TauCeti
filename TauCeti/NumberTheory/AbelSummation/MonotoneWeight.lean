/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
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

For the weight `log (D / k) / √(D / k)`, which increases in `k` as long as `D / k ≥ e²`, the
integral has a closed form, from the primitive `2 (log (D / t) + 2) / √(D / t)` of
`log (D / t) / (t √(D / t))`. With `a k = μ(k)² / k` this is the summation step of Ramaré's bound
for `∑_{d ≤ D} μ(d) log² d`.

## Main declarations

* `TauCeti.sum_Ioc_mul_le_integral_div_add`: the inequality above.
* `TauCeti.sum_Ioc_mul_log_div_div_sqrt_div_le`: its closed form for the weight
  `log (D / k) / √(D / k)`.

## References

* O. Ramaré, *From explicit estimates for the primes to explicit estimates for the Möbius
  function*, Acta Arith. 157 (2013), 365–379, proof of Lemma 7.2.
-/

public section

open Finset MeasureTheory

namespace TauCeti

/-- **Abel summation against a nondecreasing weight.** Let `0 < u ≤ v`, and let `w` be
continuous on `[u, v]` with a nonnegative derivative `w'` on `(u, v)` and with `w(u) ≥ 0`. The
derivative may be singular at either end point; being nonnegative, it is integrable. If the partial
sums `A(t) = ∑_{1 ≤ k ≤ t} a k` satisfy `κ log t + cₗ ≤ A(t)` on `[u, v]` and
`A(v) ≤ κ log v + cᵤ`, then
`∑_{u < k ≤ v} a k w(k) ≤ κ ∫_u^v w(t) / t dt + (cᵤ - cₗ) w(v)`. -/
theorem sum_Ioc_mul_le_integral_div_add {a : ℕ → ℝ} {w w' : ℝ → ℝ} {κ cₗ cᵤ u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hwc : ContinuousOn w (Set.Icc u v))
    (hw : ∀ t ∈ Set.Ioo u v, HasDerivAt w (w' t) t)
    (hw'_nonneg : ∀ t ∈ Set.Ioo u v, 0 ≤ w' t) (hwu : 0 ≤ w u)
    (hlow : ∀ t ∈ Set.Icc u v, κ * Real.log t + cₗ ≤ ∑ k ∈ Icc 1 ⌊t⌋₊, a k)
    (hup : ∑ k ∈ Icc 1 ⌊v⌋₊, a k ≤ κ * Real.log v + cᵤ) :
    ∑ k ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, a k * w k ≤ κ * (∫ t in u..v, w t / t) + (cᵤ - cₗ) * w v := by
  have hw' : IntervalIntegrable w' volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hwc hw hw'_nonneg)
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
  have hne (t : ℝ) (ht : t ∈ Set.uIcc u v) : t ≠ 0 :=
    (hu.trans_le (Set.uIcc_of_le huv ▸ ht).1).ne'
  have hint_low : IntervalIntegrable (fun t ↦ w' t * (κ * Real.log t + cₗ)) volume u v :=
    hw'.mul_continuousOn
      ((continuousOn_const.mul (Real.continuousOn_log.mono hne)).add continuousOn_const)
  have hparts : ∫ t in u..v, w' t * (κ * Real.log t + cₗ) =
      κ * (Real.log v * w v - Real.log u * w u - ∫ t in u..v, w t / t) + cₗ * (w v - w u) := by
    simpa only [smul_eq_mul, mul_comm (w' _), div_eq_inv_mul] using
      intervalIntegral.integral_mul_log_add_smul_deriv κ cₗ (fun h ↦ hne 0 h rfl)
        (by rwa [Set.uIcc_of_le huv]) (by rwa [min_eq_left huv, max_eq_right huv]) hw'
  have hint_A : IntervalIntegrable (fun t ↦ w' t * ∑ k ∈ Icc 1 ⌊t⌋₊, a k) volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    exact integrableOn_mul_sum_Icc a hu.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mp hw')
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo huv hint_low hint_A fun t ht ↦
    mul_le_mul_of_nonneg_left (hlow t (Set.Ioo_subset_Icc_self ht)) (hw'_nonneg t ht)
  rw [hparts] at hmono
  have hupv := mul_le_mul_of_nonneg_left hup hwv
  have hlowu := mul_le_mul_of_nonneg_left (hlow u ⟨le_rfl, huv⟩) hwu
  rw [hlhs, habel]
  linear_combination hupv + hlowu + hmono

/-- Abel summation against the weight `log (D / k) / √(D / k)` over `p < k ≤ q`, when `0 < p ≤ q`
and `e² q ≤ D`, so that the weight is nonnegative and nondecreasing. If the partial sums
`A(t) = ∑_{1 ≤ k ≤ t} a k` satisfy `κ log t + cₗ ≤ A(t)` on `[p, q]` and `A(q) ≤ κ log q + cᵤ`,
then with `F(y) = 2 (log y + 2) / √y`,
`∑_{p < k ≤ q} a k log (D / k) / √(D / k) ≤
  κ (F(D / q) - F(D / p)) + (cᵤ - cₗ) log (D / q) / √(D / q)`. -/
theorem sum_Ioc_mul_log_div_div_sqrt_div_le {a : ℕ → ℝ} {κ cₗ cᵤ p q D : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (hqD : Real.exp 2 * q ≤ D)
    (hlow : ∀ t ∈ Set.Icc p q, κ * Real.log t + cₗ ≤ ∑ k ∈ Icc 1 ⌊t⌋₊, a k)
    (hup : ∑ k ∈ Icc 1 ⌊q⌋₊, a k ≤ κ * Real.log q + cᵤ) :
    ∑ k ∈ Ioc ⌊p⌋₊ ⌊q⌋₊, a k * (Real.log (D / k) / √(D / k)) ≤
      κ * (2 * (Real.log (D / q) + 2) / √(D / q) - 2 * (Real.log (D / p) + 2) / √(D / p)) +
        (cᵤ - cₗ) * (Real.log (D / q) / √(D / q)) := by
  have hD : 0 < D := (mul_pos (Real.exp_pos 2) (hp.trans_le hpq)).trans_le hqD
  have hpos (t : ℝ) (ht : t ∈ Set.Icc p q) : 0 < t := hp.trans_le ht.1
  -- On `[p, q]` the argument `D / t` is at least `e²`, so `log (D / t) ≥ 2`.
  have hlog (t : ℝ) (ht : t ∈ Set.Icc p q) : 2 ≤ Real.log (D / t) := by
    rw [Real.le_log_iff_exp_le (div_pos hD (hpos t ht)), le_div_iff₀ (hpos t ht)]
    nlinarith [Real.exp_pos 2, ht.2]
  have hcont (t : ℝ) (ht : t ∈ Set.Icc p q) :
      ContinuousAt (fun s ↦ Real.log (D / s) / √(D / s) / s) t := by
    have h0 : t ≠ 0 := (hpos t ht).ne'
    have h1 : D / t ≠ 0 := (div_pos hD (hpos t ht)).ne'
    have h2 : √(D / t) ≠ 0 := (Real.sqrt_pos.2 (div_pos hD (hpos t ht))).ne'
    fun_prop (disch := assumption)
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc p q) :=
    Real.hasDerivAt_log_div_div_sqrt_div D (hpos t ht).ne'
  have huIcc : Set.uIcc p q = Set.Icc p q := Set.uIcc_of_le hpq
  have hint : ∫ t in p..q, Real.log (D / t) / √(D / t) / t =
      2 * (Real.log (D / q) + 2) / √(D / q) - 2 * (Real.log (D / p) + 2) / √(D / p) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ Real.hasDerivAt_two_mul_log_div_add_two_div_sqrt_div D (hpos t (huIcc ▸ ht)).ne')
      (ContinuousOn.intervalIntegrable (huIcc ▸ fun t ht ↦ (hcont t ht).continuousWithinAt))
  rw [← hint]
  refine sum_Ioc_mul_le_integral_div_add (w := fun s ↦ Real.log (D / s) / √(D / s)) hp hpq
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht)) (fun t ht ↦ ?_)
    (div_nonneg (by linarith [hlog p ⟨le_rfl, hpq⟩]) (Real.sqrt_nonneg _)) hlow hup
  have ht' := Set.Ioo_subset_Icc_self ht
  have := hpos t ht'
  exact div_nonneg (by linarith [hlog t ht']) (by positivity)

end TauCeti
