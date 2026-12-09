/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.Mertens.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Tail
import TauCeti.NumberTheory.Chebyshev.PrimeNumberTheorem
import TauCeti.NumberTheory.Chebyshev.WeightedTransfer

/-!
# Mertens' second theorem from bounds for `θ`

Partial summation of `log p / p` against `1 / log t` writes the remainder in Mertens' second
theorem through the error `θ(t) - t` of the Chebyshev function. With the weight
`w(t) = (1 + log t) / (t log t)²` and `B` the Meissel–Mertens constant, for every real `x ≥ 2`,
`∑_{p ≤ x} 1 / p - log log x - B = (θ(x) - x) / (x log x) - ∫ₓ^∞ (θ(t) - t) w(t) dt`, and
`B = 1 / log 2 - log log 2 + ∫₂^∞ (θ(t) - t) w(t) dt`. The integrals converge
absolutely because `θ(t) - t = O(t / log³ t)`. Hence an explicit bound
`|θ(t) - t| ≤ η t / log^k t` for `t ≥ x`, with `k > 0`, gives the explicit form of Mertens' second
theorem `|∑_{p ≤ x} 1 / p - log log x - B| ≤ η (1 / k + (k + 2) / ((k + 1) log x)) / log^k x`.

Vanlalngaia's explicit second theorem of Mertens is the case `η = 1`, `k = 3`, from
`x = 89 967 803` on, combined with his bounds below that point. Those bounds are a computation; here
they are the hypothesis `TauCeti.VanlalngaiaRange`, and no computation is performed.

## Main results

* `TauCeti.integrableOn_theta_sub_self_mul_one_add_log_div_sq`: the absolute convergence of
  `∫₂^∞ (θ(t) - t) (1 + log t) / (t log t)² dt`.
* `TauCeti.meisselMertensConstant_eq_integral`: the Meissel–Mertens constant as an integral
  against `θ(t) - t`.
* `TauCeti.sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_eq`: the exact remainder in
  Mertens' second theorem.
* `TauCeti.abs_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_le`: the transfer of a bound
  `|θ(t) - t| ≤ η t / log^k t` to Mertens' second theorem.
* `TauCeti.VanlalngaiaRange.abs_sum_primesLE_inv_sub_log_log_sub_le`: Vanlalngaia's explicit
  second theorem of Mertens, `|∑_{p ≤ x} 1 / p - log log x - B| ≤ 4 / log³ x` for `x ≥ 2`, with
  `2.3` for `x ≥ 1000` and `1` for `x ≥ 24 284`, from the input `|θ(t) - t| ≤ t / log³ t` for
  `t ≥ 89 967 803` and the finite range `TauCeti.VanlalngaiaRange`.

## References

* J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
  Illinois J. Math. 6 (1962), (4.13)–(4.16), for the partial summation against `θ`.
* R. Vanlalngaia, *Explicit Mertens sums*, Integers 17 (2017), A11, Corollary 1.
-/

public section

open Filter MeasureTheory Set Real
open scoped Chebyshev Topology

namespace TauCeti

/-! ### The weight `1 / (t log t)` -/

/-- The derivative of `1 / (t log t)` is `-(1 + log t) / (t log t)²`. -/
private theorem hasDerivAt_inv_div_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u ↦ u⁻¹ / log u) (-((1 + log t) / (t * log t) ^ 2)) t := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have hl : log t ≠ 0 := (log_pos ht).ne'
  convert (hasDerivAt_inv ht0).div (hasDerivAt_log ht0) hl using 1
  field_simp
  ring

private theorem continuousOn_inv_div_log : ContinuousOn (fun u : ℝ ↦ u⁻¹ / log u) (Ioi 1) :=
  fun _ ht ↦ (hasDerivAt_inv_div_log ht).continuousAt.continuousWithinAt

private theorem continuousOn_one_add_log_div_sq :
    ContinuousOn (fun t : ℝ ↦ (1 + log t) / (t * log t) ^ 2) (Ioi 1) := by
  intro t ht
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have hl : log t ≠ 0 := (log_pos ht).ne'
  exact ((continuousAt_const.add (continuousAt_log ht0)).div
    ((continuousAt_id.mul (continuousAt_log ht0)).pow 2)
    (pow_ne_zero _ (mul_ne_zero ht0 hl))).continuousWithinAt

private theorem intervalIntegrable_neg_one_add_log_div_sq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ -((1 + log t) / (t * log t) ^ 2)) volume a b :=
  (continuousOn_one_add_log_div_sq.mono (t := uIcc a b) fun _ ht ↦
    lt_of_lt_of_le (lt_min ha hb) ht.1).intervalIntegrable.neg

/-! ### The remainder in Mertens' second theorem -/

/-- Above `3`, a bound `|ψ(t) - t| ≤ C t / log³ t` and `|ψ(t) - θ(t)| ≤ 2 √t log t` bound the
integrand `(θ(t) - t) (1 + log t) / (t log t)²` by `2C / (t log⁴ t) + 4 t^(-3/2)`. -/
private theorem norm_theta_sub_self_mul_one_add_log_div_sq_le {C t : ℝ} (ht : 3 < t)
    (hψ : |ψ t - t| ≤ C * t / log t ^ 3) :
    ‖(θ t - t) * (1 + log t) / (t * log t) ^ 2‖ ≤
      2 * C * (t⁻¹ * log t ^ (-4 : ℝ)) + 4 * t ^ (-(3 / 2) : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hl1 : 1 < log t := by
    rw [lt_log_iff_exp_lt ht0]
    linarith [exp_one_lt_d9]
  have hl0 : 0 < log t := zero_lt_one.trans hl1
  have hθ : |θ t - t| ≤ C * t / log t ^ 3 + 2 * √t * log t := by
    have := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : (1 : ℝ) ≤ t)
    calc |θ t - t| = |(ψ t - t) - (ψ t - θ t)| := by ring_nf
      _ ≤ |ψ t - t| + |ψ t - θ t| := abs_sub _ _
      _ ≤ _ := add_le_add hψ this
  have hw : 0 ≤ (1 + log t) / (t * log t) ^ 2 := by positivity
  have hsqrt : √t * √t = t := mul_self_sqrt ht0.le
  have hs0 : 0 < √t := sqrt_pos.mpr ht0
  have hr1 : log t ^ (-4 : ℝ) = (log t ^ 4)⁻¹ := by
    rw [rpow_neg hl0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hr2 : t ^ (-(3 / 2) : ℝ) = √t / t ^ 2 := by
    rw [rpow_neg ht0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add ht0, rpow_one,
      ← sqrt_eq_rpow, inv_eq_iff_eq_inv, inv_div, eq_div_iff hs0.ne']
    linear_combination t * hsqrt
  rw [Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_of_nonneg hw, hr1, hr2]
  calc |θ t - t| * ((1 + log t) / (t * log t) ^ 2)
      ≤ (C * t / log t ^ 3 + 2 * √t * log t) * (2 * log t / (t * log t) ^ 2) :=
        mul_le_mul hθ (div_le_div_of_nonneg_right (by linarith) (by positivity)) hw
          ((abs_nonneg _).trans hθ)
    _ = _ := by
        field_simp
        ring

/-- The error `θ(t) - t` integrated against the weight `(1 + log t) / (t log t)²` converges
absolutely on `(2, ∞)`: by the prime number theorem with a logarithmic saving and
`|ψ(t) - θ(t)| ≤ 2 √t log t`, the error is `O(t / log³ t + √t log t)`. -/
theorem integrableOn_theta_sub_self_mul_one_add_log_div_sq :
    IntegrableOn (fun t ↦ (θ t - t) * (1 + log t) / (t * log t) ^ 2) (Ioi 2) := by
  obtain ⟨C, -, hC⟩ := Chebyshev.exists_abs_psiAP_sub_div_totient_le_div_log_pow 1 3
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (2 : ℝ) ≤ 3)]
  refine IntegrableOn.union ?_ ?_
  · -- On `(2, 3]` the integrand is `θ(t) - t` times a continuous weight.
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp ?_
    simpa only [mul_div_assoc] using
      (Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id'.intervalIntegrable 2 3)
        ).mul_continuousOn
        (continuousOn_one_add_log_div_sq.mono fun t ht ↦ by
          rw [uIcc_of_le (by norm_num)] at ht
          exact lt_of_lt_of_le (by norm_num) ht.1)
  -- On `(3, ∞)` the integrand is at most `2C / (t log⁴ t) + 4 t^(-3/2)`.
  have hmaj : IntegrableOn
      (fun t : ℝ ↦ 2 * C * (t⁻¹ * log t ^ (-4 : ℝ)) + 4 * t ^ (-(3 / 2) : ℝ)) (Ioi 3) :=
    ((integrableOn_Ioi_inv_mul_log_rpow (by norm_num) (by norm_num)).const_mul _).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _)
  refine hmaj.mono' ((((Chebyshev.theta_mono.measurable.sub measurable_id).mul
    (by fun_prop : Measurable fun t : ℝ ↦ 1 + log t)).div
    (by fun_prop : Measurable fun t : ℝ ↦ (t * log t) ^ 2)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  exact norm_theta_sub_self_mul_one_add_log_div_sq_le ht
    (by simpa using hC 0 (isUnit_of_subsingleton _) t (le_of_lt ht))

/-- The weight `-(1 + log t) / (t log t)²` is the derivative of `1 / (t log t)`; against it the
error `θ(t) - t` is integrable on `(2, ∞)`. -/
private theorem integrableOn_theta_sub_self_mul_neg :
    IntegrableOn (fun t ↦ (θ t - t) * -((1 + log t) / (t * log t) ^ 2)) (Ioi 2) := by
  simpa only [Pi.neg_def, mul_neg, mul_div_assoc] using
    integrableOn_theta_sub_self_mul_one_add_log_div_sq.neg

private theorem integral_theta_sub_self_mul_neg (x : ℝ) :
    ∫ t in Ioi x, (θ t - t) * -((1 + log t) / (t * log t) ^ 2) =
      -∫ t in Ioi x, (θ t - t) * (1 + log t) / (t * log t) ^ 2 := by
  rw [← integral_neg]
  simp only [mul_neg, mul_div_assoc]

/-- **The Meissel–Mertens constant as an integral against `θ`**:
`B = 1 / log 2 - log log 2 + ∫₂^∞ (θ(t) - t) (1 + log t) / (t log t)² dt`. -/
theorem meisselMertensConstant_eq_integral :
    meisselMertensConstant = 1 / log 2 - log (log 2) +
      ∫ t in Ioi 2, (θ t - t) * (1 + log t) / (t * log t) ^ 2 := by
  -- The boundary term `(θ(x) - x) / (x log x)` tends to zero, by `|θ(x) - x| ≤ (log 4 + 1) x`.
  have hboundary : Tendsto (fun x : ℝ ↦ (θ x - x) * (x⁻¹ / log x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := log 4 + 1)).div_atTop tendsto_log_atTop)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hl : 0 < log x := log_pos (by linarith)
    have hθ : |θ x - x| ≤ (log 4 + 1) * x := by
      rw [abs_le]
      constructor <;> nlinarith [Chebyshev.theta_nonneg x, Chebyshev.theta_le_log4_mul_x hx0.le]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x⁻¹ / log x)]
    calc |θ x - x| * (x⁻¹ / log x) ≤ (log 4 + 1) * x * (x⁻¹ / log x) :=
          mul_le_mul_of_nonneg_right hθ (by positivity)
      _ = (log 4 + 1) / log x := by field_simp
  have hlim := tendsto_sum_primesLE_sub_integral_div_log (f := fun t ↦ t⁻¹)
    (continuousOn_inv_div_log.mono fun t ht ↦ lt_of_lt_of_le one_lt_two ht)
    (fun t ht ↦ hasDerivAt_inv_div_log (one_lt_two.trans ht))
    (fun x hx ↦ intervalIntegrable_neg_one_add_log_div_sq one_lt_two (one_lt_two.trans_le hx))
    integrableOn_theta_sub_self_mul_neg hboundary
  rw [integral_theta_sub_self_mul_neg] at hlim
  have hlim' : Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - log (log x)) atTop
      (𝓝 (2 * 2⁻¹ / log 2 - -(∫ t in Ioi 2, (θ t - t) * (1 + log t) / (t * log t) ^ 2) -
        log (log 2))) := by
    refine (hlim.sub_const (log (log 2))).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [integral_inv_div_log one_lt_two (one_lt_two.trans_le hx)]
    ring
  rw [tendsto_nhds_unique tendsto_sum_primesLE_inv_sub_log_log hlim']
  ring

/-- **The exact remainder in Mertens' second theorem.** For every real `x ≥ 2`,
`∑_{p ≤ x} 1 / p - log log x - B = (θ(x) - x) / (x log x) - ∫ₓ^∞ (θ(t) - t) w(t) dt` with
`w(t) = (1 + log t) / (t log t)²`, where `B` is the Meissel–Mertens constant. -/
theorem sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_eq {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - log (log x) - meisselMertensConstant =
      (θ x - x) / (x * log x) - ∫ t in Ioi x, (θ t - t) * (1 + log t) / (t * log t) ^ 2 := by
  have h := sum_primesLE_eq_integral_div_log_add_integral_Ioi (f := fun t ↦ t⁻¹) hx
    (continuousOn_inv_div_log.mono fun t ht ↦ lt_of_lt_of_le one_lt_two ht.1)
    (fun t ht ↦ hasDerivAt_inv_div_log (one_lt_two.trans ht.1))
    (intervalIntegrable_neg_one_add_log_div_sq one_lt_two (one_lt_two.trans_le hx))
    integrableOn_theta_sub_self_mul_neg
  rw [integral_inv_div_log one_lt_two (one_lt_two.trans_le hx), integral_theta_sub_self_mul_neg,
    integral_theta_sub_self_mul_neg] at h
  rw [h, meisselMertensConstant_eq_integral]
  field_simp
  ring

/-- If `|θ(t) - t| ≤ η t / log^k t` for every `t ≥ x > 1`, with `k > 0`, then the tail
`∫ₓ^∞ (θ(t) - t) (1 + log t) / (t log t)² dt` is at most
`η (1 / ((k + 1) log^(k+1) x) + 1 / (k log^k x))` in absolute value. -/
private theorem abs_integral_Ioi_theta_sub_self_mul_le {η k x : ℝ} (hk : 0 < k) (hx : 1 < x)
    (hθ : ∀ t, x ≤ t → |θ t - t| ≤ η * t / log t ^ k) :
    |∫ t in Ioi x, (θ t - t) * (1 + log t) / (t * log t) ^ 2| ≤
      η * ((log x ^ k * log x)⁻¹ / (k + 1) + (log x ^ k)⁻¹ / k) := by
  -- `log^(-k-1) y = 1 / (log^k y log y)` and `log^(-(k+1)-1) y = 1 / (log^k y log² y)`.
  have hneg {y : ℝ} (hy : 0 < log y) :
      log y ^ (-k - 1) = (log y ^ k * log y)⁻¹ ∧
        log y ^ (-(k + 1) - 1) = (log y ^ k * log y * log y)⁻¹ := by
    rw [show -k - 1 = -(k + 1) by ring, show -(k + 1) - 1 = -(k + 1 + 1) by ring,
      rpow_neg hy.le, rpow_neg hy.le, rpow_add_one hy.ne', rpow_add_one hy.ne',
      rpow_add_one hy.ne']
    exact ⟨rfl, rfl⟩
  have h₁ := integrableOn_Ioi_inv_mul_log_rpow hx (b := -(k + 1) - 1) (by linarith)
  have h₂ := integrableOn_Ioi_inv_mul_log_rpow hx (b := -k - 1) (by linarith)
  have hmaj : IntegrableOn (fun t : ℝ ↦
      η * (t⁻¹ * log t ^ (-(k + 1) - 1) + t⁻¹ * log t ^ (-k - 1))) (Ioi x) :=
    (h₁.add h₂).const_mul η
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hmaj
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)).trans_eq ?_
  · have ht1 : 1 < t := hx.trans ht
    have hl : 0 < log t := log_pos ht1
    obtain ⟨e₁, e₂⟩ := hneg hl
    rw [Real.norm_eq_abs, mul_div_assoc, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 + log t) / (t * log t) ^ 2), e₁, e₂]
    calc |θ t - t| * ((1 + log t) / (t * log t) ^ 2)
        ≤ η * t / log t ^ k * ((1 + log t) / (t * log t) ^ 2) :=
          mul_le_mul_of_nonneg_right (hθ t (mem_Ioi.mp ht).le) (by positivity)
      _ = _ := by field_simp
  · have hL : 0 < log x := log_pos hx
    rw [integral_const_mul, integral_add h₁ h₂, integral_Ioi_inv_mul_log_rpow hx (by linarith),
      integral_Ioi_inv_mul_log_rpow hx (by linarith), sub_add_cancel, sub_add_cancel,
      neg_div_neg_eq, neg_div_neg_eq, rpow_neg hL.le, rpow_neg hL.le, rpow_add_one hL.ne']

/-- **Mertens' second theorem from a bound for `θ`.** If `|θ(t) - t| ≤ η t / log^k t` for every
`t ≥ x`, where `x ≥ 2` and `k > 0`, then
`|∑_{p ≤ x} 1 / p - log log x - B| ≤ η (1 / k + (k + 2) / ((k + 1) log x)) / log^k x`, where `B` is
the Meissel–Mertens constant. -/
theorem abs_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_le {η k x : ℝ} (hk : 0 < k)
    (hx : 2 ≤ x) (hθ : ∀ t, x ≤ t → |θ t - t| ≤ η * t / log t ^ k) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - log (log x) - meisselMertensConstant| ≤
      η * (1 / k + (k + 2) / ((k + 1) * log x)) / log x ^ k := by
  have hx1 : 1 < x := one_lt_two.trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL : 0 < log x := log_pos hx1
  have hP : 0 < log x ^ k := rpow_pos_of_pos hL k
  -- The boundary term is at most `η / log^(k+1) x`.
  have hbound : |(θ x - x) / (x * log x)| ≤ η / (log x ^ k * log x) := by
    rw [abs_div, abs_of_pos (mul_pos hx0 hL), div_le_div_iff₀ (mul_pos hx0 hL) (mul_pos hP hL)]
    calc |θ x - x| * (log x ^ k * log x) ≤ η * x / log x ^ k * (log x ^ k * log x) :=
          mul_le_mul_of_nonneg_right (hθ x le_rfl) (by positivity)
      _ = η * (x * log x) := by field_simp
  rw [sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_eq hx]
  calc _ ≤ |(θ x - x) / (x * log x)| + |∫ t in Ioi x, (θ t - t) * (1 + log t) / (t * log t) ^ 2| :=
        abs_sub _ _
    _ ≤ η / (log x ^ k * log x) + η * ((log x ^ k * log x)⁻¹ / (k + 1) + (log x ^ k)⁻¹ / k) :=
        add_le_add hbound (abs_integral_Ioi_theta_sub_self_mul_le hk hx1 hθ)
    _ = _ := by
        field_simp
        ring

/-! ### Vanlalngaia's explicit second theorem of Mertens -/

/-- **Vanlalngaia's finite range**: his three bounds for the remainder
`∑_{p ≤ x} 1 / p - log log x - B` in Mertens' second theorem, `B` the Meissel–Mertens constant, on
the bounded range `x ≤ 89 967 803`. They are a computation (Vanlalngaia, *Explicit Mertens sums*,
Corollary 1); `TauCeti.VanlalngaiaRange.abs_sum_primesLE_inv_sub_log_log_sub_le` extends them to
every `x ≥ 2` from a bound for `θ`. -/
structure VanlalngaiaRange : Prop where
  /-- `|∑_{p ≤ x} 1 / p - log log x - B| ≤ 4 / log³ x` for `2 ≤ x ≤ 89 967 803`. -/
  abs_sum_sub_le_of_two_le : ∀ x : ℝ, 2 ≤ x → x ≤ 89967803 →
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - log (log x) - meisselMertensConstant| ≤
      4 / log x ^ 3
  /-- `|∑_{p ≤ x} 1 / p - log log x - B| ≤ 2.3 / log³ x` for `1000 ≤ x ≤ 89 967 803`. -/
  abs_sum_sub_le_of_1000_le : ∀ x : ℝ, 1000 ≤ x → x ≤ 89967803 →
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - log (log x) - meisselMertensConstant| ≤
      2.3 / log x ^ 3
  /-- `|∑_{p ≤ x} 1 / p - log log x - B| ≤ 1 / log³ x` for `24 284 ≤ x ≤ 89 967 803`. -/
  abs_sum_sub_le_of_24284_le : ∀ x : ℝ, 24284 ≤ x → x ≤ 89967803 →
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - log (log x) - meisselMertensConstant| ≤
      1 / log x ^ 3

/-- Beyond Vanlalngaia's finite range, the bound `|θ(t) - t| ≤ t / log³ t` gives
`|∑_{p ≤ x} 1 / p - log log x - B| ≤ 1 / log³ x`. -/
private theorem abs_sum_primesLE_inv_sub_log_log_sub_le_of_lt
    (hθ : ∀ t : ℝ, 89967803 ≤ t → |θ t - t| ≤ t / log t ^ 3) {x : ℝ} (hx : 89967803 < x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - log (log x) - meisselMertensConstant| ≤
      1 / log x ^ 3 := by
  -- `log x ≥ log 8 = 3 log 2 > 2`.
  have hL : 2 ≤ log x := by
    have h8 : log 8 ≤ log x := log_le_log (by norm_num) (by linarith)
    have : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow, Nat.cast_ofNat]
    linarith [log_two_gt_d9]
  have h := abs_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_le (η := 1) (k := 3)
    (x := x) (by norm_num) (by linarith) fun t ht ↦ by
      rw [one_mul, rpow_ofNat]
      exact hθ t (hx.le.trans ht)
  rw [rpow_ofNat] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (pow_pos (by linarith) 3).le)
  rw [one_mul, show ((3 : ℝ) + 2) / ((3 + 1) * log x) = 5 / (4 * log x) by norm_num]
  have : 5 / (4 * log x) ≤ 5 / 8 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

/-- **Vanlalngaia's explicit second theorem of Mertens.** Under the finite range
`TauCeti.VanlalngaiaRange` and the bound `|θ(t) - t| ≤ t / log³ t` for every `t ≥ 89 967 803`,
for every real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x - B| ≤ 4 / log³ x`, with `2.3` in place of `4` for `x ≥ 1000` and
`1` for `x ≥ 24 284`, where `B` is the Meissel–Mertens constant. -/
theorem VanlalngaiaRange.abs_sum_primesLE_inv_sub_log_log_sub_le (hV : VanlalngaiaRange)
    (hθ : ∀ t : ℝ, 89967803 ≤ t → |θ t - t| ≤ t / log t ^ 3) {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - log (log x) - meisselMertensConstant| ≤
        4 / log x ^ 3 ∧
      (1000 ≤ x →
        |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - log (log x) - meisselMertensConstant| ≤
          2.3 / log x ^ 3) ∧
      (24284 ≤ x →
        |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - log (log x) - meisselMertensConstant| ≤
          1 / log x ^ 3) := by
  rcases le_or_gt x 89967803 with h | h
  · exact ⟨hV.abs_sum_sub_le_of_two_le x hx h, fun h' ↦ hV.abs_sum_sub_le_of_1000_le x h' h,
      fun h' ↦ hV.abs_sum_sub_le_of_24284_le x h' h⟩
  have hP : 0 < log x ^ 3 := pow_pos (log_pos (by linarith)) 3
  have h1 := abs_sum_primesLE_inv_sub_log_log_sub_le_of_lt hθ h
  exact ⟨h1.trans (div_le_div_of_nonneg_right (by norm_num) hP.le),
    fun _ ↦ h1.trans (div_le_div_of_nonneg_right (by norm_num) hP.le), fun _ ↦ h1⟩

end TauCeti
