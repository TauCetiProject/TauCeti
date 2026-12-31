/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Geometric
import TauCeti.NumberTheory.Chebyshev.Integrability

/-!
# The exact remainder between `π` and `Li`, and the transfer of `θ`-bounds

For real `x > 1` the prime-counting function `π(x) = Nat.primeCounting ⌊x⌋₊` and the offset
logarithmic integral `Li x = ∫ t in 2..x, (log t)⁻¹` (`TauCeti.Real.logIntegral`) differ by an
exact expression in the error `θ(t) - t` of the Chebyshev function `θ = Chebyshev.theta`:

`π(x) - Li x = (θ(x) - x) / log x + ∫ t in 2..x, (θ(t) - t) / (t log² t) + 2 / log 2`.

It comes from subtracting the antiderivative identity
`Li x = x / log x - 2 / log 2 + ∫ t in 2..x, (log t ^ 2)⁻¹`
(`TauCeti.Real.logIntegral_eq_div_log_sub_add`) from Mathlib's Abel-summation formula
`π(x) = θ(x) / log x + ∫ t in 2..x, θ(t) / (t log² t)`
(`Chebyshev.primeCounting_eq_theta_div_log_add_integral`). It is the rational counterpart of the
number-field identity `TauCeti.primeCount_sub_mul_logIntegral_eq` at density `1`, stated directly
for Mathlib's `Nat.primeCounting` and `Chebyshev.theta`.

Every explicit bound for `θ` becomes an explicit bound for `π` through this identity, without
repeating the partial summation. The integrals it produces are estimated by the comparisons for the
weight `(t log² t)⁻¹` in `TauCeti/Analysis/SpecialFunctions/LogIntegral/Basic.lean`: a bound
`|θ(t) - t| ≤ t ε(t)` turns `∫ (θ(t) - t) / (t log² t)` into `∫ ε(t) / log² t`, and constant bounds
on the pieces of a partition turn it into increments of `x ↦ Li x - x / log x`
(`TauCeti.Real.abs_integral_div_mul_log_sq_le_sum`).

## Main results

* `Chebyshev.primeCounting_eq_theta_div_log_add_integral'`: Mathlib's Abel-summation formula for
  `π`, extended from `x ≥ 2` to every real `x`.
* `Chebyshev.primeCounting_sub_logIntegral_eq`: the exact remainder identity above.
* `Chebyshev.primeCounting_sub_logIntegral_sub_primeCounting_sub_logIntegral_eq`: its difference
  form between two points `x₀, x > 1`.
* `Chebyshev.primeCounting_sub_li_eq`,
  `Chebyshev.primeCounting_sub_li_sub_primeCounting_sub_li_eq`: the identity and its difference
  form for the unoffset logarithmic integral `li = Li + li 2` (`TauCeti.Real.li`).
* `Chebyshev.abs_primeCounting_sub_logIntegral_sub_div_log_le`: the combined-endpoint transfer,
  which keeps `π(x) - Li x` together with its boundary term `(θ(x) - x) / log x`.
* `Chebyshev.abs_primeCounting_sub_logIntegral_sub_div_log_le_const`: the
  combined-endpoint transfer with the remainder integral evaluated for constant relative error.
* `Chebyshev.abs_primeCounting_sub_logIntegral_le_combined`,
  `Chebyshev.abs_primeCounting_sub_logIntegral_le`: two-sided bounds for `|π(x) - Li x|`,
  keeping the initial endpoint terms together or estimating them separately.
* `Chebyshev.primeCounting_le_logIntegral_add`, `Chebyshev.logIntegral_add_sub_le_primeCounting`:
  the one-sided transfers from the base point `2`, where the constant `2 / log 2` of the identity
  is exact and no boundary term at a second point appears.
* `Chebyshev.abs_primeCounting_sub_li_sub_div_log_le`,
  `Chebyshev.abs_primeCounting_sub_li_sub_div_log_le_const`,
  `Chebyshev.abs_primeCounting_sub_li_le_combined`, `Chebyshev.abs_primeCounting_sub_li_le`,
  `Chebyshev.primeCounting_le_li_sub_add`, `Chebyshev.li_sub_add_sub_le_primeCounting`: the same
  transfers with `li` in place of `Li`.

## References

* J. B. Rosser, L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
  Illinois J. Math. 6 (1962), (4.17).
* D. J. Platt, T. S. Trudgian, *The error term in the prime number theorem*, Math. Comp. 90
  (2021), §5 (the one-sided transfers from `2`).
* A. Fiori, H. Kadiri, J. Swidinsky, *Sharper bounds for the error term in the prime number
  theorem*, Res. Number Theory 9 (2023), article 63, (30) (the combined-endpoint transfer).
* T. S. Trudgian, *Updating the error term in the prime number theorem*, Ramanujan J. 39 (2016)
  (the identity in the normalisation of `li`).
* J. Büthe, *An analytic method for bounding ψ(x)*, Math. Comp. 87 (2018), (6.17) (the difference
  form with `li`).
-/

public section

open MeasureTheory Set
open scoped Chebyshev Nat.Prime

namespace Chebyshev

open TauCeti.Real (logIntegral li li_eq_logIntegral_add_li_two intervalIntegrable_div_mul_log_sq
  intervalIntegrable_logIntegral_div integral_logIntegral_div logIntegral_two
  integral_div_mul_log_sq_eq_sub_add
  integral_inv_log_sq_eq_logIntegral_sub_div_log_sub integral_div_mul_log_sq_le_integral_div_log_sq
  neg_integral_div_log_sq_le_integral_div_mul_log_sq
  abs_integral_div_mul_log_sq_le_integral_div_log_sq)

/-- The error `θ(t) - t` of the Chebyshev function is interval integrable: `θ` is monotone and the
identity is continuous. -/
theorem intervalIntegrable_theta_sub_id (a b : ℝ) :
    IntervalIntegrable (fun t ↦ θ t - t) volume a b :=
  theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)

/-- Mathlib's Abel-summation formula `Chebyshev.primeCounting_eq_theta_div_log_add_integral`,
`π(x) = θ(x) / log x + ∫ t in 2..x, θ(t) / (t log² t)`, holds for every real `x`: for `x < 2` both
`π(x)` and `θ(x)` vanish, and so does `θ` on `(x, 2)`. -/
theorem primeCounting_eq_theta_div_log_add_integral' (x : ℝ) :
    (π ⌊x⌋₊ : ℝ) = θ x / Real.log x + ∫ t in (2 : ℝ)..x, θ t / (t * Real.log t ^ 2) := by
  rcases le_or_gt 2 x with h2 | h2
  · exact primeCounting_eq_theta_div_log_add_integral h2
  have hπ : π ⌊x⌋₊ = 0 := Nat.primeCounting_eq_zero_iff.mpr <|
    Nat.lt_succ_iff.mp <| (Nat.floor_lt' two_ne_zero).mpr (by exact_mod_cast h2)
  have hint : ∫ t in (2 : ℝ)..x, θ t / (t * Real.log t ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
    filter_upwards [volume.ae_ne 2] with t ht htI
    rw [uIoc_of_ge h2.le] at htI
    rw [theta_eq_zero_of_lt_two (lt_of_le_of_ne htI.2 ht), zero_div]
  simp [hπ, theta_eq_zero_of_lt_two h2, hint]

/-- **The exact remainder between `π` and `Li`.**  For `x > 1`,
`π(x) - Li x = (θ(x) - x) / log x + ∫ t in 2..x, (θ(t) - t) / (t log² t) + 2 / log 2`.

The constant `2 / log 2` comes from the base point `2` of `Li`. -/
theorem primeCounting_sub_logIntegral_eq {x : ℝ} (hx : 1 < x) :
    (π ⌊x⌋₊ : ℝ) - logIntegral x =
      (θ x - x) / Real.log x + (∫ t in (2 : ℝ)..x, (θ t - t) / (t * Real.log t ^ 2)) +
        2 / Real.log 2 := by
  have hsplit := integral_div_mul_log_sq_eq_sub_add 1 one_lt_two hx theta_mono.intervalIntegrable
  simp only [one_mul] at hsplit
  have hLi := integral_inv_log_sq_eq_logIntegral_sub_div_log_sub one_lt_two hx
  rw [TauCeti.Real.logIntegral_two] at hLi
  rw [primeCounting_eq_theta_div_log_add_integral' x, hsplit, hLi, sub_div]
  ring

/-- **The difference form of the remainder identity.**  For `x₀, x > 1`,
`(π(x) - Li x) - (π(x₀) - Li x₀)` equals
`(θ(x) - x) / log x - (θ(x₀) - x₀) / log x₀ + ∫ t in x₀..x, (θ(t) - t) / (t log² t)`. -/
theorem primeCounting_sub_logIntegral_sub_primeCounting_sub_logIntegral_eq {x₀ x : ℝ}
    (hx₀ : 1 < x₀) (hx : 1 < x) :
    ((π ⌊x⌋₊ : ℝ) - logIntegral x) - ((π ⌊x₀⌋₊ : ℝ) - logIntegral x₀) =
      (θ x - x) / Real.log x - (θ x₀ - x₀) / Real.log x₀ +
        ∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2) := by
  rw [primeCounting_sub_logIntegral_eq hx, primeCounting_sub_logIntegral_eq hx₀,
    ← intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_div_mul_log_sq one_lt_two hx (intervalIntegrable_theta_sub_id 2 x))
      (intervalIntegrable_div_mul_log_sq one_lt_two hx₀ (intervalIntegrable_theta_sub_id 2 x₀))]
  ring

/-- **The exact remainder between `π` and `li`.**  For `x > 1`,
`π(x) - li x = (θ(x) - x) / log x + ∫ t in 2..x, (θ(t) - t) / (t log² t) + 2 / log 2 - li 2`.

This is `Chebyshev.primeCounting_sub_logIntegral_eq` in the normalisation `li x = Li x + li 2`
of the unoffset logarithmic integral `TauCeti.Real.li`. -/
theorem primeCounting_sub_li_eq {x : ℝ} (hx : 1 < x) :
    (π ⌊x⌋₊ : ℝ) - li x =
      (θ x - x) / Real.log x + (∫ t in (2 : ℝ)..x, (θ t - t) / (t * Real.log t ^ 2)) +
        2 / Real.log 2 - li 2 := by
  rw [li_eq_logIntegral_add_li_two hx, ← primeCounting_sub_logIntegral_eq hx]
  ring

/-- **The difference form of the remainder identity with `li`.**  For `x₀, x > 1`,
`(π(x) - li x) - (π(x₀) - li x₀)` equals
`(θ(x) - x) / log x - (θ(x₀) - x₀) / log x₀ + ∫ t in x₀..x, (θ(t) - t) / (t log² t)`, the same
right side as for `Li`, since `li - Li` is constant on `(1, ∞)`. -/
theorem primeCounting_sub_li_sub_primeCounting_sub_li_eq {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : 1 < x) :
    ((π ⌊x⌋₊ : ℝ) - li x) - ((π ⌊x₀⌋₊ : ℝ) - li x₀) =
      (θ x - x) / Real.log x - (θ x₀ - x₀) / Real.log x₀ +
        ∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2) := by
  rw [li_eq_logIntegral_add_li_two hx, li_eq_logIntegral_add_li_two hx₀,
    ← primeCounting_sub_logIntegral_sub_primeCounting_sub_logIntegral_eq hx₀ hx]
  ring

/-- **The combined-endpoint transfer of a `θ`-bound.**  If `|θ(t) - t| ≤ t ε(t)` on `[x₀, x]` with
`1 < x₀ ≤ x`, then the absolute value of `π(x) - Li x - (θ(x) - x) / log x` is at most its value at
`x₀` plus `∫ t in x₀..x, ε(t) / log² t`.

Keeping `π - Li` together with its boundary term avoids bounding the two separately, which is
sharper than `Chebyshev.abs_primeCounting_sub_logIntegral_le` when they nearly cancel. -/
theorem abs_primeCounting_sub_logIntegral_sub_div_log_le {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) (hε : IntervalIntegrable ε volume x₀ x)
    (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x - (θ x - x) / Real.log x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - logIntegral x₀ - (θ x₀ - x₀) / Real.log x₀| +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hdiff :=
    primeCounting_sub_logIntegral_sub_primeCounting_sub_logIntegral_eq hx₀ (hx₀.trans_le hx₀x)
  have hint := abs_integral_div_mul_log_sq_le_integral_div_log_sq hx₀ hx₀x hε h
  rw [show (π ⌊x⌋₊ : ℝ) - logIntegral x - (θ x - x) / Real.log x =
      ((π ⌊x₀⌋₊ : ℝ) - logIntegral x₀ - (θ x₀ - x₀) / Real.log x₀) +
        ∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2) by linarith]
  exact (abs_add_le _ _).trans (add_le_add_right hint _)

/-- For a constant relative `θ`-error, the combined-endpoint transfer has an explicit remainder:
`ε` times the increment of `t ↦ Li t - t / log t`. -/
theorem abs_primeCounting_sub_logIntegral_sub_div_log_le_const {ε x₀ x : ℝ}
    (hx₀ : 1 < x₀) (hx₀x : x₀ ≤ x) (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x - (θ x - x) / Real.log x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - logIntegral x₀ - (θ x₀ - x₀) / Real.log x₀| +
        ε * (logIntegral x - x / Real.log x - (logIntegral x₀ - x₀ / Real.log x₀)) := by
  have hcomb := abs_primeCounting_sub_logIntegral_sub_div_log_le (ε := fun _ ↦ ε)
    hx₀ hx₀x intervalIntegrable_const h
  simpa only [div_eq_mul_inv ε, intervalIntegral.integral_const_mul,
    integral_inv_log_sq_eq_logIntegral_sub_div_log_sub hx₀ (hx₀.trans_le hx₀x)] using hcomb

/-- A pointwise bound `|θ(x) - x| ≤ x ε(x)` bounds the boundary term of the remainder identity. -/
private theorem abs_theta_sub_div_log_le {ε : ℝ → ℝ} {x : ℝ} (hx : 1 < x)
    (h : |θ x - x| ≤ x * ε x) : |(θ x - x) / Real.log x| ≤ x * ε x / Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [abs_div, abs_of_pos hlog]
  exact div_le_div_of_nonneg_right h hlog.le

/-- A two-sided bound for `π(x) - Li x` that keeps the initial prime-counting and `θ` errors
inside a single absolute value, allowing them to cancel. -/
theorem abs_primeCounting_sub_logIntegral_le_combined {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) (hε : IntervalIntegrable ε volume x₀ x)
    (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - logIntegral x₀ - (θ x₀ - x₀) / Real.log x₀| + x * ε x / Real.log x +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hcomb := abs_primeCounting_sub_logIntegral_sub_div_log_le hx₀ hx₀x hε h
  have hbx := abs_theta_sub_div_log_le (hx₀.trans_le hx₀x) (h x ⟨hx₀x, le_rfl⟩)
  have htri := abs_sub_abs_le_abs_sub ((π ⌊x⌋₊ : ℝ) - logIntegral x) ((θ x - x) / Real.log x)
  linarith

/-- **The transfer of a `θ`-bound to `π`.**  If `|θ(t) - t| ≤ t ε(t)` on `[x₀, x]` with
`1 < x₀ ≤ x`, then `|π(x) - Li x|` is at most
`|π(x₀) - Li x₀| + x ε(x) / log x + x₀ ε(x₀) / log x₀ + ∫ t in x₀..x, ε(t) / log² t`.

For a constant `ε`, the integral is `ε` times the increment of `t ↦ Li t - t / log t` from `x₀` to
`x` (`TauCeti.Real.integral_inv_log_sq_eq_logIntegral_sub_div_log_sub`). -/
theorem abs_primeCounting_sub_logIntegral_le {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) (hε : IntervalIntegrable ε volume x₀ x)
    (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - logIntegral x₀| + x * ε x / Real.log x + x₀ * ε x₀ / Real.log x₀ +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hcomb := abs_primeCounting_sub_logIntegral_le_combined hx₀ hx₀x hε h
  have hbx₀ := abs_theta_sub_div_log_le hx₀ (h x₀ ⟨le_rfl, hx₀x⟩)
  have htri := abs_sub ((π ⌊x₀⌋₊ : ℝ) - logIntegral x₀) ((θ x₀ - x₀) / Real.log x₀)
  linarith

/-- **The one-sided upper transfer from `2`.**  If `θ(t) - t ≤ t ε(t)` on `[2, x]`, then
`π(x) ≤ Li x + 2 / log 2 + x ε(x) / log x + ∫ t in 2..x, ε(t) / log² t`.

The constant `2 / log 2` of the remainder identity is exact, so no boundary term at a second point
appears; `Li x + 2 / log 2 = x / log x + ∫ t in 2..x, (log t ^ 2)⁻¹` by
`TauCeti.Real.logIntegral_eq_div_log_sub_add`. -/
theorem primeCounting_le_logIntegral_add {ε : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (hε : IntervalIntegrable ε volume 2 x) (h : ∀ t ∈ Icc 2 x, θ t - t ≤ t * ε t) :
    (π ⌊x⌋₊ : ℝ) ≤
      logIntegral x + 2 / Real.log 2 + x * ε x / Real.log x +
        ∫ t in (2 : ℝ)..x, ε t / Real.log t ^ 2 := by
  have hid := primeCounting_sub_logIntegral_eq (one_lt_two.trans_le hx)
  have hint := integral_div_mul_log_sq_le_integral_div_log_sq one_lt_two hx
    (intervalIntegrable_theta_sub_id 2 x) hε h
  have hb : (θ x - x) / Real.log x ≤ x * ε x / Real.log x :=
    div_le_div_of_nonneg_right (h x ⟨hx, le_rfl⟩) (Real.log_pos (by linarith)).le
  linarith

/-- **The one-sided lower transfer from `2`.**  If `-(t ε(t)) ≤ θ(t) - t` on `[2, x]`, then
`Li x + 2 / log 2 - x ε(x) / log x - ∫ t in 2..x, ε(t) / log² t ≤ π(x)`. -/
theorem logIntegral_add_sub_le_primeCounting {ε : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (hε : IntervalIntegrable ε volume 2 x) (h : ∀ t ∈ Icc 2 x, -(t * ε t) ≤ θ t - t) :
    logIntegral x + 2 / Real.log 2 - x * ε x / Real.log x -
        ∫ t in (2 : ℝ)..x, ε t / Real.log t ^ 2 ≤ (π ⌊x⌋₊ : ℝ) := by
  have hid := primeCounting_sub_logIntegral_eq (one_lt_two.trans_le hx)
  have hint := neg_integral_div_log_sq_le_integral_div_mul_log_sq one_lt_two hx
    (intervalIntegrable_theta_sub_id 2 x) hε h
  have hb : -(x * ε x) / Real.log x ≤ (θ x - x) / Real.log x :=
    div_le_div_of_nonneg_right (h x ⟨hx, le_rfl⟩) (Real.log_pos (by linarith)).le
  rw [neg_div] at hb
  linarith

/-! ### The transfers with `li`

Since `li x = Li x + li 2` on `(1, ∞)`, the difference form is the same for `li` as for `Li`, and
the transfers above hold verbatim with `li` in place of `Li`. -/

/-- **The combined-endpoint transfer with `li`.**  If `|θ(t) - t| ≤ t ε(t)` on `[x₀, x]` with
`1 < x₀ ≤ x`, then the absolute value of `π(x) - li x - (θ(x) - x) / log x` is at most its value at
`x₀` plus `∫ t in x₀..x, ε(t) / log² t`. -/
theorem abs_primeCounting_sub_li_sub_div_log_le {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) (hε : IntervalIntegrable ε volume x₀ x)
    (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - li x - (θ x - x) / Real.log x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - li x₀ - (θ x₀ - x₀) / Real.log x₀| +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hdiff := primeCounting_sub_li_sub_primeCounting_sub_li_eq hx₀ (hx₀.trans_le hx₀x)
  have hint := abs_integral_div_mul_log_sq_le_integral_div_log_sq hx₀ hx₀x hε h
  rw [show (π ⌊x⌋₊ : ℝ) - li x - (θ x - x) / Real.log x =
      ((π ⌊x₀⌋₊ : ℝ) - li x₀ - (θ x₀ - x₀) / Real.log x₀) +
        ∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2) by linarith]
  exact (abs_add_le _ _).trans (add_le_add_right hint _)

/-- For a constant relative `θ`-error, the combined-endpoint transfer with `li` has an explicit
remainder: `ε` times the increment of `t ↦ li t - t / log t`. -/
theorem abs_primeCounting_sub_li_sub_div_log_le_const {ε x₀ x : ℝ}
    (hx₀ : 1 < x₀) (hx₀x : x₀ ≤ x) (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε) :
    |(π ⌊x⌋₊ : ℝ) - li x - (θ x - x) / Real.log x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - li x₀ - (θ x₀ - x₀) / Real.log x₀| +
        ε * (li x - x / Real.log x - (li x₀ - x₀ / Real.log x₀)) := by
  have hcomb := abs_primeCounting_sub_li_sub_div_log_le (ε := fun _ ↦ ε)
    hx₀ hx₀x intervalIntegrable_const h
  simp only [div_eq_mul_inv ε, intervalIntegral.integral_const_mul,
    integral_inv_log_sq_eq_logIntegral_sub_div_log_sub hx₀ (hx₀.trans_le hx₀x)] at hcomb
  convert hcomb using 3
  rw [li_eq_logIntegral_add_li_two (hx₀.trans_le hx₀x), li_eq_logIntegral_add_li_two hx₀]
  ring

/-- A two-sided bound for `π(x) - li x` that keeps the initial prime-counting and `θ` errors
inside a single absolute value, allowing them to cancel. -/
theorem abs_primeCounting_sub_li_le_combined {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) (hε : IntervalIntegrable ε volume x₀ x)
    (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - li x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - li x₀ - (θ x₀ - x₀) / Real.log x₀| + x * ε x / Real.log x +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hcomb := abs_primeCounting_sub_li_sub_div_log_le hx₀ hx₀x hε h
  have hbx := abs_theta_sub_div_log_le (hx₀.trans_le hx₀x) (h x ⟨hx₀x, le_rfl⟩)
  have htri := abs_sub_abs_le_abs_sub ((π ⌊x⌋₊ : ℝ) - li x) ((θ x - x) / Real.log x)
  linarith

/-- **The transfer of a `θ`-bound to `π` with `li`.**  If `|θ(t) - t| ≤ t ε(t)` on `[x₀, x]` with
`1 < x₀ ≤ x`, then `|π(x) - li x|` is at most
`|π(x₀) - li x₀| + x ε(x) / log x + x₀ ε(x₀) / log x₀ + ∫ t in x₀..x, ε(t) / log² t`. -/
theorem abs_primeCounting_sub_li_le {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) (hε : IntervalIntegrable ε volume x₀ x)
    (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - li x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - li x₀| + x * ε x / Real.log x + x₀ * ε x₀ / Real.log x₀ +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hcomb := abs_primeCounting_sub_li_le_combined hx₀ hx₀x hε h
  have hbx₀ := abs_theta_sub_div_log_le hx₀ (h x₀ ⟨le_rfl, hx₀x⟩)
  have htri := abs_sub ((π ⌊x₀⌋₊ : ℝ) - li x₀) ((θ x₀ - x₀) / Real.log x₀)
  linarith

/-- **The one-sided upper transfer from `2` with `li`.**  If `θ(t) - t ≤ t ε(t)` on `[2, x]`, then
`π(x) ≤ li x - li 2 + 2 / log 2 + x ε(x) / log x + ∫ t in 2..x, ε(t) / log² t`. -/
theorem primeCounting_le_li_sub_add {ε : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (hε : IntervalIntegrable ε volume 2 x) (h : ∀ t ∈ Icc 2 x, θ t - t ≤ t * ε t) :
    (π ⌊x⌋₊ : ℝ) ≤
      li x - li 2 + 2 / Real.log 2 + x * ε x / Real.log x +
        ∫ t in (2 : ℝ)..x, ε t / Real.log t ^ 2 := by
  rw [li_eq_logIntegral_add_li_two (one_lt_two.trans_le hx), add_sub_cancel_right]
  exact primeCounting_le_logIntegral_add hx hε h

/-- **The one-sided lower transfer from `2` with `li`.**  If `-(t ε(t)) ≤ θ(t) - t` on `[2, x]`,
then `li x - li 2 + 2 / log 2 - x ε(x) / log x - ∫ t in 2..x, ε(t) / log² t ≤ π(x)`. -/
theorem li_sub_add_sub_le_primeCounting {ε : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (hε : IntervalIntegrable ε volume 2 x) (h : ∀ t ∈ Icc 2 x, -(t * ε t) ≤ θ t - t) :
    li x - li 2 + 2 / Real.log 2 - x * ε x / Real.log x -
        ∫ t in (2 : ℝ)..x, ε t / Real.log t ^ 2 ≤ (π ⌊x⌋₊ : ℝ) := by
  rw [li_eq_logIntegral_add_li_two (one_lt_two.trans_le hx), add_sub_cancel_right]
  exact logIntegral_add_sub_le_primeCounting hx hε h

/-- The reverse Abel identity also holds to the left of two. There the
prime-counting integrand vanishes away from the endpoint. -/
theorem theta_eq_primeCounting_mul_log_sub_integral' (x : ℝ) :
    θ x = (π ⌊x⌋₊ : ℝ) * Real.log x - ∫ t in 2..x, (π ⌊t⌋₊ : ℝ) / t := by
  rcases le_or_gt 2 x with h | h
  · exact theta_eq_primeCounting_mul_log_sub_integral h
  have hp (t : ℝ) (ht : t < 2) : π ⌊t⌋₊ = 0 := Nat.primeCounting_eq_zero_iff.mpr <|
    Nat.lt_succ_iff.mp <| (Nat.floor_lt' two_ne_zero).mpr (by exact_mod_cast ht)
  rw [theta_eq_zero_of_lt_two h, hp _ h, Nat.cast_zero, zero_mul,
    intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero,
    sub_zero]
  filter_upwards [volume.ae_ne 2] with t ht htI
  rw [uIoc_of_ge h.le] at htI
  rw [hp _ (lt_of_le_of_ne htI.2 ht), Nat.cast_zero, zero_div]

/-- Partial summation for the error in `θ`, with the lower endpoint term for `Li(2) = 0`. -/
theorem theta_sub_self_eq_primeCounting_sub_logIntegral_mul_log_sub_integral {x : ℝ}
    (hx : 1 < x) :
    θ x - x = ((π ⌊x⌋₊ : ℝ) - logIntegral x) * Real.log x -
      (∫ t in 2..x, ((π ⌊t⌋₊ : ℝ) - logIntegral t) / t) - 2 := by
  simp only [sub_div]
  rw [intervalIntegral.integral_sub (intervalIntegrable_primeCounting_div 2 x)
    (intervalIntegrable_logIntegral_div one_lt_two hx), integral_logIntegral_div one_lt_two hx,
    logIntegral_two, theta_eq_primeCounting_mul_log_sub_integral']
  ring

/-- A single error hypothesis bounds the boundary and integral terms
in the Abel identity for the prime-counting error. -/
theorem theta_error_abel_bounds {t M : ℝ} (ht : 1 < t)
    (h : |θ t - t| ≤ M * Real.log t ^ 2) :
    |(θ t - t) / Real.log t| ≤ M * Real.log t ∧
      |(θ t - t) / (t * Real.log t ^ 2)| ≤ M / t := by
  have hl := Real.log_pos ht
  have ht₀ := zero_lt_one.trans ht
  constructor
  · rwa [abs_div, abs_of_pos hl, div_le_iff₀ hl, mul_assoc, ← pow_two]
  · rwa [abs_div, abs_of_pos (show 0 < t * Real.log t ^ 2 by positivity),
      div_le_iff₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ ht₀.ne']

/-- A uniform error for `θ` over a finite interval gives a bound at the right endpoint.
The additive constant comes from the normalization of `Li` at two. -/
theorem abs_primeCounting_sub_logIntegral_le_of_abs_theta_sub_self_le {x M : ℝ} (hx : 2 ≤ x)
    (h : ∀ t ∈ Icc 2 x, |θ t - t| ≤ M * Real.log t ^ 2) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x| ≤ 2 * M * Real.log x + 2 / Real.log 2 := by
  have hx₁ := one_lt_two.trans_le hx
  have hb := (theta_error_abel_bounds hx₁ (h x ⟨hx, le_rfl⟩)).1
  have hi : |∫ t in 2..x, (θ t - t) / (t * Real.log t ^ 2)| ≤ M * Real.log x := by
    rw [← Real.norm_eq_abs]
    refine TauCeti.intervalIntegral.norm_integral_le_mul_log one_lt_two.le hx fun t ht ↦ ?_
    rw [Real.norm_eq_abs]
    exact (theta_error_abel_bounds (one_lt_two.trans_le ht.1) (h t ht)).2
  rw [primeCounting_sub_logIntegral_eq hx₁]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos (div_pos two_pos (Real.log_pos one_lt_two)), two_mul, add_mul]
  exact add_le_add_left ((abs_add_le _ _).trans (add_le_add hb hi)) _

open Asymptotics Filter in
/-- Changing from `Li` to `li` preserves any error bound that absorbs constants. -/
theorem primeCounting_sub_logIntegral_isBigO_iff_sub_li {g : ℝ → ℝ}
    (hg : (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] g) :
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - logIntegral x) =O[atTop] g ↔
    (fun x ↦ (π ⌊x⌋₊ : ℝ) - li x) =O[atTop] g := by
  apply IsBigO.congr_of_sub
  refine ((isBigO_const_const (li 2) one_ne_zero atTop).trans hg).congr' ?_
    (EventuallyEq.refl _ _)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [li_eq_logIntegral_add_li_two hx, sub_sub_sub_cancel_left, add_sub_cancel_left]

end Chebyshev
