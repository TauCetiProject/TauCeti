/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.Complex.Log.NearZero
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Gamma.SpecialValues
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# The zero-balanced logarithmic hypergeometric series

For the zero-balanced parameters `(a, a; 2a)`, where `c - a - b = 0`, the Gauss function
`₂F₁(a, a; 2a; z)` has a logarithmic singularity at `z = 1`. Writing `z = 1 - x`, its analytic
continuation near `x = 0` is (DLMF 15.8.10 at `m = 0`, `b = a`)

`₂F₁(a, a; 2a; 1 - x) = Γ(2a) / Γ(a)² ∑ₖ (a)ₖ² / (k!)² xᵏ (-log x + 2 (ψ(k + 1) - ψ(k + a)))`,

with `ψ` the digamma function, whenever `2a` is not a nonpositive integer. This file defines the
right-hand side with the principal logarithm, as `TauCeti.zeroBalancedSeries a x`, with `k`-th term
`TauCeti.zeroBalancedTerm a x k`, and develops its analytic properties for every complex `a`.
Outside the unit disc the sum is a junk value. The identity with the native Gauss series itself is
proved in `TauCeti.Analysis.SpecialFunctions.Hypergeometric.ZeroBalanced.Connection`.

Inside the unit disc the series converges, and it splits as
`Γ(2a) / Γ(a)² (-log x · ₂F₁(a, a; 1; x) + ∑ₖ (a)ₖ² / (k!)² · 2 (ψ(k + 1) - ψ(k + a)) xᵏ)`.
The second series has radius of convergence at least `1`, because `ψ(k + 1) - ψ(k + a)` grows at
most linearly in `k`. Hence the zero-balanced series is analytic on the unit disc slit along the
closed negative real axis, where the principal logarithm is analytic. Its `k = 0` term is
`-log x - 2γ - 2ψ(a)`, by `ψ(1) = -γ`, and after removing the logarithmic singularity
`-Γ(2a) / Γ(a)² · log x`, the series tends to `Γ(2a) / Γ(a)² (-2γ - 2ψ(a))` at `x = 0`. These
are the analytic facts against which the native series `₂F₁(a, a; 2a; 1 - x)` is matched near
`x = 0`, and from which the cusp asymptotics of ratios of zero-balanced series are read off. For
fixed `x` in the unit disc the series is also analytic in `a` wherever `2a` is not a nonpositive
integer, which extends that matching from real parameters to complex ones.

For those asymptotics the terms of index `k ≥ 1` are bounded uniformly in a real parameter
`a ∈ [0, 1]`. There `|(a)ₖ / k!| ≤ 1` and `0 ≤ ψ(k + 1) - ψ(k + a) ≤ 1`, so their sum is at most
`‖x‖ / (1 - ‖x‖) · (‖log x‖ + 2)`. Both factors are also Lipschitz in `a`, the Pochhammer quotient
with constant `k` and digamma with constant `ψ′(1) = π² / 6`, so the sums at two parameters `a` and
`b` differ by at most `2 (‖log x‖ + 4) |a - b| ‖x‖ / (1 - ‖x‖)²`. For `‖x‖` bounded away from `1`
both bounds are `O(‖x‖ (1 + ‖log x‖))`, the second with the extra factor `|a - b|`; this is what
separates two zero-balanced series whose parameters are close.

## Main definitions

* `TauCeti.zeroBalancedTerm a x k`: the term `(a)ₖ² / (k!)² xᵏ (-log x + 2 (ψ(k + 1) - ψ(k + a)))`.
* `TauCeti.zeroBalancedSeries a x`: `Γ(2a) / Γ(a)²` times the sum of these terms.

## Main results

* `TauCeti.summable_zeroBalancedTerm`: the terms are summable for `‖x‖ < 1`.
* `TauCeti.zeroBalancedSeries_eq_neg_log_mul_add_tsum`: the splitting into the logarithmic part
  `-log x · ₂F₁(a, a; 1; x)` and a power series.
* `TauCeti.zeroBalancedTerm_zero`, `TauCeti.zeroBalancedSeries_eq_add_tsum`: the constant term
  `-log x - 2γ - 2ψ(a)`, and the series as that term plus the sum over `k ≥ 1`.
* `TauCeti.analyticOnNhd_zeroBalancedSeries`: analyticity on `slitPlane ∩ ball 0 1`.
* `TauCeti.continuousWithinAt_zeroBalancedSeries`: continuity from the closed upper half-plane at
  every nonzero point of the unit disc, including the negative real axis.
* `TauCeti.tendsto_zeroBalancedSeries_add_log`: the limit at `x = 0` after removing the
  logarithmic singularity.
* `TauCeti.tendsto_zeroBalancedSeries_div_log`: the series is asymptotic to
  `-Γ(2a) / Γ(a)² · log x` as `x → 0`.
* `TauCeti.analyticOnNhd_zeroBalancedSeries_left`: analyticity in `a` away from the `a` with
  `2a ∈ -ℕ`, for fixed `x` in the unit disc.
* `TauCeti.norm_tsum_zeroBalancedTerm_succ_le`: for `a ∈ [0, 1]`, the sum over `k ≥ 1` is at most
  `‖x‖ / (1 - ‖x‖) · (‖log x‖ + 2)`.
* `TauCeti.norm_tsum_zeroBalancedTerm_succ_sub_le`: for `a, b ∈ [0, 1]`, the sums over `k ≥ 1`
  differ by at most `2 (‖log x‖ + 4) |a - b| ‖x‖ / (1 - ‖x‖)²`.

## References

* [NIST DLMF, equation 15.8.10](https://dlmf.nist.gov/15.8.E10), with the normalization of
  [15.2.2](https://dlmf.nist.gov/15.2.E2).
* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.,
  Lemma 5.1.20, and Lemma 5.2.9 for the uniform bounds on the terms of index `k ≥ 1`.
-/

public section

open Complex Filter Metric Set Topology
open scoped ENNReal Nat NNReal

namespace TauCeti

/-- The `k`-th term `(a)ₖ² / (k!)² xᵏ (-log x + 2 (ψ(k + 1) - ψ(k + a)))` of the zero-balanced
logarithmic series, with the principal logarithm and the native digamma function. -/
noncomputable def zeroBalancedTerm (a x : ℂ) (k : ℕ) : ℂ :=
  (Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2) * x ^ k *
    (-Complex.log x + 2 * (digamma (k + 1) - digamma (k + a)))

/-- The defining formula of `TauCeti.zeroBalancedTerm`. -/
theorem zeroBalancedTerm_def (a x : ℂ) (k : ℕ) :
    zeroBalancedTerm a x k =
      (Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2) * x ^ k *
        (-Complex.log x + 2 * (digamma (k + 1) - digamma (k + a))) := (rfl)

/-- The zero-balanced logarithmic series
`Γ(2a) / Γ(a)² ∑ₖ (a)ₖ² / (k!)² xᵏ (-log x + 2 (ψ(k + 1) - ψ(k + a)))`. By DLMF 15.8.10 it is the
continuation of `₂F₁(a, a; 2a; 1 - x)` near `x = 0` when `2a` is not a nonpositive integer. It
uses the principal logarithm, so on the negative real axis it takes the limit from the upper
half-plane. Outside the unit disc the sum is a junk value. -/
noncomputable def zeroBalancedSeries (a x : ℂ) : ℂ :=
  Gamma (2 * a) / Gamma a ^ 2 * ∑' k : ℕ, zeroBalancedTerm a x k

/-- The defining formula of `TauCeti.zeroBalancedSeries`. -/
theorem zeroBalancedSeries_def (a x : ℂ) :
    zeroBalancedSeries a x = Gamma (2 * a) / Gamma a ^ 2 * ∑' k : ℕ, zeroBalancedTerm a x k :=
  (rfl)

/-- The term `k = 0` of the zero-balanced series is `-log x - 2γ - 2ψ(a)`, since `ψ(1) = -γ`. -/
@[simp]
theorem zeroBalancedTerm_zero (a x : ℂ) :
    zeroBalancedTerm a x 0 =
      -Complex.log x - 2 * Real.eulerMascheroniConstant - 2 * digamma a := by
  simp only [zeroBalancedTerm_def, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero,
    Nat.cast_one, one_pow, div_one, pow_zero, one_mul, Nat.cast_zero, zero_add, digamma_one]
  ring

/-- At `x = 0` only the term `k = 0` survives. -/
@[simp]
theorem tsum_zeroBalancedTerm_zero_right (a : ℂ) :
    ∑' k : ℕ, zeroBalancedTerm a 0 k = zeroBalancedTerm a 0 0 :=
  tsum_eq_single 0 fun k hk ↦ by simp [zeroBalancedTerm_def, hk]

/-! ### The power-series part -/

/-- The squared Pochhammer coefficient `(a)ₖ² / (k!)²` is the Gauss coefficient of
`₂F₁(a, a; 1; ·)`. -/
private theorem eval_ascPochhammer_sq_div_eq (a : ℂ) (k : ℕ) :
    (Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2) =
      ordinaryHypergeometricCoefficient a a 1 k := by
  rw [ordinaryHypergeometricCoefficient_eq_div, ascPochhammer_eval_one]
  ring

/-- The coefficients `(a)ₖ² / (k!)² · 2 (ψ(k + 1) - ψ(k + a))` of the power-series part. -/
private noncomputable def digammaCoeff (a : ℂ) (k : ℕ) : ℂ :=
  ordinaryHypergeometricCoefficient a a 1 k * (2 * (digamma (k + 1) - digamma (k + a)))

/-- Each term splits into the logarithmic part and the power-series part. -/
private theorem zeroBalancedTerm_eq (a x : ℂ) (k : ℕ) :
    zeroBalancedTerm a x k =
      -Complex.log x * (ordinaryHypergeometricCoefficient a a 1 k * x ^ k) +
        digammaCoeff a k * x ^ k := by
  rw [zeroBalancedTerm_def, eval_ascPochhammer_sq_div_eq, digammaCoeff]
  ring

/-- Where `k + a` lies in the half-plane `1 ≤ re`, the digamma factor `2 (ψ(k + 1) - ψ(k + a))` is
at most linear in `k` and `‖a‖`. -/
private theorem norm_two_mul_digamma_sub_le_of_one_le_re {a : ℂ} {k : ℕ}
    (h : 1 ≤ ((k : ℂ) + a).re) :
    ‖2 * (digamma (k + 1) - digamma (k + a))‖ ≤
      4 * k + (2 * ‖a‖ + 2 + 4 * (5 + Real.pi / 2)) := by
  -- Far to the right, `ψ(s)` is at most logarithmic, hence linear, in `‖s‖`.
  have hdig {s : ℂ} (hs : 1 ≤ s.re) : ‖digamma s‖ ≤ ‖s‖ + (5 + Real.pi / 2) :=
    (norm_digamma_le_log_norm_add_const (zero_le_one.trans hs) (hs.trans (re_le_norm s))).trans
      (by linarith [Real.log_le_self (norm_nonneg s)])
  have h1 : 1 ≤ ((k : ℂ) + 1).re := by simp
  have hn1 : ‖(k : ℂ) + 1‖ = k + 1 := by norm_cast
  have hna : ‖(k : ℂ) + a‖ ≤ k + ‖a‖ := (norm_add_le _ _).trans (by simp)
  rw [norm_mul, Complex.norm_two]
  have := norm_sub_le (digamma (k + 1)) (digamma (k + a))
  linarith [hdig h1, hdig h]

/-- The digamma factor `2 (ψ(k + 1) - ψ(k + a))` grows at most linearly in `k`. -/
private theorem norm_two_mul_digamma_sub_le (a : ℂ) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ‖2 * (digamma (k + 1) - digamma (k + a))‖ ≤ 4 * k + C := by
  refine ⟨2 * ‖a‖ + 2 + 4 * (5 + Real.pi / 2), ?_⟩
  filter_upwards [eventually_ge_atTop ⌈‖a‖ + 1⌉₊] with k hk
  refine norm_two_mul_digamma_sub_le_of_one_le_re ?_
  have hk' : ‖a‖ + 1 ≤ k := Nat.ceil_le.mp hk
  rw [add_re, natCast_re]
  linarith [neg_abs_le a.re, abs_re_le_norm a]

/-- The Gauss coefficients of `₂F₁(a, a; 1; ·)`, weighted by the linear bound `4 k + C` for the
digamma factor, are absolutely summable against `rᵏ` for `r < 1`. -/
private theorem summable_linear_mul_norm_coefficient {𝕂 : Type*} [RCLike 𝕂] (a : 𝕂) (C : ℝ)
    {r : ℝ≥0} (hr : r < 1) :
    Summable fun k : ℕ ↦
      (4 * k + C) * ‖ordinaryHypergeometricCoefficient a a 1 k‖ * (r : ℝ) ^ k := by
  have hr' : (r : ℝ≥0∞) < (ordinaryHypergeometricSeries 𝕂 a a 1).radius :=
    (ENNReal.coe_lt_one_iff.mpr hr).trans_le (one_le_radius_ordinaryHypergeometricSeries 𝕂 a a 1)
  have h (m : ℕ) := FormalMultilinearSeries.summable_pow_mul_norm_mul_pow_of_lt_radius
    (ordinaryHypergeometricCoefficient a a 1) m hr'
  exact (((h 1).mul_left 4).add ((h 0).mul_left C)).congr fun k ↦ by ring

/-- The power-series part has radius of convergence at least `1`. -/
private theorem one_le_radius_digammaCoeff (a : ℂ) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  obtain ⟨C, hC⟩ := norm_two_mul_digamma_sub_le a
  refine FormalMultilinearSeries.le_radius_of_summable _ (.of_norm_bounded_eventually_nat
    (summable_linear_mul_norm_coefficient a C (ENNReal.coe_lt_one_iff.mp hr)) ?_)
  filter_upwards [hC] with k hk
  rw [Real.norm_of_nonneg (by positivity), FormalMultilinearSeries.ofScalars_norm, digammaCoeff,
    norm_mul (ordinaryHypergeometricCoefficient a a 1 k), mul_comm (4 * (k : ℝ) + C)]
  gcongr

/-- The open unit disc lies in the ball of convergence of the power-series part. -/
private theorem mem_eball_digammaCoeff (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    x ∈ eball (0 : ℂ) (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).radius :=
  eball_subset_eball (one_le_radius_digammaCoeff a) (by
    simpa only [mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] using hx)

/-- Inside the unit disc the power-series part converges to its sum. -/
private theorem hasSum_digammaCoeff (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k ↦ digammaCoeff a k * x ^ k)
      ((FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).sum x) := by
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
    (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).hasSum (mem_eball_digammaCoeff a hx)

/-- The power-series part is analytic on the unit disc. -/
private theorem analyticOnNhd_digammaCoeff (a : ℂ) :
    AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).sum (ball 0 1) :=
  fun _ (hx : _ ∈ ball (0 : ℂ) 1) ↦
    ((FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).hasFPowerSeriesOnBall
      (zero_lt_one.trans_le (one_le_radius_digammaCoeff a))).analyticAt_of_mem
        (mem_eball_digammaCoeff a (mem_ball_zero_iff.mp hx))

/-- Inside the unit disc, the terms sum to `-log x · ₂F₁(a, a; 1; x)` plus the power-series
part. -/
private theorem hasSum_zeroBalancedTerm (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (zeroBalancedTerm a x)
      (-Complex.log x * ordinaryHypergeometric a a 1 x +
        (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).sum x) := by
  have hF := hasSum_ordinaryHypergeometric (𝔸 := ℂ) a a 1 hx
  simp only [smul_eq_mul] at hF
  simpa only [← zeroBalancedTerm_eq] using (hF.mul_left (-Complex.log x)).add
    (hasSum_digammaCoeff a hx)

/-! ### Convergence and analyticity -/

/-- Inside the unit disc the terms of the zero-balanced series are summable. -/
theorem summable_zeroBalancedTerm (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (zeroBalancedTerm a x) :=
  (hasSum_zeroBalancedTerm a hx).summable

/-- Inside the unit disc the zero-balanced series splits into the logarithmic part
`-log x · ₂F₁(a, a; 1; x)` and the power series `∑ₖ (a)ₖ² / (k!)² · 2 (ψ(k + 1) - ψ(k + a)) xᵏ`,
both multiplied by `Γ(2a) / Γ(a)²`. -/
theorem zeroBalancedSeries_eq_neg_log_mul_add_tsum (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    zeroBalancedSeries a x = Gamma (2 * a) / Gamma a ^ 2 *
      (-Complex.log x * ordinaryHypergeometric a a 1 x +
        ∑' k : ℕ, (Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2) *
          (2 * (digamma (k + 1) - digamma (k + a))) * x ^ k) := by
  rw [zeroBalancedSeries_def, (hasSum_zeroBalancedTerm a hx).tsum_eq,
    (hasSum_digammaCoeff a hx).tsum_eq.symm]
  simp only [digammaCoeff, eval_ascPochhammer_sq_div_eq]

/-- Inside the unit disc the zero-balanced series is its constant term `-log x - 2γ - 2ψ(a)`
plus the sum of its terms of index `k ≥ 1`, all multiplied by `Γ(2a) / Γ(a)²`. -/
theorem zeroBalancedSeries_eq_add_tsum (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    zeroBalancedSeries a x =
      Gamma (2 * a) / Gamma a ^ 2 *
          (-Complex.log x - 2 * Real.eulerMascheroniConstant - 2 * digamma a) +
        Gamma (2 * a) / Gamma a ^ 2 * ∑' k : ℕ, zeroBalancedTerm a x (k + 1) := by
  rw [zeroBalancedSeries_def, (summable_zeroBalancedTerm a hx).tsum_eq_zero_add,
    zeroBalancedTerm_zero, mul_add]

/-- Inside the unit disc, `zeroBalancedSeries a` is `Γ(2a) / Γ(a)²` times
`-log x · ₂F₁(a, a; 1; x)` plus an analytic function. -/
private theorem eqOn_zeroBalancedSeries (a : ℂ) :
    EqOn (zeroBalancedSeries a)
      (fun x ↦ Gamma (2 * a) / Gamma a ^ 2 * (-Complex.log x * ordinaryHypergeometric a a 1 x +
        (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).sum x)) (ball 0 1) :=
  fun x hx ↦ by
    rw [zeroBalancedSeries_def, (hasSum_zeroBalancedTerm a (mem_ball_zero_iff.mp hx)).tsum_eq]

/-- The zero-balanced series is analytic on the unit disc slit along the closed negative real
axis, for every complex `a`. -/
theorem analyticOnNhd_zeroBalancedSeries (a : ℂ) :
    AnalyticOnNhd ℂ (zeroBalancedSeries a) (slitPlane ∩ ball 0 1) := by
  intro x ⟨hxs, hxb⟩
  refine AnalyticAt.congr ?_ (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hxb)
    (eqOn_zeroBalancedSeries a)).symm
  exact analyticAt_const.mul (((analyticAt_clog hxs).neg.mul
    (analyticOnNhd_ordinaryHypergeometric ℂ a a 1 x hxb)).add (analyticOnNhd_digammaCoeff a x hxb))

/-- At every nonzero point of the unit disc the zero-balanced series is continuous from the closed
upper half-plane. On the negative real axis this says that it takes its limit from above, as the
principal logarithm does. -/
theorem continuousWithinAt_zeroBalancedSeries (a : ℂ) {x : ℂ} (hx₀ : x ≠ 0) (hx : ‖x‖ < 1) :
    ContinuousWithinAt (zeroBalancedSeries a) {z : ℂ | 0 ≤ z.im} x := by
  have hxb : x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hx
  by_cases hxs : x ∈ slitPlane
  · exact (analyticOnNhd_zeroBalancedSeries a x ⟨hxs, hxb⟩).continuousAt.continuousWithinAt
  obtain ⟨hre, him⟩ : x.re < 0 ∧ x.im = 0 := by
    rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hxs
    exact ⟨hxs.1.lt_of_ne fun h ↦ hx₀ (Complex.ext h hxs.2), hxs.2⟩
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_
    (Filter.eventuallyEq_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxb))
      (eqOn_zeroBalancedSeries a)) (eqOn_zeroBalancedSeries a hxb)
  exact continuousWithinAt_const.mul
    (((continuousWithinAt_log_of_re_neg_of_im_zero hre him).neg.mul
      (analyticOnNhd_ordinaryHypergeometric ℂ a a 1 x hxb).continuousAt.continuousWithinAt).add
        (analyticOnNhd_digammaCoeff a x hxb).continuousAt.continuousWithinAt)

/-- After the logarithmic singularity `-Γ(2a) / Γ(a)² · log x` is removed, the zero-balanced
series tends to `Γ(2a) / Γ(a)² (-2γ - 2ψ(a))`, the constant part of its term `k = 0`, as `x → 0`
from any direction. -/
theorem tendsto_zeroBalancedSeries_add_log (a : ℂ) :
    Tendsto (fun x ↦ zeroBalancedSeries a x + Gamma (2 * a) / Gamma a ^ 2 * Complex.log x)
      (𝓝 0)
      (𝓝 (Gamma (2 * a) / Gamma a ^ 2 *
        (-2 * Real.eulerMascheroniConstant - 2 * digamma a))) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set B : ℂ → ℂ := (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).sum with hBdef
  -- `log x · (₂F₁(a, a; 1; x) - 1) = (x log x) · dslope ₂F₁(a, a; 1; ·) 0 x`, and the
  -- power-series part is continuous at `0` with value `2 (ψ(1) - ψ(a))`.
  have hF : Tendsto (fun x ↦ x * Complex.log x * dslope (ordinaryHypergeometric a a 1) 0 x)
      (𝓝 0) (𝓝 (0 * dslope (ordinaryHypergeometric a a 1) 0 0)) :=
    tendsto_mul_log_nhds_zero.mul (continuousAt_dslope_same.mpr
      ((analyticOnNhd_ordinaryHypergeometric ℂ a a 1 0 h0).differentiableAt))
  have hB : Tendsto B (𝓝 0) (𝓝 (B 0)) := (analyticOnNhd_digammaCoeff a 0 h0).continuousAt
  have hB0 : B 0 = 2 * (digamma 1 - digamma a) := by
    have h := hasSum_single (f := fun k ↦ digammaCoeff a k * (0 : ℂ) ^ k) 0 fun k hk ↦ by
      simp [zero_pow hk]
    rw [hBdef, (hasSum_digammaCoeff a (x := 0) (by simp)).unique h]
    simp [digammaCoeff, ordinaryHypergeometricCoefficient]
  have hlim := (hF.neg.add hB).const_mul (Gamma (2 * a) / Gamma a ^ 2)
  rw [zero_mul, neg_zero, zero_add, hB0, digamma_one] at hlim
  refine (tendsto_congr' ?_).mpr (by convert hlim using 2; ring)
  filter_upwards [isOpen_ball.mem_nhds h0] with x hx
  have hFx := sub_smul_dslope (ordinaryHypergeometric a a 1 : ℂ → ℂ) 0 x
  rw [sub_zero, smul_eq_mul, ordinaryHypergeometric_zero] at hFx
  rw [eqOn_zeroBalancedSeries a hx]
  linear_combination (Gamma (2 * a) / Gamma a ^ 2 * Complex.log x) * hFx

/-- The zero-balanced series is asymptotic to `-Γ(2a) / Γ(a)² · log x` as `x → 0`. -/
theorem tendsto_zeroBalancedSeries_div_log (a : ℂ) :
    Tendsto (fun x ↦ zeroBalancedSeries a x / Complex.log x) (𝓝[≠] 0)
      (𝓝 (-(Gamma (2 * a) / Gamma a ^ 2))) := by
  have h := (((tendsto_zeroBalancedSeries_add_log a).mono_left nhdsWithin_le_nhds).mul
    (tendsto_inv₀_cobounded.comp tendsto_log_nhdsNE_zero)).sub_const (Gamma (2 * a) / Gamma a ^ 2)
  rw [mul_zero, zero_sub] at h
  refine h.congr' ?_
  filter_upwards [tendsto_log_nhdsNE_zero.eventually (Bornology.eventually_ne_cobounded 0)]
    with x hx
  rw [Function.comp_apply, ← div_eq_mul_inv, add_div, mul_div_cancel_right₀ _ hx,
    add_sub_cancel_right]

/-! ### Analyticity in the parameter -/

/-- On the unit ball around any `a₀`, the terms of large index of the power-series part of the
zero-balanced series are dominated by a summable sequence, uniformly in `a`; there `k + a` lies in
the half-plane `1 ≤ re`, away from the poles of digamma. -/
private theorem exists_summable_bound_digammaTerm (a₀ : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    ∃ k₀ : ℕ, ∃ g : ℕ → ℝ, Summable g ∧ ∀ a ∈ ball a₀ 1, ∀ k : ℕ, k₀ ≤ k →
      1 ≤ ((k : ℂ) + a).re ∧ ‖(Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2) *
        (2 * (digamma (k + 1) - digamma (k + a))) * x ^ k‖ ≤ g k := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ‖a₀‖ + 1 := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, R + 1 ≤ k₀ := ⟨⌈R + 1⌉₊, Nat.le_ceil _⟩
  have hball {a : ℂ} (ha : a ∈ ball a₀ 1) : ‖a‖ ≤ R := by
    rw [mem_ball, dist_eq_norm] at ha
    rw [hR]; linarith [norm_sub_norm_le a a₀]
  have hre {a : ℂ} (ha : a ∈ ball a₀ 1) {k : ℕ} (hk : k₀ ≤ k) : 1 ≤ ((k : ℂ) + a).re := by
    have hk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    rw [add_re, natCast_re]
    linarith [neg_abs_le a.re, abs_re_le_norm a, hball ha]
  set L : ℝ := 2 * R + 2 + 4 * (5 + Real.pi / 2) with hL
  have hfac {a : ℂ} (ha : a ∈ ball a₀ 1) {k : ℕ} (hk : k₀ ≤ k) :
      ‖2 * (digamma (k + 1) - digamma (k + a))‖ ≤ 4 * k + L :=
    (norm_two_mul_digamma_sub_le_of_one_le_re (hre ha hk)).trans (by rw [hL]; linarith [hball ha])
  refine ⟨k₀, _, summable_linear_mul_norm_coefficient R L (r := ‖x‖₊) hx,
    fun a ha k hk ↦ ⟨hre ha hk, ?_⟩⟩
  -- The Gauss coefficients at `R` dominate those at every `a` in the ball.
  have hcoef : ‖(Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2)‖ ≤
      ‖ordinaryHypergeometricCoefficient R R 1 k‖ := by
    refine le_trans ?_ (le_abs_self _)
    rw [ordinaryHypergeometricCoefficient_eq_div, ascPochhammer_eval_one, ← sq, ← sq, norm_div,
      norm_pow, norm_pow, Complex.norm_natCast]
    gcongr
    exact norm_ascPochhammer_eval_le_of_norm_le k (hball ha)
  rw [norm_mul, norm_mul, norm_pow, coe_nnNorm, mul_comm (4 * (k : ℝ) + L)]
  gcongr
  exact hfac ha hk

/-- Away from the poles of `Γ(a)`, the power-series part of the zero-balanced series is analytic in
the parameter `a`, at each point of the unit disc. -/
private theorem analyticAt_tsum_digammaTerm {a₀ : ℂ} (ha₀ : ∀ m : ℕ, a₀ ≠ -m) {x : ℂ}
    (hx : ‖x‖ < 1) :
    AnalyticAt ℂ (fun a ↦ ∑' k : ℕ, (Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2) *
      (2 * (digamma (k + 1) - digamma (k + a))) * x ^ k) a₀ := by
  set f : ℕ → ℂ → ℂ := fun k a ↦ (Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2) *
      (2 * (digamma (k + 1) - digamma (k + a))) * x ^ k with hf
  obtain ⟨k₀, g, hg, hbound⟩ := exists_summable_bound_digammaTerm a₀ hx
  have hgk := (summable_nat_add_iff k₀).2 hg
  -- The tail is differentiable on the ball, and the head is a finite sum of analytic terms.
  have htail : DifferentiableOn ℂ (fun a ↦ ∑' j : ℕ, f (j + k₀) a) (ball a₀ 1) := by
    refine differentiableOn_tsum_of_summable_norm hgk (fun j a ha ↦ ?_) isOpen_ball
      fun j a ha ↦ (hbound a ha _ (Nat.le_add_left _ _)).2
    have hψ : DifferentiableAt ℂ (fun a : ℂ ↦ digamma (((j + k₀ : ℕ) : ℂ) + a)) a :=
      ((analyticAt_digamma (ne_neg_natCast_of_re_pos
        (zero_lt_one.trans_le (hbound a ha _ (Nat.le_add_left _ _)).1))).differentiableAt).comp a
        (differentiableAt_const _ |>.add differentiableAt_id)
    simp only [hf]
    exact (((Polynomial.differentiable _ a).pow 2).div_const _ |>.mul
      ((differentiableAt_const _).sub hψ |>.const_mul 2) |>.mul_const _).differentiableWithinAt
  have hhead : AnalyticAt ℂ (fun a ↦ ∑ k ∈ Finset.range k₀, f k a) a₀ := by
    have h := Finset.analyticAt_sum (𝕜 := ℂ) (c := a₀) (Finset.range k₀) (f := f) fun k _ ↦ by
      have hψ : AnalyticAt ℂ (fun a : ℂ ↦ digamma ((k : ℂ) + a)) a₀ :=
        (analyticAt_digamma fun m h ↦ ha₀ (m + k) (by push_cast; linear_combination h)).comp
          (analyticAt_const.add analyticAt_id)
      simp only [hf]
      exact ((((Polynomial.differentiable _).analyticAt a₀).pow 2).div_const |>.mul
        (analyticAt_const.mul (analyticAt_const.sub hψ))).mul analyticAt_const
    exact h.congr (Eventually.of_forall fun a ↦ by simp only [Finset.sum_apply])
  have hsum : (fun a ↦ ∑ k ∈ Finset.range k₀, f k a + ∑' j : ℕ, f (j + k₀) a) =ᶠ[𝓝 a₀]
      fun a ↦ ∑' k : ℕ, f k a := by
    filter_upwards [ball_mem_nhds a₀ one_pos] with a ha
    exact (Summable.of_norm_bounded hgk
      fun j ↦ (hbound a ha _ (Nat.le_add_left _ _)).2).sum_add_tsum_nat_add'
  exact (hhead.fun_add (htail.analyticAt (ball_mem_nhds a₀ one_pos))).congr hsum

/-- At each point of the unit disc, the zero-balanced series is analytic in the parameter `a` on
the set where `2a` is not a nonpositive integer. -/
theorem analyticOnNhd_zeroBalancedSeries_left {x : ℂ} (hx : ‖x‖ < 1) :
    AnalyticOnNhd ℂ (fun a ↦ zeroBalancedSeries a x) {a | ∀ n : ℕ, 2 * a ≠ -n} := by
  intro a₀ ha₀
  have ha₀' : ∀ m : ℕ, a₀ ≠ -m := fun m h ↦ ha₀ (2 * m) (by rw [h]; push_cast; ring)
  have hF : AnalyticAt ℂ (fun a ↦ ordinaryHypergeometric a a 1 x) a₀ :=
    analyticAt_id.ordinaryHypergeometric analyticAt_id analyticAt_const analyticAt_const
      (ne_neg_natCast_of_re_pos (by simp)) hx
  have hK : AnalyticAt ℂ (fun a : ℂ ↦ Gamma (2 * a) / Gamma a ^ 2) a₀ :=
    ((analyticAt_Gamma ha₀).comp (analyticAt_const.mul analyticAt_id)).div
      ((analyticAt_Gamma ha₀').pow 2) (pow_ne_zero _ (Gamma_ne_zero ha₀'))
  refine (hK.fun_mul (((analyticAt_const (v := -Complex.log x)).fun_mul hF).fun_add
    (analyticAt_tsum_digammaTerm ha₀' hx))).congr (Eventually.of_forall fun a ↦ ?_)
  exact (zeroBalancedSeries_eq_neg_log_mul_add_tsum a hx).symm

/-! ### Uniform bounds on the terms of index `k ≥ 1` -/

/-- For real `a`, the digamma factor `ψ(n + 1) - ψ(n + a)` of `TauCeti.zeroBalancedTerm` is the
coercion of its real counterpart. -/
private theorem digamma_natCast_add_one_sub_digamma_add (a : ℝ) (n : ℕ) :
    digamma ((n : ℂ) + 1) - digamma ((n : ℂ) + a) =
      ((Real.digamma (n + 1) - Real.digamma (n + a) : ℝ) : ℂ) := by
  rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
    show (n : ℂ) + a = ((n + a : ℝ) : ℂ) by push_cast; ring, digamma_ofReal, digamma_ofReal,
    ofReal_sub]

/-- A real `a ∈ [0, 1]` has complex norm at most `1`. -/
private theorem norm_ofReal_le_one {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) : ‖(a : ℂ)‖ ≤ 1 := by
  rw [norm_real, Real.norm_of_nonneg ha₀]
  exact ha₁

/-- For real `a ∈ [0, 1]`, the normalized Pochhammer coefficient satisfies `‖(a)ₙ / n!‖ ≤ 1`. -/
private theorem norm_eval_ascPochhammer_ofReal_div_factorial_le_one {a : ℝ} (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 1) (n : ℕ) : ‖(ascPochhammer ℂ n).eval (a : ℂ) / (n ! : ℂ)‖ ≤ 1 :=
  (norm_eval_ascPochhammer_div_factorial_le (norm_ofReal_le_one ha₀ ha₁) n).trans_eq
    (Ring.multichoose_one _)

/-- For real `a ∈ [0, 1]`, the logarithmic-digamma factor of the term of index `k + 1` of the
zero-balanced series satisfies `‖-log x + 2 (ψ(k + 2) - ψ(k + 1 + a))‖ ≤ ‖log x‖ + 2`. -/
private theorem norm_neg_log_add_two_mul_digamma_sub_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (x : ℂ) (k : ℕ) :
    ‖-Complex.log x + 2 * ((Real.digamma ((k + 1 : ℕ) + 1) -
      Real.digamma ((k + 1 : ℕ) + a) : ℝ) : ℂ)‖ ≤ ‖Complex.log x‖ + 2 := by
  have hD := Real.abs_digamma_add_one_sub_digamma_add_le ha₀ ha₁
    (by exact_mod_cast Nat.le_add_left 1 k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_two]
  linarith

/-- For real `a`, the term of index `n` of the zero-balanced series is
`((a)ₙ / n!)² xⁿ (-log x + 2 (ψ(n + 1) - ψ(n + a)))` with a real digamma factor. -/
private theorem zeroBalancedTerm_ofReal (a : ℝ) (x : ℂ) (n : ℕ) :
    zeroBalancedTerm a x n =
      ((ascPochhammer ℂ n).eval (a : ℂ) / (n ! : ℂ)) ^ 2 * x ^ n *
        (-Complex.log x + 2 * ((Real.digamma (n + 1) - Real.digamma (n + a) : ℝ) : ℂ)) := by
  rw [zeroBalancedTerm_def, div_pow, digamma_natCast_add_one_sub_digamma_add]

/-- For `0 ≤ a ≤ 1`, the term of index `k + 1` of the zero-balanced series is bounded by
`‖x‖ᵏ⁺¹ (‖log x‖ + 2)`. -/
private theorem norm_zeroBalancedTerm_succ_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (x : ℂ)
    (k : ℕ) :
    ‖zeroBalancedTerm a x (k + 1)‖ ≤ ‖x‖ ^ (k + 1) * (‖Complex.log x‖ + 2) := by
  have hP := norm_eval_ascPochhammer_ofReal_div_factorial_le_one ha₀ ha₁ (k + 1)
  have hL := norm_neg_log_add_two_mul_digamma_sub_le ha₀ ha₁ x k
  rw [zeroBalancedTerm_ofReal, norm_mul, norm_mul, norm_pow, norm_pow]
  calc _ ≤ 1 ^ 2 * ‖x‖ ^ (k + 1) * (‖Complex.log x‖ + 2) := by gcongr
    _ = _ := by ring

/-- For `a, b ∈ [0, 1]`, the terms of index `k + 1` of the zero-balanced series at `a` and `b`
differ by at most `2 (‖log x‖ + 4) |a - b| (k + 1) ‖x‖ᵏ⁺¹`. -/
private theorem norm_zeroBalancedTerm_succ_sub_le {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (x : ℂ) (k : ℕ) :
    ‖zeroBalancedTerm a x (k + 1) - zeroBalancedTerm b x (k + 1)‖ ≤
      2 * (‖Complex.log x‖ + 4) * |a - b| * ((k + 1) * ‖x‖ ^ (k + 1)) := by
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
  set P : ℂ → ℂ := fun c ↦ (ascPochhammer ℂ (k + 1)).eval c / ((k + 1) ! : ℂ)
  set D : ℝ → ℝ := fun c ↦ Real.digamma ((k + 1 : ℕ) + 1) - Real.digamma ((k + 1 : ℕ) + c)
    with hDdef
  set L := Complex.log x
  have hPa : ‖P a‖ ≤ 1 := norm_eval_ascPochhammer_ofReal_div_factorial_le_one ha₀ ha₁ (k + 1)
  have hPb : ‖P b‖ ≤ 1 := norm_eval_ascPochhammer_ofReal_div_factorial_le_one hb₀ hb₁ (k + 1)
  have hPab : ‖P a - P b‖ ≤ (k + 1) * |a - b| := by
    have h := norm_eval_ascPochhammer_div_factorial_sub_le (norm_ofReal_le_one ha₀ ha₁)
      (norm_ofReal_le_one hb₀ hb₁) k
    rwa [one_add_one_eq_two, Ring.multichoose_two, ← ofReal_sub, norm_real,
      Real.norm_eq_abs] at h
  have hDa : ‖-L + 2 * (D a : ℂ)‖ ≤ ‖L‖ + 2 := norm_neg_log_add_two_mul_digamma_sub_le ha₀ ha₁ x k
  have hDab : ‖2 * ((D a : ℂ) - D b)‖ ≤ 4 * |a - b| := by
    have h := Real.abs_digamma_add_sub_digamma_add_le hb₀ ha₀ hk
    rw [abs_sub_comm b a] at h
    rw [← ofReal_sub, norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_two]
    simp only [hDdef, sub_sub_sub_cancel_left]
    linarith
  have hX : ‖x ^ (k + 1)‖ = ‖x‖ ^ (k + 1) := norm_pow x (k + 1)
  have hsum : ‖P a + P b‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have e : zeroBalancedTerm a x (k + 1) - zeroBalancedTerm b x (k + 1) =
      (P a - P b) * (P a + P b) * x ^ (k + 1) * (-L + 2 * (D a : ℂ)) +
        P b ^ 2 * x ^ (k + 1) * (2 * ((D a : ℂ) - D b)) := by
    rw [zeroBalancedTerm_ofReal, zeroBalancedTerm_ofReal]
    ring
  have h1 : ‖(P a - P b) * (P a + P b) * x ^ (k + 1) * (-L + 2 * (D a : ℂ))‖ ≤
      (k + 1) * |a - b| * 2 * ‖x‖ ^ (k + 1) * (‖L‖ + 2) := by
    rw [norm_mul, norm_mul, norm_mul, hX]
    gcongr
  have h2 : ‖P b ^ 2 * x ^ (k + 1) * (2 * ((D a : ℂ) - D b))‖ ≤
      ‖x‖ ^ (k + 1) * (4 * |a - b|) := by
    rw [norm_mul, norm_mul, norm_pow, hX]
    calc _ ≤ 1 ^ 2 * ‖x‖ ^ (k + 1) * (4 * |a - b|) := by gcongr
      _ = _ := by ring
  have hk0 : 0 ≤ (k : ℝ) * (|a - b| * ‖x‖ ^ (k + 1)) := by positivity
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **Uniform bound on the terms of index `k ≥ 1`.** For real `a ∈ [0, 1]` and `‖x‖ < 1`, the sum
`∑_{k ≥ 1} (a)ₖ² / (k!)² xᵏ (-log x + 2 (ψ(k + 1) - ψ(k + a)))` of the terms of the zero-balanced
series after its constant term has norm at most `‖x‖ / (1 - ‖x‖) · (‖log x‖ + 2)`, uniformly in
`a`. For `‖x‖` bounded away from `1` it is `O(‖x‖ (1 + ‖log x‖))`. -/
theorem norm_tsum_zeroBalancedTerm_succ_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) {x : ℂ}
    (hx : ‖x‖ < 1) :
    ‖∑' k : ℕ, zeroBalancedTerm a x (k + 1)‖ ≤ ‖x‖ / (1 - ‖x‖) * (‖Complex.log x‖ + 2) := by
  have hs : Summable fun k : ℕ ↦ zeroBalancedTerm a x (k + 1) :=
    (summable_nat_add_iff (f := zeroBalancedTerm a x) 1).mpr (summable_zeroBalancedTerm a hx)
  have hg : HasSum (fun k : ℕ ↦ ‖x‖ ^ (k + 1) * (‖Complex.log x‖ + 2))
      (‖x‖ / (1 - ‖x‖) * (‖Complex.log x‖ + 2)) := by
    have h := ((hasSum_geometric_of_lt_one (norm_nonneg x) hx).mul_left ‖x‖).mul_right
      (‖Complex.log x‖ + 2)
    simpa only [← pow_succ', div_eq_mul_inv] using h
  exact hs.hasSum.norm_le_of_bounded hg fun k ↦ norm_zeroBalancedTerm_succ_le ha₀ ha₁ x k

/-- **Uniform Lipschitz bound in the parameter.** For real `a, b ∈ [0, 1]` and `‖x‖ < 1`, the sums
`∑_{k ≥ 1}` of the terms of the zero-balanced series at `a` and at `b` differ by at most
`2 (‖log x‖ + 4) |a - b| ‖x‖ / (1 - ‖x‖)²`. This controls the variation of the sum in `a`
uniformly, with the same size `O(‖x‖ (1 + ‖log x‖))` as the sum itself when `‖x‖` is bounded away
from `1`; it is the form in which a bound on the `a`-derivative is applied, comparing two
parameters at distance `|a - b|`. -/
theorem norm_tsum_zeroBalancedTerm_succ_sub_le {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) {x : ℂ} (hx : ‖x‖ < 1) :
    ‖∑' k : ℕ, zeroBalancedTerm a x (k + 1) - ∑' k : ℕ, zeroBalancedTerm b x (k + 1)‖ ≤
      2 * (‖Complex.log x‖ + 4) * |a - b| * (‖x‖ / (1 - ‖x‖) ^ 2) := by
  have hs (c : ℂ) : Summable fun k : ℕ ↦ zeroBalancedTerm c x (k + 1) :=
    (summable_nat_add_iff (f := zeroBalancedTerm c x) 1).mpr (summable_zeroBalancedTerm c hx)
  have hx' : ‖‖x‖‖ < 1 := by rwa [norm_norm]
  have hg : HasSum (fun k : ℕ ↦ 2 * (‖Complex.log x‖ + 4) * |a - b| * ((k + 1) * ‖x‖ ^ (k + 1)))
      (2 * (‖Complex.log x‖ + 4) * |a - b| * (‖x‖ / (1 - ‖x‖) ^ 2)) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * ‖x‖ ^ n) 1).mpr
      (hasSum_coe_mul_geometric_of_norm_lt_one hx')
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero,
      Nat.cast_add, Nat.cast_one] at h
    exact h.mul_left _
  exact ((hs a).hasSum.sub (hs b).hasSum).norm_le_of_bounded hg fun k ↦
    norm_zeroBalancedTerm_succ_sub_le ha₀ ha₁ hb₀ hb₁ x k

end TauCeti
