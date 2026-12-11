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
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.NearZero
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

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
not proved in this file.

Inside the unit disc the series converges, and it splits as
`Γ(2a) / Γ(a)² (-log x · ₂F₁(a, a; 1; x) + ∑ₖ (a)ₖ² / (k!)² · 2 (ψ(k + 1) - ψ(k + a)) xᵏ)`.
The second series has radius of convergence at least `1`, because `ψ(k + 1) - ψ(k + a)` grows at
most linearly in `k`. Hence the zero-balanced series is analytic on the unit disc slit along the
closed negative real axis, where the principal logarithm is analytic. Its `k = 0` term is
`-log x - 2γ - 2ψ(a)`, by `ψ(1) = -γ`, and after removing the logarithmic singularity
`-Γ(2a) / Γ(a)² · log x`, the series tends to `Γ(2a) / Γ(a)² (-2γ - 2ψ(a))` at `x = 0`. These
are the analytic facts against which the native series `₂F₁(a, a; 2a; 1 - x)` is matched near
`x = 0`, and from which the cusp asymptotics of ratios of zero-balanced series are read off.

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
* `TauCeti.tendsto_zeroBalancedSeries_add_log`: the limit at `x = 0` after removing the
  logarithmic singularity.

## References

* [NIST DLMF, equation 15.8.10](https://dlmf.nist.gov/15.8.E10), with the normalization of
  [15.2.2](https://dlmf.nist.gov/15.2.E2).
* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.,
  Lemma 5.1.20.
-/

public section

open Complex Filter Metric Set Topology
open scoped Nat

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

/-- The digamma factor `2 (ψ(k + 1) - ψ(k + a))` grows at most linearly in `k`. -/
private theorem norm_two_mul_digamma_sub_le (a : ℂ) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ‖2 * (digamma (k + 1) - digamma (k + a))‖ ≤ 4 * k + C := by
  -- Far to the right, `ψ(k + b)` is at most logarithmic in `‖k + b‖`, hence linear in `k`.
  -- Only the existence of the additive constant `c` in that logarithmic bound matters.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ → ‖digamma s‖ ≤ Real.log ‖s‖ + c :=
    ⟨_, fun _ hs hn ↦ norm_digamma_le_log_norm_add_const hs hn⟩
  have hlin (b : ℂ) : ∀ᶠ k : ℕ in atTop, ‖digamma (k + b)‖ ≤ k + ‖b‖ + c := by
    filter_upwards [eventually_ge_atTop ⌈‖b‖ + 1⌉₊] with k hk
    have hk' : ‖b‖ + 1 ≤ k := Nat.ceil_le.mp hk
    have hre : 1 ≤ ((k : ℂ) + b).re := by
      rw [add_re, natCast_re]
      linarith [neg_abs_le b.re, abs_re_le_norm b]
    have hlog : Real.log ‖(k : ℂ) + b‖ ≤ k + ‖b‖ :=
      (Real.log_le_self (norm_nonneg _)).trans ((norm_add_le _ _).trans (by simp))
    linarith [hc _ (zero_le_one.trans hre) (hre.trans (re_le_norm _))]
  refine ⟨2 * (1 + ‖a‖ + 2 * c), ?_⟩
  filter_upwards [hlin 1, hlin a] with k h1 ha
  rw [norm_mul, Complex.norm_two]
  have := norm_sub_le (digamma (k + 1)) (digamma (k + a))
  rw [norm_one] at h1
  linarith

/-- The power-series part has radius of convergence at least `1`. -/
private theorem one_le_radius_digammaCoeff (a : ℂ) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  -- Compare with the Gauss series at an intermediate radius `r < s < 1`.
  obtain ⟨s, hrs, hs1⟩ := exists_between hr1
  have hs0 : 0 < s := r.coe_nonneg.trans_lt hrs
  have hgauss : Tendsto (fun k ↦ ‖ordinaryHypergeometricCoefficient a a 1 k‖ * s ^ k) atTop
      (𝓝 0) := by
    have h := (summable_norm_ordinaryHypergeometricCoefficient_smul_pow (𝔸 := ℂ) a a 1
      (x := (s : ℂ)) (by rw [norm_real, Real.norm_of_nonneg hs0.le]; exact hs1)).tendsto_atTop_zero
    simpa only [smul_eq_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hs0.le] using h
  set q : ℝ := r / s
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hs0).mpr hrs
  obtain ⟨C, hC⟩ := norm_two_mul_digamma_sub_le a
  have hdig : Tendsto (fun k : ℕ ↦ ‖2 * (digamma (k + 1) - digamma (k + a))‖ * q ^ k) atTop
      (𝓝 0) := by
    have hlin : Tendsto (fun k : ℕ ↦ (4 * k + C) * q ^ k) atTop (𝓝 0) := by
      have h := ((tendsto_self_mul_const_pow_of_lt_one hq0 hq1).const_mul 4).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C)
      simpa only [mul_zero, add_zero, add_mul, mul_assoc] using h
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_ hlin
    filter_upwards [hC] with k hk
    exact mul_le_mul_of_nonneg_right hk (by positivity)
  have hprod := hgauss.mul hdig
  rw [mul_zero] at hprod
  refine FormalMultilinearSeries.le_radius_of_tendsto _ (hprod.congr fun k ↦ ?_)
  rw [FormalMultilinearSeries.ofScalars_norm, digammaCoeff,
    norm_mul (ordinaryHypergeometricCoefficient a a 1 k), div_pow]
  field_simp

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

end TauCeti
