/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.SolutionPairs.Logarithmic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.ZeroBalanced
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.AbelIdentity
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.SolutionPairs.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# The zero-balanced connection formula

When `2a` is not a nonpositive integer, the Gauss series `₂F₁(a, a; 2a; 1 - x)` equals the
zero-balanced logarithmic series `TauCeti.zeroBalancedSeries a x`,

`₂F₁(a, a; 2a; 1 - x) = Γ(2a) / Γ(a)² ∑ₖ (a)ₖ² / (k!)² xᵏ (-log x + 2 (ψ(k + 1) - ψ(k + a)))`,

on the lens `‖x‖ < 1`, `‖1 - x‖ < 1` where both series converge (DLMF 15.8.10 at `m = 0`,
`b = a`). Since the zero-balanced series is analytic on the unit disc slit along the closed
negative real axis, this continues `₂F₁(a, a; 2a; ·)` to a neighbourhood of `z = 1` with a
logarithmic singularity there.

The proof has three steps.

* For real `0 < a < 1`, Euler's integral writes `Γ(a)² / Γ(2a) · ₂F₁(a, a; 2a; z)` as
  `∫₀¹ t ^ (a - 1) (1 - t) ^ (a - 1) (1 - z t) ^ (-a) dt`. Splitting off
  `t ^ (a - 1) / (1 - z t) + (1 - t) ^ (a - 1) (1 - z t) ^ (-a) - 1 / (1 - z t)`, whose integral
  is a power series in `z` with coefficients `2 / (a + n) - 1 / (1 + n)`, Abel's theorem and
  dominated convergence for the remainder show that the integral plus `log (1 - z)` tends to
  `2 (ψ(1) - ψ(a))` as `z → 1⁻`.
* The zero-balanced series is `-Γ(2a) / Γ(a)²` times the logarithmic solution
  `TauCeti.hypergeometricLogSolution a a 1` at `0`, and `₂F₁(a, a; 2a; 1 - x)` is a solution of
  the same hypergeometric equation, so on the lens it is a combination
  `A ₂F₁(a, a; 1; x) + B L(x)` of the two solutions at `0`. Comparing the behaviour as `x → 0⁺`
  with the limit of the zero-balanced series after its logarithmic singularity is removed
  forces `A = 0` and `B = -Γ(2a) / Γ(a)²`.
* Both sides are analytic in `a` on the connected set where `2a ∉ -ℕ`, and they agree for
  `a ∈ (0, 1)`, so they agree everywhere there by the identity theorem.

## Main results

* `TauCeti.zeroBalancedSeries_eq_neg_mul_hypergeometricLogSolution`: the zero-balanced series as
  a multiple of the logarithmic solution at `0`.
* `TauCeti.ordinaryHypergeometric_one_sub_eq_zeroBalancedSeries`: the connection formula.

## References

* [NIST DLMF, equation 15.8.10](https://dlmf.nist.gov/15.8.E10).
* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.,
  Lemma 5.1.20.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Nat

namespace TauCeti

/-- The remainder `(t ^ (a - 1) - 1) ((1 - t) ^ (a - 1) (1 - z t) ^ (1 - a) - 1) / (1 - z t)` of the
splitting of the zero-balanced Euler integrand. -/
private noncomputable def zbRemainder (a z t : ℝ) : ℝ :=
  (t ^ (a - 1) - 1) * ((1 - t) ^ (a - 1) * (1 - z * t) ^ (1 - a) - 1) / (1 - z * t)

/-- For `0 < a < 1` and `0 < t < 1`, `(t ^ (a - 1) - 1) / (1 - t) ≤ 2 t ^ (a - 1)`. -/
private theorem sub_one_div_one_sub_le {a t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht0 : 0 < t)
    (ht1 : t < 1) :
    (t ^ (a - 1) - 1) / (1 - t) ≤ 2 * t ^ (a - 1) := by
  have hT : 1 ≤ t ^ (a - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1.le (by linarith)
  have hs : 0 < 1 - t := by linarith
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [div_le_iff₀ hs]
    nlinarith
  · -- Bernoulli: `t ^ a ≤ a t + (1 - a)`.
    have hb := Real.geom_mean_le_arith_mean2_weighted (w₁ := a) (w₂ := 1 - a) (p₁ := t) (p₂ := 1)
      ha0.le (by linarith) ht0.le zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one] at hb
    have hta : t ^ (a - 1) = t ^ a / t := Real.rpow_sub_one ht0.ne' a
    have h1 : t ^ (a - 1) - 1 ≤ (1 - a) * (1 - t) / t := by
      rw [hta, div_sub_one ht0.ne', div_le_div_iff_of_pos_right ht0]
      nlinarith
    calc (t ^ (a - 1) - 1) / (1 - t) ≤ (1 - a) * (1 - t) / t / (1 - t) :=
          div_le_div_of_nonneg_right h1 hs.le
      _ = (1 - a) / t := by field_simp
      _ ≤ 2 := by rw [div_le_iff₀ ht0]; nlinarith
      _ ≤ 2 * t ^ (a - 1) := by linarith

/-- The remainder integrand is dominated by `2 t ^ (a - 1)`, uniformly in `z ∈ [0, 1)`. -/
private theorem norm_zbRemainder_le {a z t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) : ‖zbRemainder a z t‖ ≤ 2 * t ^ (a - 1) := by
  have hT : 1 ≤ t ^ (a - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by linarith)
  have hzt : z * t ≤ z := mul_le_of_le_one_right hz0 ht1
  have hw : 0 < 1 - z * t := by linarith
  rcases ht1.eq_or_lt with rfl | ht1
  · simp [zbRemainder]
  have hs : 0 < 1 - t := by linarith
  have hsw : 1 - t ≤ 1 - z * t := by nlinarith
  set w := 1 - z * t
  set s := 1 - t
  -- `R = (s / w) ^ (a - 1) ≥ 1`.
  have hR : 1 ≤ s ^ (a - 1) * w ^ (1 - a) := by
    have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hs hw)
      ((div_le_one hw).2 hsw) (show a - 1 ≤ 0 by linarith)
    rwa [Real.div_rpow hs.le hw.le, div_eq_mul_inv, ← Real.rpow_neg hw.le, neg_sub] at h
  have hRw : s ^ (a - 1) * w ^ (1 - a) / w ≤ 1 / s := by
    have h1 : w ^ (1 - a) / w = w ^ (-a) := by
      rw [← Real.rpow_sub_one hw.ne']; ring_nf
    have h2 : w ^ (-a) ≤ s ^ (-a) := Real.rpow_le_rpow_of_nonpos hs hsw (by linarith)
    have h3 : s ^ (a - 1) * s ^ (-a) = 1 / s := by
      rw [← Real.rpow_add hs, show a - 1 + -a = -1 by ring, Real.rpow_neg_one, one_div]
    rw [mul_div_assoc, h1, ← h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hnn : 0 ≤ zbRemainder a z t := by
    unfold zbRemainder
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hw.le
  rw [Real.norm_of_nonneg hnn]
  calc zbRemainder a z t ≤ (t ^ (a - 1) - 1) * (s ^ (a - 1) * w ^ (1 - a) / w) := by
        unfold zbRemainder
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact div_le_div_of_nonneg_right (by linarith) hw.le
    _ ≤ (t ^ (a - 1) - 1) * (1 / s) := mul_le_mul_of_nonneg_left hRw (by linarith)
    _ = (t ^ (a - 1) - 1) / (1 - t) := by rw [mul_one_div]
    _ ≤ 2 * t ^ (a - 1) := sub_one_div_one_sub_le ha0 ha1 ht0 ht1

/-- Pointwise in `t ∈ (0, 1]`, the remainder integrand tends to `0` as `z → 1⁻`. -/
private theorem tendsto_zbRemainder {a t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Tendsto (fun z ↦ zbRemainder a z t) (𝓝[<] 1) (𝓝 0) := by
  rcases ht1.eq_or_lt with rfl | ht1
  · simp [zbRemainder]
  have hs : 0 < 1 - t := by linarith
  have hc : ContinuousAt (fun z ↦ zbRemainder a z t) 1 := by
    simp only [zbRemainder]
    have hw : (1 : ℝ) - 1 * t ≠ 0 := by rw [one_mul]; exact hs.ne'
    have hr : ContinuousAt (fun z : ℝ ↦ (1 - z * t) ^ (1 - a)) 1 :=
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const (Or.inl hw)
    exact ((continuousAt_const.mul ((continuousAt_const.mul hr).sub continuousAt_const)).div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hw)
  have h0 : zbRemainder a 1 t = 0 := by
    simp only [zbRemainder, one_mul]
    rw [← Real.rpow_add hs, show a - 1 + (1 - a) = 0 by ring, Real.rpow_zero, sub_self,
      mul_zero, zero_div]
  exact h0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds

/-- By dominated convergence, the integral of the remainder tends to `0` as `z → 1⁻`. -/
private theorem tendsto_integral_zbRemainder {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun z ↦ ∫ t in (0 : ℝ)..1, zbRemainder a z t) (𝓝[<] 1) (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := 1) (l := 𝓝[<] (1 : ℝ)) (F := fun z t ↦ zbRemainder a z t)
    (f := fun _ ↦ (0 : ℝ)) (fun t ↦ 2 * t ^ (a - 1)) ?_ ?_ ?_ ?_
  · simpa using h
  · refine Eventually.of_forall fun z ↦ ?_
    exact (Measurable.aestronglyMeasurable (by unfold zbRemainder; fun_prop))
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact norm_zbRemainder_le ha0 ha1 hz.1.le hz.2 ht.1 ht.2
  · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2
  · refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact tendsto_zbRemainder ht.1 ht.2

/-- For real parameters and `z ∈ [0, 1]`, the complex Euler integrand integrates to the coercion
of the real integral. -/
private theorem integral_eulerIntegrand_ofReal (a b c : ℝ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∫ t : ℝ in 0..1, (t : ℂ) ^ ((b : ℂ) - 1) * (1 - (t : ℂ)) ^ ((c : ℂ) - b - 1) *
      (1 - (z : ℂ) * t) ^ (-(a : ℂ)) =
    ((∫ t : ℝ in 0..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - z * t) ^ (-a) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h2 : 0 ≤ 1 - z * t := by nlinarith [ht.1, ht.2]
  simp only [ofReal_mul, ofReal_cpow ht.1, ofReal_cpow h1, ofReal_cpow h2]
  push_cast
  ring

/-- Euler's integral for real parameters `0 < b < c` and `z ∈ [0, 1)`, as a real integral. -/
private theorem Gamma_mul_Gamma_mul_regularizedGaussHGFun_ofReal {a b c z : ℝ} (hb : 0 < b)
    (hbc : b < c) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Gamma b * Gamma ((c : ℂ) - b) * regularizedGaussHGFun a b c z =
      ((∫ t : ℝ in 0..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - z * t) ^ (-a) : ℝ) : ℂ) := by
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have hcb : 0 < ((c : ℂ) - b).re := by simpa using hbc
  rw [regularizedGaussHGFun_eq_eulerIntegral _ hb' (by simpa using hbc)
    (by simpa [abs_of_nonneg hz0] using hz1), eulerIntegral_def,
    integral_eulerIntegrand_ofReal a b c hz0 hz1.le, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact mul_ne_zero (Gamma_ne_zero_of_re_pos hb') (Gamma_ne_zero_of_re_pos hcb)

/-- `Γ(a) 𝐅(a, 1; a + 1; z) = ∑ₙ zⁿ / (a + n)` inside the unit disc. -/
private theorem hasSum_Gamma_mul_regularizedGaussHGFun_one {a : ℂ} (ha : ∀ k : ℕ, a ≠ -k) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n / (a + n)) (Gamma a * regularizedGaussHGFun a 1 (a + 1) z) := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hc : ∀ k : ℕ, a + 1 ≠ -k := fun k h ↦ ha (k + 1) (by push_cast; linear_combination h)
  rw [← ordinaryHypergeometric_div_Gamma_eq hc, Gamma_add_one a ha0]
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero ha
  convert (hasSum_ordinaryHypergeometric_self_one_self_add_one (𝕂 := ℂ) ha hz).div_const a
    using 1
  · ext n
    have hn : a + n ≠ 0 := fun h ↦ ha n (by linear_combination h)
    rw [smul_eq_mul]
    field_simp
  · field_simp

/-- `∫₀¹ t ^ (a - 1) / (1 - z t) dt = ∑ₙ zⁿ / (a + n)` for `0 < a` and `z ∈ [0, 1)`. -/
private theorem hasSum_integral_rpow_mul_inv {a z : ℝ} (ha : 0 < a) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun n : ℕ ↦ z ^ n / (a + n)) (∫ t : ℝ in 0..1, t ^ (a - 1) * (1 - z * t)⁻¹) := by
  have ha' : ∀ k : ℕ, (a : ℂ) ≠ -k := fun k h ↦ by
    have := congrArg re h; simp at this; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h := Gamma_mul_Gamma_mul_regularizedGaussHGFun_ofReal (a := 1) (b := a) (c := a + 1)
    ha (by linarith) hz0 hz1
  simp only [show a + 1 - a - 1 = 0 by ring, Real.rpow_zero, mul_one, Real.rpow_neg_one] at h
  have hs := hasSum_Gamma_mul_regularizedGaussHGFun_one ha'
    (z := (z : ℂ)) (by simpa [abs_of_nonneg hz0] using hz1)
  push_cast at h
  rw [show (a : ℂ) + 1 - a = 1 by ring, Gamma_one, mul_one, regularizedGaussHGFun_symm] at h
  rw [h] at hs
  exact Complex.hasSum_ofReal.mp (by simpa using hs)

/-- `∫₀¹ (1 - t) ^ (a - 1) (1 - z t) ^ (-a) dt = ∑ₙ zⁿ / (a + n)` for `0 < a` and
`z ∈ [0, 1)`. -/
private theorem hasSum_integral_one_sub_rpow_mul_rpow {a z : ℝ} (ha : 0 < a) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    HasSum (fun n : ℕ ↦ z ^ n / (a + n))
      (∫ t : ℝ in 0..1, (1 - t) ^ (a - 1) * (1 - z * t) ^ (-a)) := by
  have ha' : ∀ k : ℕ, (a : ℂ) ≠ -k := fun k h ↦ by
    have := congrArg re h; simp at this; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h := Gamma_mul_Gamma_mul_regularizedGaussHGFun_ofReal (a := a) (b := 1) (c := a + 1)
    one_pos (by linarith) hz0 hz1
  simp only [sub_self, Real.rpow_zero, one_mul, show a + 1 - 1 - 1 = a - 1 by ring] at h
  have hs := hasSum_Gamma_mul_regularizedGaussHGFun_one ha'
    (z := (z : ℂ)) (by simpa [abs_of_nonneg hz0] using hz1)
  push_cast at h
  rw [show (a : ℂ) + 1 - 1 = a by ring, Gamma_one, one_mul] at h
  rw [h] at hs
  exact Complex.hasSum_ofReal.mp (by simpa using hs)

/-- The zero-balanced Euler integrand `t ^ (a - 1) (1 - t) ^ (a - 1) (1 - z t) ^ (-a)` splits as
`t ^ (a - 1) / (1 - z t) + (1 - t) ^ (a - 1) (1 - z t) ^ (-a) - 1 / (1 - z t)` plus the
remainder. -/
private theorem integral_eulerIntegrand_eq {a z : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    ∫ t : ℝ in 0..1, t ^ (a - 1) * (1 - t) ^ (a - 1) * (1 - z * t) ^ (-a) =
      (∫ t : ℝ in 0..1, t ^ (a - 1) * (1 - z * t)⁻¹) +
        (∫ t : ℝ in 0..1, (1 - t) ^ (a - 1) * (1 - z * t) ^ (-a)) -
        (∫ t : ℝ in 0..1, (1 - z * t)⁻¹) + ∫ t : ℝ in 0..1, zbRemainder a z t := by
  have hw {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) : 0 < 1 - z * t := by
    rw [uIcc_of_le zero_le_one] at ht
    nlinarith [ht.1, ht.2]
  have hcw : ContinuousOn (fun t : ℝ ↦ 1 - z * t) (uIcc 0 1) := by fun_prop
  have hA : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - z * t)⁻¹) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
      (hcw.inv₀ fun t ht ↦ (hw ht).ne')
  have hB : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (a - 1) * (1 - z * t) ^ (-a)) volume 0 1 := by
    have h := ((intervalIntegral.intervalIntegrable_rpow' (r := a - 1) (a := 0) (b := 1)
      (by linarith)).comp_sub_left 1).symm
    simp only [sub_zero, sub_self] at h
    exact h.mul_continuousOn (hcw.rpow_const fun t ht ↦ Or.inl (hw ht).ne')
  have hC : IntervalIntegrable (fun t : ℝ ↦ (1 - z * t)⁻¹) volume 0 1 :=
    (hcw.inv₀ fun t ht ↦ (hw ht).ne').intervalIntegrable
  have hh : IntervalIntegrable (fun t ↦ zbRemainder a z t) volume 0 1 := by
    refine ((intervalIntegral.intervalIntegrable_rpow' (r := a - 1) (a := 0) (b := 1)
      (by linarith)).const_mul 2).mono_fun'
      (Measurable.aestronglyMeasurable (by unfold zbRemainder; fun_prop)) ?_
    rw [uIoc_of_le zero_le_one]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
    exact norm_zbRemainder_le ha0 ha1 hz0 hz1 ht.1 ht.2
  rw [← intervalIntegral.integral_add hA hB, ← intervalIntegral.integral_sub (hA.add hB) hC,
    ← intervalIntegral.integral_add ((hA.add hB).sub hC) hh]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hwt := hw ht
  simp only [zbRemainder]
  rw [show (1 - z * t) ^ (1 - a) = (1 - z * t) * (1 - z * t) ^ (-a) by
    rw [← Real.rpow_one_add' hwt.le (by linarith), show 1 + -a = 1 - a by ring]]
  generalize t ^ (a - 1) = T, (1 - t) ^ (a - 1) = S, (1 - z * t) ^ (-a) = p at *
  generalize 1 - z * t = w at *
  field_simp
  ring

/-- `∑ₙ n⁻¹ zⁿ = -log (1 - z)` for `|z| < 1`, with the term `n = 0` equal to `0`. -/
private theorem hasSum_inv_mul_pow_neg_log {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ)⁻¹ * z ^ n) (-Real.log (1 - z)) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa [div_eq_inv_mul] using Real.hasSum_pow_div_log_of_abs_lt_one hz

/-- The partial sums of `2 / (a + n) - 1 / (1 + n) - n⁻¹` tend to `2 (ψ(1) - ψ(a))`. -/
private theorem tendsto_sum_range_zbCoeff {a : ℝ} (ha0 : 0 < a) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (2 / (a + n) - 1 / (1 + n) - (n : ℝ)⁻¹)) atTop
      (𝓝 (2 * (Real.digamma 1 - Real.digamma a))) := by
  have hpos (x : ℝ) (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h ↦ by
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hψ := (Real.hasSum_digamma_sub_digamma (hpos a ha0) (hpos 1 one_pos)).tendsto_sum_nat
  have htel : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (1 / (1 + n) - (n : ℝ)⁻¹)) atTop
      (𝓝 0) := by
    refine (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun N ↦ ?_
    rw [← sub_zero ((N : ℝ)⁻¹)]
    have h := Finset.sum_range_sub (fun i : ℕ ↦ (i : ℝ)⁻¹) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, inv_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [one_div, add_comm]
  convert (hψ.const_mul (-2)).add htel using 1
  · ext N
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  · congr 1; ring

/-- The zero-balanced Euler integral plus `log (1 - z)` tends to `2 (ψ(1) - ψ(a))` as `z → 1⁻`, by
Abel's theorem applied to the series of the first three pieces of the splitting. -/
private theorem tendsto_integral_eulerIntegrand_add_log {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun z ↦ (∫ t : ℝ in 0..1, t ^ (a - 1) * (1 - t) ^ (a - 1) * (1 - z * t) ^ (-a)) +
      Real.log (1 - z)) (𝓝[<] 1) (𝓝 (2 * (Real.digamma 1 - Real.digamma a))) := by
  have hAbel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt (tendsto_sum_range_zbCoeff ha0)
  have hlim := hAbel.add (tendsto_integral_zbRemainder ha0 ha1)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
  have hz0 := hz.1.le
  have habs : |z| < 1 := by rw [abs_of_nonneg hz0]; exact hz.2
  have hC := hasSum_integral_rpow_mul_inv one_pos hz0 hz.2
  simp only [sub_self, Real.rpow_zero, one_mul] at hC
  have hsum := (((hasSum_integral_rpow_mul_inv ha0 hz0 hz.2).add
    (hasSum_integral_one_sub_rpow_mul_rpow ha0 hz0 hz.2)).sub hC).sub
      (hasSum_inv_mul_pow_neg_log habs)
  have hsum' : HasSum (fun n : ℕ ↦ (2 / (a + n) - 1 / (1 + n) - (n : ℝ)⁻¹) * z ^ n) _ :=
    hsum.congr_fun fun n ↦ by ring
  rw [integral_eulerIntegrand_eq ha0 ha1 hz0 hz.2, hsum'.tsum_eq]
  ring

/-- For real `0 < a < 1`, after removing the logarithmic singularity
`-Γ(2a) / Γ(a)² · log x`, the native series `₂F₁(a, a; 2a; 1 - x)` tends to
`Γ(2a) / Γ(a)² (-2γ - 2ψ(a))` as `x → 0⁺`. -/
private theorem tendsto_ordinaryHypergeometric_one_sub_add_log_ofReal {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric (a : ℂ) a (2 * a) (1 - (x : ℂ)) +
        Gamma (2 * a) / Gamma a ^ 2 * Complex.log x) (𝓝[>] 0)
      (𝓝 (Gamma (2 * a) / Gamma a ^ 2 *
        (-2 * Real.eulerMascheroniConstant - 2 * digamma a))) := by
  have hz : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 0) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have hreal := (tendsto_integral_eulerIntegrand_add_log ha0 ha1).comp hz
  have hlim := ((continuous_ofReal.tendsto _).comp hreal).const_mul (Gamma (2 * a) / Gamma a ^ 2)
  rw [show ((2 * (Real.digamma 1 - Real.digamma a) : ℝ) : ℂ) =
      -2 * Real.eulerMascheroniConstant - 2 * digamma a by
    rw [Real.digamma_one, digamma_ofReal]; push_cast; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have hc : ∀ k : ℕ, (2 * a : ℂ) ≠ -k := fun k h ↦ by
    have := congrArg re h; simp at this; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hΓ : Gamma (a : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using ha0)
  have hΓ₂ : Gamma (2 * a : ℂ) ≠ 0 := Gamma_ne_zero hc
  have h := Gamma_mul_Gamma_mul_regularizedGaussHGFun_ofReal (a := a) (b := a) (c := 2 * a)
    ha0 (by linarith) (z := 1 - x) (by linarith [hx.2]) (by linarith [hx.1])
  simp only [show 2 * a - a - 1 = a - 1 by ring] at h
  push_cast at h
  rw [show 2 * (a : ℂ) - a = a by ring, ← ordinaryHypergeometric_div_Gamma_eq hc] at h
  simp only [Function.comp_apply, sub_sub_cancel, ofReal_add, ← ofReal_log hx.1.le]
  rw [mul_add, ← h]
  field_simp

/-- Inside the unit disc the zero-balanced series is `-Γ(2a) / Γ(a)²` times the logarithmic
solution `TauCeti.hypergeometricLogSolution a a 1` of the hypergeometric equation at `0`. -/
theorem zeroBalancedSeries_eq_neg_mul_hypergeometricLogSolution (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    zeroBalancedSeries a x =
      -(Gamma (2 * a) / Gamma a ^ 2) * hypergeometricLogSolution a a 1 x := by
  rw [zeroBalancedSeries_eq_neg_log_mul_add_tsum a hx, hypergeometricLogSolution_def]
  simp only [Finset.Ico_self, Finset.sum_empty, sub_zero, Nat.cast_one]
  have hS : ∑' k : ℕ, (Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2) *
        (2 * (digamma (k + 1) - digamma (k + a))) * x ^ k =
      -∑' k : ℕ, ordinaryHypergeometricCoefficient a a 1 k *
        (digamma (a + k) + digamma (a + k) - digamma (1 + k) - digamma (1 + k)) * x ^ k := by
    rw [← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [ordinaryHypergeometricCoefficient_eq_div, ascPochhammer_eval_one]
    ring_nf
  rw [hS]
  ring

/-- Where `‖1 - z‖ < 1`, `₂F₁(a, a; 2a; 1 - z)` solves the hypergeometric equation with parameters
`(a, a; 1)`: it is `Γ(2a)` times the regularized solution `𝐅(a, a; a + a - 1 + 1; 1 - z)` at `1`. -/
private theorem ordinaryHypergeometric_one_sub_hypergeometricEquation {a : ℂ}
    (ha : ∀ n : ℕ, 2 * a ≠ -n) {z : ℂ} (hz : ‖1 - z‖ < 1) :
    z * (1 - z) * deriv (deriv fun x ↦ ordinaryHypergeometric a a (2 * a) (1 - x)) z +
      (1 - (a + a + 1) * z) * deriv (fun x ↦ ordinaryHypergeometric a a (2 * a) (1 - x)) z -
      a * a * ordinaryHypergeometric a a (2 * a) (1 - z) = 0 := by
  have hw : (fun x ↦ ordinaryHypergeometric a a (2 * a) (1 - x)) =
      fun x ↦ Gamma (2 * a) * regularizedGaussHGFun a a (a + a - 1 + 1) (1 - x) := by
    funext x
    rw [show a + a - 1 + 1 = 2 * a by ring, ← ordinaryHypergeometric_div_Gamma_eq ha,
      mul_div_cancel₀ _ (Gamma_ne_zero ha)]
  have h := regularizedGaussHGFun_one_sub_ode a a 1 hz
  rw [Function.iterate_succ_apply, Function.iterate_one] at h
  have hv := congrFun hw z
  rw [hv, hw, deriv_const_mul_field', deriv_const_mul_field']
  linear_combination Gamma (2 * a) * h

/-- On the lens `‖x‖ < 1`, `‖1 - x‖ < 1`, the solution `₂F₁(a, a; 2a; 1 - x)` at `1` is a
linear combination of the two solutions `₂F₁(a, a; 1; x)` and
`TauCeti.hypergeometricLogSolution a a 1 x` at `0`. -/
private theorem exists_ordinaryHypergeometric_one_sub_eq {a : ℂ} (ha : ∀ n : ℕ, 2 * a ≠ -n) :
    ∃ A B : ℂ, ∀ x ∈ ball (0 : ℂ) 1 ∩ ball 1 1, ordinaryHypergeometric a a (2 * a) (1 - x) =
      A * ordinaryHypergeometric a a 1 x + B * hypergeometricLogSolution a a 1 x := by
  have ha' : ∀ k : ℤ, k < (1 : ℕ) → a ≠ k := fun k hk h ↦ by
    obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (by push_cast at hk; omega : k ≤ 0)
    exact ha (2 * m) (by rw [h]; push_cast; ring)
  set U := ball (0 : ℂ) 1 ∩ ball 1 1
  have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
  have hUc : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hU₁ {x : ℂ} (hx : x ∈ U) : ‖x‖ < 1 := mem_ball_zero_iff.mp hx.1
  have hU₂ {x : ℂ} (hx : x ∈ U) : ‖1 - x‖ < 1 := by
    rw [norm_sub_rev]; exact mem_ball_iff_norm.mp hx.2
  have hUs {x : ℂ} (hx : x ∈ U) : x ∈ slitPlane := ball_one_subset_slitPlane hx.2
  have hF₁ : DifferentiableOn ℂ (ordinaryHypergeometric a a 1 : ℂ → ℂ) U :=
    ((analyticOnNhd_ordinaryHypergeometric (𝔸 := ℂ) a a 1).differentiableOn).mono
      inter_subset_left
  have hF₂ : DifferentiableOn ℂ (hypergeometricLogSolution a a 1) U :=
    (differentiableOn_hypergeometricLogSolution one_ne_zero
      (fun m h ↦ ha' (-m) (by omega) (by push_cast; exact h))
      (fun m h ↦ ha' (-m) (by omega) (by push_cast; exact h))).mono fun x hx ↦ ⟨hUs hx, hx.1⟩
  have hW : DifferentiableOn ℂ (fun x ↦ ordinaryHypergeometric a a (2 * a) (1 - x)) U := by
    intro x hx
    refine (((analyticOnNhd_ordinaryHypergeometric (𝔸 := ℂ) a a (2 * a)) (1 - x)
      (mem_ball_zero_iff.mpr (hU₂ hx))).differentiableAt.comp x
      (differentiableAt_const _ |>.sub differentiableAt_id)).differentiableWithinAt
  refine hUo.exists_eq_mul_add_mul_of_hypergeometricEquation (a := a) (b := a) (c := 1) hUc hF₁ hF₂
    hW (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (z₀ := 1 / 2)
    ⟨by rw [mem_ball, dist_eq_norm]; norm_num, by rw [mem_ball, dist_eq_norm]; norm_num⟩ ?_
  · have h := ordinaryHypergeometric_gaussEquation (𝕂 := ℂ) a a 1 (fun k h ↦ by
      have := congrArg re h; simp at this; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]) (x := z)
      (lt_of_lt_of_le (by
          rw [eNorm_eq_nnNorm]; exact_mod_cast (show ‖z‖₊ < 1 by exact_mod_cast hU₁ hz))
        (one_le_radius_ordinaryHypergeometricSeries ℂ a a 1))
    simpa using h
  · have h := hypergeometricLogSolution_ode one_ne_zero ha' ha' (hUs hz) (hU₁ hz)
    rw [Function.iterate_succ_apply, Function.iterate_one] at h
    simpa using h
  · simpa using ordinaryHypergeometric_one_sub_hypergeometricEquation ha (hU₂ hz)
  · have h := wronskian_ordinaryHypergeometric_hypergeometricLogSolution_ne_zero one_ne_zero ha' ha'
      (z := 1 / 2) (by norm_num [mem_slitPlane_iff]) (by norm_num)
    simpa using h

/-- Points of `(0, 1)` near `0` lie in the lens `‖x‖ < 1`, `‖1 - x‖ < 1`. -/
private theorem eventually_ofReal_mem_lens :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ) ∈ ball (0 : ℂ) 1 ∩ ball 1 1 ∧ 0 < t := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  refine ⟨⟨?_, ?_⟩, ht.1⟩
  · rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
  · rw [mem_ball, dist_eq_norm, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_lt]; constructor <;> linarith [ht.1, ht.2]

/-- If `c log t` converges as `t → 0⁺`, then `c = 0`. -/
private theorem eq_zero_of_tendsto_mul_log {c d : ℂ}
    (h : Tendsto (fun t : ℝ ↦ c * (Real.log t : ℂ)) (𝓝[>] 0) (𝓝 d)) : c = 0 := by
  by_contra hne
  have h := ((continuous_re.tendsto _).comp (h.const_mul c⁻¹))
  refine not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ (h.congr fun t ↦ ?_)
  simp [← mul_assoc, inv_mul_cancel₀ hne]

/-- The connection formula for real `0 < a < 1`: matching the behaviour of both sides as `x → 0⁺`
fixes the coefficients of the linear combination. -/
private theorem ordinaryHypergeometric_one_sub_eq_zeroBalancedSeries_ofReal {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1 ∩ ball 1 1) :
    ordinaryHypergeometric (a : ℂ) a (2 * a) (1 - x) = zeroBalancedSeries a x := by
  have ha : ∀ n : ℕ, 2 * (a : ℂ) ≠ -n := fun n h ↦ by
    have := congrArg re h; simp at this; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  obtain ⟨A, B, hAB⟩ := exists_ordinaryHypergeometric_one_sub_eq ha
  set K : ℂ := Gamma (2 * a) / Gamma a ^ 2 with hKdef
  have hK : K ≠ 0 := div_ne_zero (Gamma_ne_zero ha)
    (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (by simpa using ha0)))
  set c : ℂ := K * (-2 * Real.eulerMascheroniConstant - 2 * digamma a)
  set l : Filter ℝ := 𝓝[>] 0
  have hmem := eventually_ofReal_mem_lens
  have hofReal : Tendsto (fun t : ℝ ↦ (t : ℂ)) l (𝓝 0) := by
    have h := (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [ofReal_zero] at h
  have hy := tendsto_ordinaryHypergeometric_one_sub_add_log_ofReal ha0 ha1
  have hz := (tendsto_zeroBalancedSeries_add_log (a : ℂ)).comp hofReal
  have hF : Tendsto (fun t : ℝ ↦ ordinaryHypergeometric (a : ℂ) a 1 (t : ℂ)) l (𝓝 1) := by
    have h := ((analyticOnNhd_ordinaryHypergeometric (𝔸 := ℂ) (a : ℂ) a 1) 0
      (mem_ball_self one_pos)).continuousAt.tendsto.comp hofReal
    rwa [ordinaryHypergeometric_zero] at h
  -- Along `(0, 1)`, `L = -Z / K`, so the coefficient of `log t` is `B + K`.
  have hL : ∀ᶠ t : ℝ in l,
      hypergeometricLogSolution a a 1 (t : ℂ) = -zeroBalancedSeries a t / K := by
    filter_upwards [hmem] with t ht
    rw [zeroBalancedSeries_eq_neg_mul_hypergeometricLogSolution _ (mem_ball_zero_iff.mp ht.1.1),
      ← hKdef, neg_mul, neg_neg, mul_div_cancel_left₀ _ hK]
  have hlog : Tendsto (fun t : ℝ ↦ (B + K) * (Real.log t : ℂ)) l
      (𝓝 (c - A * 1 + B / K * c)) := by
    refine ((hy.sub (hF.const_mul A)).add (hz.const_mul (B / K))).congr' ?_
    filter_upwards [hmem, hL] with t ht htL
    simp only [Function.comp_apply]
    rw [hAB _ ht.1, htL, ← ofReal_log ht.2.le]
    field_simp
    ring
  have hB : B = -K := by linear_combination eq_zero_of_tendsto_mul_log hlog
  have hA : A = 0 := by
    have h1 : Tendsto (fun t : ℝ ↦ A * ordinaryHypergeometric (a : ℂ) a 1 (t : ℂ)) l
        (𝓝 (c - c)) := by
      refine (hy.sub hz).congr' ?_
      filter_upwards [hmem, hL] with t ht htL
      simp only [Function.comp_apply]
      rw [hAB _ ht.1, htL, hB]
      field_simp
      ring
    rw [sub_self] at h1
    have h2 := hF.const_mul A
    rw [mul_one] at h2
    exact tendsto_nhds_unique h2 h1
  rw [hAB x hx, hA, hB, zeroBalancedSeries_eq_neg_mul_hypergeometricLogSolution _
    (mem_ball_zero_iff.mp hx.1)]
  ring

/-- The parameters `a` with `2a ∉ -ℕ` form an open set. -/
private theorem isOpen_setOf_two_mul_ne_neg_natCast : IsOpen {a : ℂ | ∀ n : ℕ, 2 * a ≠ -n} :=
  isOpen_iff_mem_nhds.2 fun a ha ↦
    ((continuous_const.mul continuous_id).tendsto a).eventually (eventually_ne_neg_natCast ha)

/-- The parameters `a` with `2a ∉ -ℕ` form a preconnected set, the complement of a countable
set. -/
private theorem isPreconnected_setOf_two_mul_ne_neg_natCast :
    IsPreconnected {a : ℂ | ∀ n : ℕ, 2 * a ≠ -n} := by
  have h : {a : ℂ | ∀ n : ℕ, 2 * a ≠ -n} = (range fun n : ℕ ↦ -(n : ℂ) / 2)ᶜ := by
    ext a
    simp only [mem_ofPred_eq, mem_compl_iff, mem_range, not_exists]
    refine forall_congr' fun n ↦ ⟨fun h h' ↦ h (by rw [← h']; ring), fun h h' ↦ h ?_⟩
    linear_combination -h' / 2
  rw [h]
  exact ((countable_range _).isConnected_compl_of_one_lt_rank
    (rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected

/-- Inside the unit disc, `₂F₁(a, a; 2a; z)` is analytic in `a` where `2a ∉ -ℕ`. -/
private theorem analyticOnNhd_ordinaryHypergeometric_self_self_two_mul {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticOnNhd ℂ (fun a ↦ ordinaryHypergeometric a a (2 * a) z)
      {a : ℂ | ∀ n : ℕ, 2 * a ≠ -n} := by
  intro a₀ ha₀
  have h := ((analyticAt_Gamma ha₀).comp (analyticAt_const.mul analyticAt_id)).fun_mul
    ((analyticAt_uncurry_regularizedGaussHGFun (p := (a₀, a₀, 2 * a₀, z)) hz).comp
      (f := fun a : ℂ ↦ (a, a, 2 * a, z)) (by fun_prop))
  refine h.congr ?_
  filter_upwards [isOpen_setOf_two_mul_ne_neg_natCast.mem_nhds ha₀] with a ha
  simp only [Function.comp_apply]
  rw [← ordinaryHypergeometric_div_Gamma_eq ha, mul_div_cancel₀ _ (Gamma_ne_zero ha)]

/-- **The zero-balanced connection formula** (DLMF 15.8.10 at `m = 0`, `b = a`). When `2a` is not
a nonpositive integer, the Gauss series `₂F₁(a, a; 2a; 1 - x)` equals the zero-balanced logarithmic
series `TauCeti.zeroBalancedSeries a x` on the lens `‖x‖ < 1`, `‖1 - x‖ < 1`, where both series
converge. -/
theorem ordinaryHypergeometric_one_sub_eq_zeroBalancedSeries {a : ℂ} (ha : ∀ n : ℕ, 2 * a ≠ -n)
    {x : ℂ} (hx : ‖x‖ < 1) (hx' : ‖1 - x‖ < 1) :
    ordinaryHypergeometric a a (2 * a) (1 - x) = zeroBalancedSeries a x := by
  have hlens : x ∈ ball (0 : ℂ) 1 ∩ ball 1 1 :=
    ⟨mem_ball_zero_iff.mpr hx, by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hx'⟩
  -- The two sides agree at the real parameters `1/2 + 1/(4(n + 1)) ∈ (1/2, 1)`, which accumulate
  -- at `1/2`.
  set u : ℕ → ℝ := fun n ↦ 1 / 2 + 1 / ((n : ℝ) + 1) * (1 / 4) with hu_def
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) * (1 / 4) := by positivity
  have hle (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hu0 (n : ℕ) : 0 < u n := by simp only [hu_def]; linarith [hpos n]
  have hu1 (n : ℕ) : u n < 1 := by simp only [hu_def]; linarith [hle n]
  have hu : Tendsto (fun n ↦ (u n : ℂ)) atTop (𝓝[≠] (1 / 2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have h : Tendsto u atTop (𝓝 (1 / 2 + 0 * (1 / 4))) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _)
      rw [zero_mul, add_zero] at h
      have h' := (continuous_ofReal.tendsto _).comp h
      rwa [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num] at h'
    · rw [mem_compl_iff, mem_singleton_iff, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
      exact_mod_cast (show u n ≠ 1 / 2 by simp only [hu_def]; linarith [hpos n])
  have hhalf : (1 / 2 : ℂ) ∈ {a : ℂ | ∀ n : ℕ, 2 * a ≠ -n} := fun n h ↦ by
    have := congrArg re h; norm_num at this; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_ordinaryHypergeometric_self_self_two_mul hx')
    (analyticOnNhd_zeroBalancedSeries_left hx) isPreconnected_setOf_two_mul_ne_neg_natCast hhalf
    (hu.frequently (Frequently.of_forall fun n ↦ ?_)) ha
  exact ordinaryHypergeometric_one_sub_eq_zeroBalancedSeries_ofReal (hu0 n) (hu1 n) hlens

end TauCeti
