/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.RandomPolynomial.Kac.Intensity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The logarithmic asymptotics of the integral of Kac's intensity

Let `ρₙ` be Kac's zero intensity `TauCeti.kacIntensity n`. By Kac's formula, `4 ∫₀¹ ρₙ` is the mean
number of real zeros of a polynomial of degree `n` with independent standard normal coefficients.
This file proves that

`4 ∫₀¹ ρₙ − (2/π) log n → C₁`, where
`C₁ = (2/π) (log 2 + ∫₀^∞ ((1/x² − 1/sinh² x)^{1/2} − 1/(x + 1)) dx) = 0.6257…`

is `TauCeti.kacConstant`.

The zeros concentrate near `±1` at scale `1/n`. Put `t = 1 − x/n` and
`hₙ(x) = (π/n) ρₙ(1 − x/n)`, so that `4 ∫₀¹ ρₙ = (4/π) ∫₀ⁿ hₙ`. Pointwise
`hₙ(x) → (1/x² − 1/sinh² x)^{1/2} / 2`, and the functions `1/(2(x + 1))` and `1/(2(2n − x))`, whose
integrals over `(0, n)` are `log (n + 1) / 2` and `log 2 / 2`, compensate the logarithmic
divergence: the difference `hₙ(x) − 1/(2(x + 1)) − 1/(2(2n − x))` is at most `10/(1 + x²)` in
absolute value on `(0, n)`, uniformly in `n`, so dominated convergence applies.

## Main definitions

* `TauCeti.kacConstant`: the constant `C₁`.

## Main results

* `TauCeti.integrableOn_kacConstant_integrand`: the integral defining `C₁` converges absolutely.
* `TauCeti.tendsto_four_mul_integral_kacIntensity_sub_log`: `4 ∫₀¹ ρₙ − (2/π) log n → C₁`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, Theorem 2.2. The source integrates an asymptotic series, which also
  gives the next term `2/(nπ)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace TauCeti

/-- The constant term `C₁ = (2/π) (log 2 + ∫₀^∞ ((1/x² − 1/sinh² x)^{1/2} − 1/(x + 1)) dx)` in the
asymptotics `(2/π) log n + C₁ + o(1)` of the integral of Kac's intensity over the line. -/
def kacConstant : ℝ :=
  2 / Real.pi * (Real.log 2 +
    ∫ x in Ioi (0 : ℝ), (√(1 / x ^ 2 - 1 / Real.sinh x ^ 2) - 1 / (x + 1)))

/-- The constant `C₁` in terms of its defining integral. -/
theorem kacConstant_def : kacConstant = 2 / Real.pi * (Real.log 2 +
    ∫ x in Ioi (0 : ℝ), (√(1 / x ^ 2 - 1 / Real.sinh x ^ 2) - 1 / (x + 1))) := (rfl)

/-! ### Kac's intensity at the scale `1/n` -/

/-- Kac's intensity at `1 − x/n`, scaled by `π/n`. -/
private def scaledIntensity (n : ℕ) (x : ℝ) : ℝ := Real.pi / n * kacIntensity n (1 - x / n)

private theorem measurable_scaledIntensity (n : ℕ) : Measurable (scaledIntensity n) := by
  unfold scaledIntensity
  fun_prop

private theorem scaledIntensity_nonneg (n : ℕ) (x : ℝ) : 0 ≤ scaledIntensity n x :=
  mul_nonneg (by positivity) (kacIntensity_nonneg _ _)

private theorem scaledIntensity_le_one (n : ℕ) (x : ℝ) : scaledIntensity n x ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [scaledIntensity]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  calc scaledIntensity n x ≤ Real.pi / n * (n / Real.pi) := by
        unfold scaledIntensity; gcongr; exact kacIntensity_le _ _
    _ = 1 := by field_simp

/-- The scaled intensity as `√(A² − D²)`, with `A = 1/(x(2 − x/n))` and
`D = ((n + 1)/n) tⁿ/(1 − t^{2n+2})` at `t = 1 − x/n`. -/
private theorem scaledIntensity_eq {n : ℕ} (hn : 0 < n) (x : ℝ) :
    scaledIntensity n x = √((1 / (x * (2 - x / n))) ^ 2 -
      ((n + 1) / n * (1 - x / n) ^ n / (1 - ((1 - x / n) ^ n) ^ 2 * (1 - x / n) ^ 2)) ^ 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : x * (2 - x / n) = n * (1 - (1 - x / n) ^ 2) := by field_simp; ring
  rw [scaledIntensity, kacIntensity_def, hA]
  set t := 1 - x / n
  rw [show Real.pi / n * (√(1 / (1 - t ^ 2) ^ 2 -
      ((n : ℝ) + 1) ^ 2 * t ^ (2 * n) / (1 - t ^ (2 * n + 2)) ^ 2) / Real.pi) =
      √(1 / (1 - t ^ 2) ^ 2 -
      ((n : ℝ) + 1) ^ 2 * t ^ (2 * n) / (1 - t ^ (2 * n + 2)) ^ 2) / n by field_simp,
    ← Real.sqrt_sq hn.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn.le]
  congr 1
  rw [pow_add, mul_comm 2 n, pow_mul]
  simp only [div_pow, mul_pow]
  rw [sub_div, div_div, div_div, one_pow, mul_comm ((n : ℝ) ^ 2)]
  congr 1
  rw [div_mul_eq_mul_div, div_div, mul_comm ((n : ℝ) ^ 2)]

/-- On `(0, n)`, the term `D` of `scaledIntensity_eq` is at most `4 / x²`. -/
private theorem scaled_correction_le {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) (hxn : x < n) :
    (n + 1) / n * (1 - x / n) ^ n / (1 - ((1 - x / n) ^ n) ^ 2 * (1 - x / n) ^ 2) ≤ 4 / x ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn : (0 : ℝ) < n := by linarith
  have ht0 : 0 < 1 - x / n := by rw [sub_pos, div_lt_one hn]; exact hxn
  have ht1 : 1 - x / n ≤ 1 := by linarith [div_pos hx hn]
  have hpow : (1 - x / n) ^ n ≤ Real.exp (-x) := Real.one_sub_div_pow_le_exp_neg hxn.le
  set p := (1 - x / n) ^ n
  have hp0 : 0 < p := pow_pos ht0 n
  have hexp : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg hx.le
  have hE : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  -- `p (1 + x + x²/2) ≤ 1`, so `1 − p² ≥ 1 − p ≥ p (x + x²/2)`.
  have hpq : p * (1 + x + x ^ 2 / 2) ≤ 1 := by
    calc p * (1 + x + x ^ 2 / 2) ≤ Real.exp (-x) * Real.exp x := by gcongr
      _ = 1 := hE
  have hden : p * x ^ 2 / 2 ≤ 1 - p ^ 2 * (1 - x / n) ^ 2 := by
    have h1 : p ^ 2 * (1 - x / n) ^ 2 ≤ p := by
      calc p ^ 2 * (1 - x / n) ^ 2 ≤ p ^ 2 * 1 := by
            gcongr; exact pow_le_one₀ ht0.le ht1
        _ ≤ p := by nlinarith [mul_pos hp0 hx, mul_pos hp0 (pow_pos hx 2)]
    nlinarith [mul_pos hp0 hx]
  have hnum : ((n : ℝ) + 1) / n ≤ 2 := by rw [div_le_iff₀ hn]; linarith
  have hpos : 0 < p * x ^ 2 / 2 := by positivity
  rw [div_le_div_iff₀ (hpos.trans_le hden) (by positivity)]
  calc (n + 1) / n * p * x ^ 2 ≤ 2 * p * x ^ 2 := by gcongr
    _ = 4 * (p * x ^ 2 / 2) := by ring
    _ ≤ _ := by gcongr

/-- On `(0, n)`, dropping the term `D` of `scaledIntensity_eq` costs at most `4 / x²`. -/
private theorem abs_scaledIntensity_sub_le {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x)
    (hxn : x < n) : |scaledIntensity n x - 1 / (x * (2 - x / n))| ≤ 4 / x ^ 2 := by
  have hn0 : (0 : ℝ) < n := hx.trans hxn
  have ht0 : 0 ≤ 1 - x / n := by rw [sub_nonneg, div_le_one hn0]; exact hxn.le
  have ht1 : 1 - x / n ≤ 1 := by linarith [div_pos hx hn0]
  have hD0 : 0 ≤ (n + 1) / n * (1 - x / n) ^ n /
      (1 - ((1 - x / n) ^ n) ^ 2 * (1 - x / n) ^ 2) := by
    refine div_nonneg (by positivity) (sub_nonneg.2 ?_)
    rw [← mul_pow, ← pow_succ]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ ht0 ht1)
  have hA : 0 ≤ 1 / (x * (2 - x / n)) := one_div_nonneg.2 (mul_nonneg hx.le (by linarith))
  refine le_trans ?_ (scaled_correction_le hn hx hxn)
  rw [scaledIntensity_eq hn x]
  -- For `A, D ≥ 0` one has `A − D ≤ √(A² − D²) ≤ A`.
  set A := 1 / (x * (2 - x / n))
  set D := (n + 1) / n * (1 - x / n) ^ n / (1 - ((1 - x / n) ^ n) ^ 2 * (1 - x / n) ^ 2)
  have hle : √(A ^ 2 - D ^ 2) ≤ A := Real.sqrt_le_iff.2 ⟨hA, by nlinarith⟩
  have hge : A - D ≤ √(A ^ 2 - D ^ 2) := by
    rcases le_total A D with h | h
    · exact (sub_nonpos.2 h).trans (Real.sqrt_nonneg _)
    · exact Real.le_sqrt_of_sq_le (by nlinarith)
  rw [abs_le]
  constructor <;> linarith

/-! ### The compensated intensity -/

/-- The scaled intensity on `(0, n)`, minus functions with integrals `log (n + 1) / 2` and
`log 2 / 2` that compensate its logarithmic divergence. -/
private def compensated (n : ℕ) (x : ℝ) : ℝ :=
  scaledIntensity n x - 1 / (2 * (x + 1)) - 1 / (2 * (2 * n - x))

private theorem abs_compensated_le {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) (hxn : x < n) :
    |compensated n x| ≤ 10 * (1 + x ^ 2)⁻¹ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← div_eq_mul_inv]
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 := scaledIntensity_nonneg n x
    have h2 := scaledIntensity_le_one n x
    have h3 : 1 / (2 * (x + 1)) ≤ 1 / 2 := by gcongr; linarith
    have h4 : 1 / (2 * (2 * n - x)) ≤ 1 / 2 := by gcongr; linarith
    have h5 : 0 < 1 / (2 * (x + 1)) := by positivity
    have h6 : 0 < 1 / (2 * (2 * n - x)) := one_div_pos.2 (by linarith)
    have h7 : 5 ≤ 10 / (1 + x ^ 2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [compensated, abs_le]
    constructor <;> linarith
  · have hn0 : (n : ℝ) ≠ 0 := by linarith
    have h2n : 0 < 2 * (n : ℝ) - x := by linarith
    -- By partial fractions the main term is compensated up to `1/(2x(x + 1))`.
    have hA : 1 / (x * (2 - x / n)) - 1 / (2 * (x + 1)) - 1 / (2 * (2 * n - x)) =
        1 / (2 * (x * (x + 1))) := by
      have : 2 * (n : ℝ) - x ≠ 0 := h2n.ne'
      rw [show x * (2 - x / n) = x * (2 * n - x) / n by field_simp]
      field_simp
      ring
    have hA' : 1 / (2 * (x * (x + 1))) ≤ 1 / x ^ 2 := by gcongr; nlinarith
    calc |compensated n x|
        = |(scaledIntensity n x - 1 / (x * (2 - x / n))) + 1 / (2 * (x * (x + 1)))| := by
          rw [← hA, compensated]; ring_nf
      _ ≤ 4 / x ^ 2 + 1 / x ^ 2 := (abs_add_le _ _).trans
          (add_le_add (abs_scaledIntensity_sub_le hn hx hxn) (by rwa [abs_of_pos (by positivity)]))
      _ = 5 / x ^ 2 := by ring
      _ ≤ 10 / (1 + x ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private theorem tendsto_scaledIntensity {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ scaledIntensity n x) atTop
      (𝓝 (√(1 / x ^ 2 - 1 / Real.sinh x ^ 2) / 2)) := by
  have h0 : Tendsto (fun n : ℕ ↦ x / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat x
  have h1 : Tendsto (fun n : ℕ ↦ 1 - x / (n : ℝ)) atTop (𝓝 1) := by simpa using h0.const_sub 1
  have h2 : Tendsto (fun n : ℕ ↦ 2 - x / (n : ℝ)) atTop (𝓝 2) := by simpa using h0.const_sub 2
  have hp : Tendsto (fun n : ℕ ↦ (1 - x / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-x))) := by
    simpa [neg_div, ← sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-x)
  have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
  have hE : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hd : 1 - Real.exp (-x) ^ 2 * 1 ^ 2 ≠ 0 := by
    nlinarith [Real.exp_pos (-x)]
  have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).div
    (h2.const_mul x) (by positivity)).pow 2).sub
    (((hr.mul hp).div (((hp.pow 2).mul (h1.pow 2)).const_sub 1) hd).pow 2)
  have hval : √((1 / (x * 2)) ^ 2 -
      (1 * Real.exp (-x) / (1 - Real.exp (-x) ^ 2 * 1 ^ 2)) ^ 2) =
      √(1 / x ^ 2 - 1 / Real.sinh x ^ 2) / 2 := by
    have hs : 1 * Real.exp (-x) / (1 - Real.exp (-x) ^ 2 * 1 ^ 2) = 1 / (2 * Real.sinh x) := by
      have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      have : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.2 hx).ne'
      rw [div_eq_div_iff hd (by positivity), Real.sinh_eq]
      linear_combination h3
    rw [hs, ← Real.sqrt_sq (zero_le_two (α := ℝ)), ← Real.sqrt_div' _ (sq_nonneg _),
      Real.sqrt_sq zero_le_two]
    congr 1
    simp only [div_pow, mul_pow]
    ring
  rw [← hval]
  refine ((Real.continuous_sqrt.tendsto _).comp hlim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (scaledIntensity_eq hn x).symm

private theorem tendsto_compensated {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ compensated n x) atTop
      (𝓝 ((√(1 / x ^ 2 - 1 / Real.sinh x ^ 2) - 1 / (x + 1)) / 2)) := by
  have h : Tendsto (fun n : ℕ ↦ 1 / (2 * (2 * (n : ℝ) - x))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop two_pos ?_)
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have key := ((tendsto_scaledIntensity hx).sub_const (1 / (2 * (x + 1)))).sub h
  rwa [show √(1 / x ^ 2 - 1 / Real.sinh x ^ 2) / 2 - 1 / (2 * (x + 1)) - 0 =
    (√(1 / x ^ 2 - 1 / Real.sinh x ^ 2) - 1 / (x + 1)) / 2 by field_simp; ring] at key

/-- The integrand of `TauCeti.kacConstant` is integrable on `(0, ∞)`: it is bounded near `0`, where
`1/x² − 1/sinh² x → 1/3`, and it is `O(1/x²)` at infinity. -/
theorem integrableOn_kacConstant_integrand :
    IntegrableOn (fun x : ℝ ↦ √(1 / x ^ 2 - 1 / Real.sinh x ^ 2) - 1 / (x + 1)) (Ioi 0) := by
  refine ((integrable_inv_one_add_sq.const_mul 20).integrableOn (s := Ioi 0)).mono'
    (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) ↦ ?_))
  have h := le_of_tendsto (tendsto_compensated hx).abs (by
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop ⌈x⌉₊] with n hn hxn
    exact abs_compensated_le hn hx (Nat.lt_of_ceil_lt hxn))
  rw [abs_div, abs_two, div_le_iff₀ two_pos] at h
  rw [Real.norm_eq_abs]
  linarith

/-! ### Integration -/

/-- The substitution `t = 1 − x/n` and the two compensating integrals. -/
private theorem integral_compensated {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..n, compensated n x =
      Real.pi * (∫ t in (0 : ℝ)..1, kacIntensity n t) - Real.log (n + 1) / 2 - Real.log 2 / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hscaled : ∫ x in (0 : ℝ)..n, scaledIntensity n x =
      Real.pi * ∫ t in (0 : ℝ)..1, kacIntensity n t := by
    simp only [scaledIntensity]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_div (fun t ↦ kacIntensity n t) hn0.ne' 1,
      div_self hn0.ne', sub_self, zero_div, sub_zero, smul_eq_mul]
    field_simp
  have h1 : ∫ x in (0 : ℝ)..n, 1 / (2 * (x + 1)) = Real.log (n + 1) / 2 := by
    simp_rw [one_div, mul_inv, ← one_div (_ + _)]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun x ↦ 1 / x) 1, zero_add,
      integral_one_div_of_pos one_pos (by positivity), div_one]
    ring
  have h2 : ∫ x in (0 : ℝ)..n, 1 / (2 * (2 * n - x)) = Real.log 2 / 2 := by
    simp_rw [one_div, mul_inv, ← one_div (_ - _)]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x ↦ 1 / x) (2 * (n : ℝ)),
      show 2 * (n : ℝ) - n = n by ring, sub_zero,
      integral_one_div_of_pos hn0 (by positivity), mul_div_assoc, div_self hn0.ne', mul_one]
    ring
  have hi : IntervalIntegrable (scaledIntensity n) volume 0 n :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (measurable_scaledIntensity n).aestronglyMeasurable (ae_of_all _ fun x ↦
        (Real.norm_of_nonneg (scaledIntensity_nonneg n x)).trans_le (scaledIntensity_le_one n x))
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ 1 / (2 * (x + 1))) volume 0 n :=
    ContinuousOn.intervalIntegrable_of_Icc hn0.le
      (continuousOn_const.div (by fun_prop) fun x hx ↦ by linarith [hx.1])
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ 1 / (2 * (2 * n - x))) volume 0 n :=
    ContinuousOn.intervalIntegrable_of_Icc hn0.le
      (continuousOn_const.div (by fun_prop) fun x hx ↦ by linarith [hx.2])
  simp only [compensated]
  rw [intervalIntegral.integral_sub (hi.sub hi1) hi2, intervalIntegral.integral_sub hi hi1,
    hscaled, h1, h2]

private theorem tendsto_integral_compensated :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..n, compensated n x) atTop
      (𝓝 ((∫ x in Ioi (0 : ℝ), (√(1 / x ^ 2 - 1 / Real.sinh x ^ 2) - 1 / (x + 1))) / 2)) := by
  have hmeas (n : ℕ) : Measurable (compensated n) := by
    have := measurable_scaledIntensity n
    unfold compensated
    fun_prop
  rw [← integral_div]
  have key := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n : ℕ ↦ (Ioo 0 (n : ℝ)).indicator (compensated n))
    (fun x ↦ 10 * (1 + x ^ 2)⁻¹)
    (fun n ↦ ((hmeas n).indicator measurableSet_Ioo).aestronglyMeasurable)
    (integrable_inv_one_add_sq.const_mul 10).integrableOn
    (fun n ↦ ae_of_all _ fun x ↦ ?_)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) ↦
      (tendsto_compensated hx).congr' ?_))
  · refine key.congr fun n ↦ ?_
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 Ioo_subset_Ioi_self, intervalIntegral.integral_of_le n.cast_nonneg,
      integral_Ioc_eq_integral_Ioo]
  · by_cases hx : x ∈ Ioo 0 (n : ℝ)
    · rw [indicator_of_mem hx, Real.norm_eq_abs]
      exact abs_compensated_le (by exact_mod_cast hx.1.trans hx.2) hx.1 hx.2
    · rw [indicator_of_notMem hx, norm_zero]
      positivity
  · filter_upwards [eventually_gt_atTop ⌈x⌉₊] with n hn
    exact (indicator_of_mem (show x ∈ Ioo 0 (n : ℝ) from ⟨hx, Nat.lt_of_ceil_lt hn⟩) _).symm

/-- **The logarithmic asymptotics of Kac's formula.** The integral `4 ∫₀¹ ρₙ` of Kac's intensity
over the line (`TauCeti.lintegral_kacIntensity`), which by Kac's formula is the mean number of real
zeros of a polynomial of degree `n` with independent standard normal coefficients, differs from
`(2/π) log n` by a quantity tending to `TauCeti.kacConstant`. -/
theorem tendsto_four_mul_integral_kacIntensity_sub_log :
    Tendsto (fun n : ℕ ↦ 4 * (∫ t in (0 : ℝ)..1, kacIntensity n t) -
      2 / Real.pi * Real.log n) atTop (𝓝 kacConstant) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n + 1) - Real.log n) atTop (𝓝 0) :=
    Real.tendsto_log_nat_add_one_sub_log
  have h := ((tendsto_integral_compensated.add_const (Real.log 2 / 2)).add
    (hlog.div_const 2)).const_mul (4 / Real.pi)
  rw [kacConstant_def]
  convert h.congr' ?_ using 2
  · ring
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [integral_compensated hn]
    field_simp
    ring

end TauCeti
