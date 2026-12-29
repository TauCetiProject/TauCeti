/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation
import TauCeti.Analysis.SpecialFunctions.RingChoose
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.RingTheory.Binomial

/-!
# The inverse factorial series of the exponential integral

For `Re z > 0` the exponential integral has the convergent expansion (DLMF 6.10.1)

`E₁(z) = e^{−z} ∑ₖ cₖ k! / (z (z + 1) ⋯ (z + k))`,

where `c₀ = 1` and `cₖ = −∑_{j < k} cⱼ/(k − j)` (DLMF 6.10.3), so that
`c₁, c₂, c₃, c₄ = −1, 1/2, −1/3, 1/6` (DLMF 6.10.2). In contrast to the divergent expansion of
`E₁` in powers of `1/z`, the series converges absolutely in the whole open half-plane.

The proof rests on the integral `cₖ = ∫₀^∞ e^{−s} (−s)ₖ/k! ds`, where `(−s)ₖ/k!` is
`(−1)ᵏ (s choose k)`. The derivative of the binomial coefficient in `s` turns an integration by
parts into the recurrence 6.10.3, and `|s choose k| ≤ s 2^s/k` with `2 < e` gives `cₖ = O(1/k)`.
Summing `(−s)ₖ/(z)ₖ₊₁` over `k` by Gauss's theorem gives `1/(z + s)`, and
`∫₀^∞ e^{−s}/(z + s) ds = e^z E₁(z)` is DLMF 6.2.2.

## Main definitions

* `TauCeti.expIntegralFactorialCoeff`: the rational coefficients `cₖ`.

## Main results

* `TauCeti.expIntegralFactorialCoeff_of_ne_zero`: the recurrence DLMF 6.10.3.
* `TauCeti.expIntegralFactorialCoeff_eq_integral`: `cₖ = ∫₀^∞ e^{−s} (−1)ᵏ (s choose k) ds`.
* `TauCeti.abs_expIntegralFactorialCoeff_le`: `|cₖ| ≤ 1/((1 − ln 2)² k)` for `k ≥ 1`.
* `TauCeti.hasSum_exp_mul_expIntegralE_one`: DLMF 6.10.1, as a convergent sum for `e^z E₁(z)`.

## References

* NIST *Digital Library of Mathematical Functions*, §6.10(i), <https://dlmf.nist.gov/6.10.i>.
-/

public section

noncomputable section

open Asymptotics Complex Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace TauCeti

/-- The coefficients `cₖ` of the inverse factorial series of `E₁` (DLMF 6.10.3): `c₀ = 1` and
`cₖ = −∑_{j < k} cⱼ/(k − j)` for `k ≥ 1`. -/
def expIntegralFactorialCoeff : ℕ → ℚ
  | 0 => 1
  | k + 1 => -∑ j : Fin (k + 1), expIntegralFactorialCoeff j / ((k + 1 : ℕ) - (j : ℕ))

@[simp]
theorem expIntegralFactorialCoeff_zero : expIntegralFactorialCoeff 0 = 1 := by
  rw [expIntegralFactorialCoeff]

/-- **DLMF 6.10.3**: `cₖ = −∑_{j < k} cⱼ/(k − j)` for `k ≥ 1`. -/
theorem expIntegralFactorialCoeff_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    expIntegralFactorialCoeff k =
      -∑ j ∈ range k, expIntegralFactorialCoeff j / ((k : ℚ) - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [expIntegralFactorialCoeff,
    Fin.sum_univ_eq_sum_range fun j ↦ expIntegralFactorialCoeff j / (((k + 1 : ℕ) : ℚ) - j)]

/-- DLMF 6.10.2: `c₁ = −1`. -/
@[simp]
theorem expIntegralFactorialCoeff_one : expIntegralFactorialCoeff 1 = -1 := by
  simp [expIntegralFactorialCoeff_of_ne_zero one_ne_zero]

/-- DLMF 6.10.2: `c₂ = 1/2`. -/
@[simp]
theorem expIntegralFactorialCoeff_two : expIntegralFactorialCoeff 2 = 1 / 2 := by
  rw [expIntegralFactorialCoeff_of_ne_zero two_ne_zero]
  norm_num [sum_range_succ]

/-- DLMF 6.10.2: `c₃ = −1/3`. -/
@[simp]
theorem expIntegralFactorialCoeff_three : expIntegralFactorialCoeff 3 = -1 / 3 := by
  rw [expIntegralFactorialCoeff_of_ne_zero three_ne_zero]
  norm_num [sum_range_succ]

/-- DLMF 6.10.2: `c₄ = 1/6`. -/
@[simp]
theorem expIntegralFactorialCoeff_four : expIntegralFactorialCoeff 4 = 1 / 6 := by
  rw [expIntegralFactorialCoeff_of_ne_zero four_ne_zero]
  norm_num [sum_range_succ]

/-- `0 < 1 − ln 2`: the exponential `e^{−s}` dominates `2^s`. -/
private theorem one_sub_log_two_pos : 0 < 1 - Real.log 2 :=
  sub_pos.2 (Real.log_two_lt_d9.trans (by norm_num))

/-- `e^{−s} |s choose (k + 1)| ≤ s e^{−(1 − ln 2)s}/(k + 1)` for `s ≥ 0`. -/
private theorem exp_neg_mul_abs_ringChoose_succ_le {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    Real.exp (-s) * |Ring.choose s (k + 1)| ≤
      s ^ 1 * Real.exp (-((1 - Real.log 2) * s)) / (k + 1) := by
  have he : Real.exp (-((1 - Real.log 2) * s)) = Real.exp (-s) * 2 ^ s := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
    ring_nf
  rw [he, pow_one]
  calc _ ≤ Real.exp (-s) * (s * 2 ^ s / (k + 1)) := by
        gcongr
        exact abs_ringChoose_succ_le hs k
    _ = _ := by ring

/-- `s ↦ e^{−s} (s choose k)` is integrable on `(0, ∞)`. -/
private theorem integrableOn_exp_neg_mul_ringChoose (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * Ring.choose s k) (Ioi 0) := by
  cases k with
  | zero => simpa using integrableOn_exp_neg_Ioi 0
  | succ k =>
    refine ((integrableOn_pow_mul_exp_neg_mul_Ioi 1 one_sub_log_two_pos).div_const
      ((k : ℝ) + 1)).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp continuous_neg).mul
        (differentiable_ringChoose (𝕜 := ℝ) (k + 1)).continuous).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
      exact exp_neg_mul_abs_ringChoose_succ_le (le_of_lt hs) k

/-- `∫₀^∞ e^{−s} |s choose (k + 1)| ds ≤ 1/((1 − ln 2)² (k + 1))`. -/
private theorem integral_exp_neg_mul_abs_ringChoose_succ_le (k : ℕ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-s) * |Ring.choose s (k + 1)| ≤
      ((1 - Real.log 2) ^ 2 * (k + 1))⁻¹ := by
  have hint := (integrableOn_pow_mul_exp_neg_mul_Ioi 1 one_sub_log_two_pos).div_const ((k : ℝ) + 1)
  calc _ ≤ ∫ s in Ioi (0 : ℝ), s ^ 1 * Real.exp (-((1 - Real.log 2) * s)) / (k + 1) := by
        refine setIntegral_mono_on ?_ hint measurableSet_Ioi
          fun s hs ↦ exp_neg_mul_abs_ringChoose_succ_le (le_of_lt hs) k
        simpa [abs_mul, IntegrableOn] using (integrableOn_exp_neg_mul_ringChoose (k + 1)).abs
    _ = _ := by
        rw [integral_div, integral_pow_mul_exp_neg_mul_Ioi 1 one_sub_log_two_pos]
        simp [div_eq_mul_inv, mul_comm]

/-- Integration by parts: `∫₀^∞ e^{−s} (s choose k) ds` for `k ≥ 1` in terms of the same integrals
with smaller lower index. -/
private theorem integral_exp_neg_mul_ringChoose {k : ℕ} (hk : k ≠ 0) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-s) * Ring.choose s k =
      ∑ j ∈ range k, (-1) ^ (k - j - 1) / ((k : ℝ) - j) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-s) * Ring.choose s j := by
  have hterm (j : ℕ) := (integrableOn_exp_neg_mul_ringChoose j).const_mul
    ((-1) ^ (k - j - 1) / ((k : ℝ) - j))
  have hswap (s : ℝ) : Real.exp (-s) *
      (∑ j ∈ range k, (-1) ^ (k - j - 1) / ((k : ℝ) - j) * Ring.choose s j) =
      ∑ j ∈ range k, (-1) ^ (k - j - 1) / ((k : ℝ) - j) * (Real.exp (-s) * Ring.choose s j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hsum := integrable_finsetSum (range k) fun j _ ↦ hterm j
  have hderiv (s : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * Ring.choose s k)
      ((∑ j ∈ range k, (-1) ^ (k - j - 1) / ((k : ℝ) - j) * (Real.exp (-s) * Ring.choose s j)) -
        Real.exp (-s) * Ring.choose s k) s := by
    refine ((hasDerivAt_neg s).exp.mul (hasDerivAt_ringChoose s k)).congr_deriv ?_
    rw [hswap]
    ring
  have hint := integrableOn_exp_neg_mul_ringChoose k
  -- The function and its derivative are integrable, so it tends to `0` at `∞`; it vanishes at `0`.
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ ↦ hderiv s) (hsum.sub hint)
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun s _ ↦ hderiv s) (hsum.sub hint) hint)
  rw [integral_sub hsum hint, integral_finsetSum _ fun j _ ↦ hterm j] at h
  simp_rw [integral_const_mul] at h
  rw [Ring.choose_zero_pos ℝ (Nat.pos_of_ne_zero hk), mul_zero, sub_zero] at h
  linarith

/-- **An integral for the coefficients of the inverse factorial series**:
`cₖ = ∫₀^∞ e^{−s} (−1)ᵏ (s choose k) ds`, where `(−1)ᵏ (s choose k) = (−s)ₖ/k!`. -/
theorem expIntegralFactorialCoeff_eq_integral (k : ℕ) :
    (expIntegralFactorialCoeff k : ℝ) =
      ∫ s in Ioi (0 : ℝ), Real.exp (-s) * ((-1) ^ k * Ring.choose s k) := by
  simp_rw [mul_left_comm _ ((-1 : ℝ) ^ k), integral_const_mul]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [integral_exp_Iic_zero]
    rw [expIntegralFactorialCoeff_of_ne_zero hk, integral_exp_neg_mul_ringChoose hk, mul_sum]
    push_cast
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
    rw [ih j (Finset.mem_range.1 hj), show j + m + 1 - j - 1 = m by omega]
    have hsign : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    rw [pow_succ, pow_add]
    linear_combination ((-1 : ℝ) ^ j *
      (∫ s in Ioi (0 : ℝ), Real.exp (-s) * Ring.choose s j) / (((j + m + 1 : ℕ) : ℝ) - j)) * hsign

/-- The coefficients of the inverse factorial series are `O(1/k)`: `|cₖ| ≤ 1/((1 − ln 2)² k)` for
`k ≥ 1`. -/
theorem abs_expIntegralFactorialCoeff_le {k : ℕ} (hk : k ≠ 0) :
    |(expIntegralFactorialCoeff k : ℝ)| ≤ ((1 - Real.log 2) ^ 2 * k)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [expIntegralFactorialCoeff_eq_integral, ← Real.norm_eq_abs, Nat.succ_eq_add_one,
    Nat.cast_add_one]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa [abs_mul] using integral_exp_neg_mul_abs_ringChoose_succ_le k

/-- `(−s)ₖ = k! (−1)ᵏ (s choose k)` for real `s`, in `ℂ`. -/
private theorem ascPochhammer_eval_neg_ofReal (s : ℝ) (k : ℕ) :
    (ascPochhammer ℂ k).eval (-(s : ℂ)) = k ! * (((-1) ^ k * Ring.choose s k : ℝ) : ℂ) := by
  have h : (((-1) ^ k * Ring.choose s k : ℝ) : ℂ) = Ring.multichoose (-(s : ℂ)) k := by
    have hc : ((Ring.choose s k : ℝ) : ℂ) = Ring.choose (- -(s : ℂ)) k := by
      simpa using Ring.map_choose ofRealHom s k
    rw [ofReal_mul, hc, Ring.choose_neg', Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul]
    push_cast
    rw [← mul_assoc, ← mul_pow]
    simp
  rw [h, TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]

/-- The terms of the inverse factorial series, with the modulus under the integral sign, are
`O(k^{−1 − Re z})`, hence summable. -/
private theorem summable_norm_factorial_div_mul_integral {z : ℂ} (hz : 0 < z.re) :
    Summable fun k : ℕ ↦ ‖(k ! : ℂ) / (ascPochhammer ℂ (k + 1)).eval z‖ *
      ∫ s in Ioi (0 : ℝ), Real.exp (-s) * |Ring.choose s k| := by
  have hA : (fun k : ℕ ↦ ‖(k ! : ℂ) / (ascPochhammer ℂ (k + 1)).eval z‖) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-z.re) := by
    refine ((isEquivalent_factorial_div_ascPochhammer_eval_succ
      (ne_neg_natCast_of_re_pos hz)).isBigO.trans (isBigO_const_mul_self _ _ _)).norm_left.trans ?_
    refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [norm_inv, norm_natCast_cpow_of_pos hk, Real.rpow_neg (Nat.cast_nonneg k)]
  have hI : (fun k : ℕ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-s) * |Ring.choose s k|) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-1 : ℝ) := by
    refine IsBigO.of_bound ((1 - Real.log 2) ^ 2)⁻¹ ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Real.norm_of_nonneg (integral_nonneg fun s ↦ by positivity), Real.rpow_neg_one, norm_inv,
      Real.norm_natCast, ← mul_inv, Nat.succ_eq_add_one, Nat.cast_add_one]
    exact integral_exp_neg_mul_abs_ringChoose_succ_le k
  refine summable_of_isBigO_nat (Real.summable_nat_rpow.2 (show -z.re + -1 < -1 by linarith))
    ((hA.mul hI).congr' .rfl ?_)
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.rpow_add (Nat.cast_pos.2 hk)]

/-- **DLMF 6.10.1**: for `Re z > 0`,
`e^z E₁(z) = ∑ₖ cₖ k!/(z (z + 1) ⋯ (z + k))`, an absolutely convergent series. -/
theorem hasSum_exp_mul_expIntegralE_one {z : ℂ} (hz : 0 < z.re) :
    HasSum (fun k : ℕ ↦ (expIntegralFactorialCoeff k : ℂ) *
      (k ! / (ascPochhammer ℂ (k + 1)).eval z)) (cexp z * expIntegralE 1 z) := by
  have hz' : ∀ m : ℕ, z ≠ -m := ne_neg_natCast_of_re_pos hz
  set A : ℕ → ℂ := fun k ↦ k ! / (ascPochhammer ℂ (k + 1)).eval z with hA
  set F : ℕ → ℝ → ℂ := fun k s ↦ A k * ((Real.exp (-s) * ((-1) ^ k * Ring.choose s k) : ℝ) : ℂ)
    with hF
  have hint (k : ℕ) : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * ((-1) ^ k * Ring.choose s k))
      (Ioi 0) := by
    simpa only [IntegrableOn, mul_left_comm] using
      (integrableOn_exp_neg_mul_ringChoose k).const_mul ((-1) ^ k)
  have hFint (k : ℕ) : Integrable (F k) (volume.restrict (Ioi 0)) := (hint k).ofReal.const_mul _
  have hFval (k : ℕ) : ∫ s in Ioi (0 : ℝ), F k s = (expIntegralFactorialCoeff k : ℂ) * A k := by
    rw [integral_const_mul, integral_complex_ofReal, ← expIntegralFactorialCoeff_eq_integral,
      ofReal_ratCast, mul_comm]
  have hFsum : Summable fun k ↦ ∫ s in Ioi (0 : ℝ), ‖F k s‖ := by
    have hnorm (k : ℕ) : ∫ s in Ioi (0 : ℝ), ‖F k s‖ =
        ‖A k‖ * ∫ s in Ioi (0 : ℝ), Real.exp (-s) * |Ring.choose s k| := by
      simp only [hF, norm_mul, norm_real, integral_const_mul, Real.norm_eq_abs, Real.abs_exp,
        abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simp_rw [hnorm]
    exact summable_norm_factorial_div_mul_integral hz
  -- Under the integral sign the series sums to `e^{−s}/(z + s)`.
  have hpt : ∀ s ∈ Ioi (0 : ℝ), HasSum (fun k ↦ F k s) (cexp (-(s : ℂ)) / (s + z)) := by
    intro s hs
    have h := (hasSum_ascPochhammer_div_ascPochhammer_succ (x := -(s : ℂ)) hz'
      (by simpa using (neg_neg_of_pos hs).trans hz)).mul_left (cexp (-(s : ℂ)))
    rw [sub_neg_eq_add, mul_one_div, add_comm z] at h
    refine h.congr_fun fun k ↦ ?_
    rw [ascPochhammer_eval_neg_ofReal]
    simp only [hF, hA]
    push_cast
    ring
  have h := hasSum_integral_of_summable_integral_norm hFint hFsum
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ (hpt s hs).tsum_eq] at h
  rw [expIntegralE_one_eq_exp_neg_mul_integral, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul]
  simpa only [hFval] using h

/-- **DLMF 6.10.1**: `E₁(z) = e^{−z} ∑ₖ cₖ k!/(z (z + 1) ⋯ (z + k))` for `Re z > 0`. -/
theorem expIntegralE_one_eq_exp_neg_mul_tsum {z : ℂ} (hz : 0 < z.re) :
    expIntegralE 1 z = cexp (-z) * ∑' k : ℕ, (expIntegralFactorialCoeff k : ℂ) *
      (k ! / (ascPochhammer ℂ (k + 1)).eval z) := by
  rw [(hasSum_exp_mul_expIntegralE_one hz).tsum_eq, ← mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul]

end TauCeti
