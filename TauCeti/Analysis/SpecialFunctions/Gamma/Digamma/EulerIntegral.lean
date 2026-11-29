/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Integrals.EulerKernel

/-!
# Euler's integral representation of real digamma

For every `0 < a`, the Euler digamma kernel `(w ^ (a - 1) - 1) / (1 - w)` is interval
integrable on `[0, 1]` and satisfies
`∫ w in (0 : ℝ)..1, (w ^ (a - 1) - 1) / (1 - w) = digamma 1 - digamma a` (DLMF 5.9.16),
proved by dominated convergence from Gauss' series for `digamma`.

## Main results

* `Real.integral_rpow_sub_one_div_one_sub`: Euler's integral representation
  `∫ w in (0 : ℝ)..1, (w ^ (a - 1) - 1) / (1 - w) = digamma 1 - digamma a`.
* `Real.tendsto_integral_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow`: the regularized
  Euler-kernel limit as `x → 0⁺` for `0 < a ≤ 1`.

## References

* [NIST DLMF, equation 5.9.16](https://dlmf.nist.gov/5.9.E16).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-- **Euler's integral representation of real digamma** (DLMF 5.9.16): for every `0 < a`,
`∫ w in (0 : ℝ)..1, (w ^ (a - 1) - 1) / (1 - w) = digamma 1 - digamma a`
(equivalently `-eulerMascheroniConstant - digamma a`). -/
theorem integral_rpow_sub_one_div_one_sub {a : ℝ} (ha : 0 < a) :
    ∫ w in (0 : ℝ)..1, (w ^ (a - 1) - 1) / (1 - w) = digamma 1 - digamma a := by
  let F : ℕ → ℝ → ℝ := fun k w ↦ w ^ ((k : ℝ) + a - 1) - w ^ k
  have hF_eq {w : ℝ} (hw : 0 < w) (k : ℕ) : F k w = (w ^ (a - 1) - 1) * w ^ k := by
    dsimp [F]
    rw [sub_mul, one_mul, (by ring : (k : ℝ) + a - 1 = (a - 1) + k), rpow_add hw, rpow_natCast]
  have hdom : IntervalIntegrable (fun w : ℝ ↦ ∑' k : ℕ, |w ^ (a - 1) - 1| * w ^ k)
      volume 0 1 := by
    refine (intervalIntegrable_rpow_sub_one_div_one_sub ha).abs.congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ)),
      ae_restrict_mem measurableSet_uIoc] with w hw1 hw
    rw [uIoc_of_le zero_le_one] at hw
    have hw1' : w < 1 := lt_of_le_of_ne hw.2 hw1
    rw [tsum_mul_left, tsum_geometric_of_lt_one hw.1.le hw1',
      ← abs_of_pos (inv_pos.mpr (sub_pos.mpr hw1')), ← abs_mul, div_eq_mul_inv]
  have hdct := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := 1) (F := F) (bound := fun k w ↦ |w ^ (a - 1) - 1| * w ^ k)
    (fun k ↦ (intervalIntegrable_iff.mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith [k.cast_nonneg (α := ℝ)])).sub
        ((continuous_pow k).intervalIntegrable 0 1))).aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun w hw ↦ by
      rw [uIoc_of_le zero_le_one] at hw
      rw [hF_eq hw.1 k, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hw.1.le k)])
    (by filter_upwards [Measure.ae_ne volume (1 : ℝ)] with w hw1 hw
        rw [uIoc_of_le zero_le_one] at hw
        exact (hasSum_geometric_of_lt_one hw.1.le (lt_of_le_of_ne hw.2 hw1)).summable.mul_left _)
    hdom (by
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with w hw1 hw
      rw [uIoc_of_le zero_le_one] at hw
      exact (div_eq_mul_inv (w ^ (a - 1) - 1) (1 - w) ▸
        ((hasSum_geometric_of_lt_one hw.1.le
          (lt_of_le_of_ne hw.2 hw1)).mul_left _).congr_fun fun k ↦ hF_eq hw.1 k))
  have hterm (k : ℕ) : ∫ w in (0 : ℝ)..1, F k w = 1 / ((k : ℝ) + a) - 1 / ((k : ℝ) + 1) := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    have hsub := intervalIntegral.integral_sub
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (k : ℝ) + a - 1))
      ((continuous_pow k).intervalIntegrable 0 1)
    simp only [F]
    rw [hsub, show (fun w : ℝ ↦ w ^ k) = fun w ↦ w ^ (k : ℝ) by ext; rw [rpow_natCast],
      integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
    simp only [one_rpow, sub_add_cancel, zero_rpow (by linarith : (k : ℝ) + a ≠ 0),
      zero_rpow (by linarith : (k : ℝ) + 1 ≠ 0), sub_zero, one_div]
  have hgauss : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + a) - 1 / ((k : ℝ) + 1))
      (digamma 1 - digamma a) := by
    rw [← show -∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (a + n)) = digamma 1 - digamma a from by
      rw [digamma_eq_gaussSeries (x := a) fun m ↦ by linarith [m.cast_nonneg (α := ℝ)],
        digamma_one]; ring]
    exact (summable_gaussSeries a).hasSum.neg.congr_fun fun k ↦ by rw [neg_sub, add_comm a]
  exact (hdct.congr_fun fun k ↦ (hterm k).symm).unique hgauss

/-- Regularized Euler-kernel limit: for `0 < a ≤ 1`, as `x → 0⁺`,
`∫ s in (0 : ℝ)..1, ((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a)`
converges to `digamma 1 - digamma a`. -/
theorem tendsto_integral_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) :
    Tendsto (fun x ↦ ∫ s in (0 : ℝ)..1,
      ((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a))
      (𝓝[>] 0) (𝓝 (digamma 1 - digamma a)) := by
  have hb_int : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (a - 1)) volume 0 1 := by
    simpa using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < a - 1)).comp_sub_left 1).symm
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[>] (0 : ℝ))
    (F := fun x s ↦ ((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a))
    (f := fun s ↦ ((1 - s) ^ (a - 1) - 1) / s) (fun s ↦ (1 - s) ^ (a - 1)) ?_ ?_ hb_int ?_
  · have h := intervalIntegral.integral_comp_sub_left
      (fun w ↦ (w ^ (a - 1) - 1) / (1 - w)) 1 (a := 0) (b := 1)
    simp only [sub_self, sub_zero, sub_sub_cancel] at h
    rwa [h.trans (integral_rpow_sub_one_div_one_sub ha₀)] at hdct
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact (intervalIntegrable_iff.mp
      (TauCeti.intervalIntegrable_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow
        ha₀ ha₀ hx.1 (-a))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s hs1 hs
    rw [uIoc_of_le zero_le_one] at hs
    simpa only [Real.norm_eq_abs] using
      abs_one_sub_rpow_sub_one_mul_rpow_mul_add_mul_rpow_le ha₀ ha₁ hx.1.le
        hs.1 (lt_of_le_of_ne hs.2 hs1)
  · refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hlim : Tendsto
        (fun x : ℝ ↦ ((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (x + (1 - x) * s) ^ (-a))
        (𝓝[>] 0) (𝓝 (((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (0 + (1 - 0) * s) ^ (-a))) :=
      ((continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop)
        (Or.inl (by simp [hs.1.ne'])))).continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
    rwa [(by rw [zero_add, sub_zero, one_mul, mul_assoc, ← rpow_add hs.1,
        (by ring : a - 1 + -a = -1), rpow_neg_one, div_eq_mul_inv] :
      ((1 - s) ^ (a - 1) - 1) * s ^ (a - 1) * (0 + (1 - 0) * s) ^ (-a) =
        ((1 - s) ^ (a - 1) - 1) / s)] at hlim

end Real
