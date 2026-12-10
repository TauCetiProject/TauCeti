/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The logarithmic divergence of `∫∫ (|t - s| + c)⁻¹` over a square

For `c > 0` the kernel `(s, t) ↦ 1 / (|t - s| + c)` on `ℝ × ℝ` is continuous and bounded by
`1 / c`, so it is integrable against every finite measure. Its integral over the square
`[0, L)²` is not `O(L)`: it grows like `L log L`. Precisely,

`(L / 2) log (L / (2c) + 1) ≤ ∫∫_{[0, L)²} 1 / (|t - s| + c) ds dt`.

The row integral at `s ∈ [0, L)` is at least `log ((s + c) / c)`, which comes from integrating
`1 / (s + c - t)` over `t ∈ (0, s]`. The rows with `s ≥ L / 2` then give the bound. Lower
bounds of this shape show that `L²_t` Strichartz-type estimates fail at an endpoint, where a
time-averaged kernel decays only like `|t - s|⁻¹`.

## Main results

* `TauCeti.integrable_one_div_abs_sub_add`: the kernel is integrable against a finite measure.
* `TauCeti.log_le_setIntegral_one_div_abs_sub_add`: the row integral over `[0, L)` at
  `s ∈ [0, L)` is at least `log ((s + c) / c)`.
* `TauCeti.mul_log_le_integral_one_div_abs_sub_add`: the integral over `[0, L)²` is at least
  `(L / 2) log (L / (2c) + 1)`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {c : ℝ}

/-- For `c > 0`, the kernel `(s, t) ↦ 1 / (|t - s| + c)` is continuous. -/
theorem continuous_one_div_abs_sub_add (hc : 0 < c) :
    Continuous fun p : ℝ × ℝ ↦ 1 / (|p.2 - p.1| + c) :=
  continuous_const.div (by fun_prop) fun p ↦ by positivity

/-- For `c > 0`, the kernel `(s, t) ↦ 1 / (|t - s| + c)` is integrable against every finite
measure on `ℝ × ℝ`, being continuous and bounded by `1 / c`. -/
theorem integrable_one_div_abs_sub_add (hc : 0 < c) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] :
    Integrable (fun p : ℝ × ℝ ↦ 1 / (|p.2 - p.1| + c)) μ := by
  refine Integrable.mono' (integrable_const (1 / c))
    (continuous_one_div_abs_sub_add hc).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le hc (le_add_of_nonneg_left (abs_nonneg _))

/-- For `c > 0` and `s ∈ [0, L)`, the integral of `t ↦ 1 / (|t - s| + c)` over `[0, L)` is at
least `log ((s + c) / c)`. -/
theorem log_le_setIntegral_one_div_abs_sub_add (hc : 0 < c) {L s : ℝ} (hs : s ∈ Ico 0 L) :
    Real.log ((s + c) / c) ≤ ∫ t in Ico 0 L, 1 / (|t - s| + c) := by
  have hcont : Continuous fun t : ℝ ↦ 1 / (|t - s| + c) :=
    (continuous_one_div_abs_sub_add hc).comp (continuous_const.prodMk continuous_id)
  calc Real.log ((s + c) / c) = ∫ t in (0 : ℝ)..s, 1 / ((s + c) - t) := by
        rw [intervalIntegral.integral_comp_sub_left (fun x ↦ 1 / x),
          integral_one_div_of_pos (by linarith [hs.1]) (by linarith [hs.1]), sub_zero,
          add_sub_cancel_left]
    _ = ∫ t in Ioc 0 s, 1 / (|t - s| + c) := by
        rw [intervalIntegral.integral_of_le hs.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [abs_of_nonpos (sub_nonpos.2 ht.2), neg_sub, sub_add_eq_add_sub]
    _ ≤ _ := setIntegral_mono_set (hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self)
        (ae_of_all _ fun t ↦ by positivity)
        (Filter.Eventually.of_forall fun t ht ↦ ⟨ht.1.le, ht.2.trans_lt hs.2⟩)

/-- **The logarithmic divergence.** For `c > 0` and `L ≥ 0`,
`∫∫_{[0, L)²} 1 / (|t - s| + c) ≥ (L / 2) log (L / (2c) + 1)`. -/
theorem mul_log_le_integral_one_div_abs_sub_add (hc : 0 < c) {L : ℝ} (hL : 0 ≤ L) :
    L / 2 * Real.log (L / (2 * c) + 1) ≤ ∫ p, 1 / (|p.2 - p.1| + c) ∂
      ((volume.restrict (Ico 0 L)).prod (volume.restrict (Ico 0 L))) := by
  have hf : Integrable (fun p : ℝ × ℝ ↦ 1 / (|p.2 - p.1| + c))
      ((volume.restrict (Ico 0 L)).prod (volume.restrict (Ico 0 L))) :=
    integrable_one_div_abs_sub_add hc
  have hin : IntegrableOn (fun s ↦ ∫ t in Ico 0 L, 1 / (|t - s| + c)) (Ico 0 L) :=
    hf.integral_prod_left
  have hlog : Real.log (L / (2 * c) + 1) = Real.log ((L / 2 + c) / c) := by
    rw [add_div, div_self hc.ne', div_div]
  rw [integral_prod _ hf]
  calc L / 2 * Real.log (L / (2 * c) + 1) = ∫ _ in Ico (L / 2) L, Real.log ((L / 2 + c) / c) := by
        rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul, hlog]
        ring
    _ ≤ ∫ s in Ico (L / 2) L, ∫ t in Ico 0 L, 1 / (|t - s| + c) :=
        setIntegral_mono_on (integrableOn_const (by simp) (by simp))
          (hin.mono_set (Ico_subset_Ico_left (by linarith))) measurableSet_Ico
          fun s hs ↦ (Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_right (by linarith [hs.1]) hc.le)).trans
            (log_le_setIntegral_one_div_abs_sub_add hc ⟨by linarith [hs.1], hs.2⟩)
    _ ≤ _ := setIntegral_mono_set hin
        (ae_of_all _ fun s ↦ integral_nonneg fun t ↦ by positivity)
        (Filter.Eventually.of_forall (Ico_subset_Ico_left (by linarith)))

end TauCeti
