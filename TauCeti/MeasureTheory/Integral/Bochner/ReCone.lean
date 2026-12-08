/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Measures of level sets of functions in a cone around the positive reals

Let `f : α → ℂ` and `G : α → ℝ` be integrable, and suppose that `f` lies in the cone
`‖f s‖ ≤ k Re (f s) + c G s` for a constant `k ≥ 0`, up to the error `c G`. Integrating gives
`∫ ‖f‖ ≤ k ‖∫ f‖ + c ∫ G`, and Markov's inequality bounds the measure of a set `A` on which
`a ≤ ‖f‖` by `a ν(A) ≤ ∫ ‖f‖`. So the modulus of the integral of `f` controls, up to the error,
the measure of any set on which `f` is bounded away from `0`.

## Main results

* `MeasureTheory.mul_measureReal_le_mul_norm_integral_add`: if `0 ≤ k`, `‖f‖ ≤ k Re f + c G`
  and `a ≤ ‖f‖` on `A`, then `a ν(A) ≤ k ‖∫ f‖ + c ∫ G`.

## Provenance

Adapted from `New.DiscreteSeries.measureReal_div_four_le` in
`src/New/Appendix/DiscreteSeries/Periods.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean), which takes `k = 2`, `a = 1 / 4` and a
specific error term.
-/

public section

namespace MeasureTheory

/-- Let `f : α → ℂ` and `G : α → ℝ` be integrable with `‖f s‖ ≤ k Re (f s) + c G s` everywhere
for some `k ≥ 0`, and let `a ≤ ‖f s‖` for `s ∈ A`. Then `a ν(A) ≤ k ‖∫ f‖ + c ∫ G`. -/
theorem mul_measureReal_le_mul_norm_integral_add {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℂ} {G : α → ℝ} {a c k : ℝ} {A : Set α} (hf : Integrable f ν)
    (hG : Integrable G ν) (hk : 0 ≤ k) (h_le : ∀ s, ‖f s‖ ≤ k * (f s).re + c * G s)
    (hA : ∀ s ∈ A, a ≤ ‖f s‖) :
    a * ν.real A ≤ k * ‖∫ s, f s ∂ν‖ + c * ∫ s, G s ∂ν := by
  -- `Integrable.re` and `integral_re` are stated with `RCLike.re`, which is `Complex.re` on `ℂ`.
  have h_re : Integrable (fun s ↦ (f s).re) ν := by
    simpa only [RCLike.re_to_complex] using hf.re
  have h_integral_re : ∫ s, (f s).re ∂ν = (∫ s, f s ∂ν).re := by
    simpa only [RCLike.re_to_complex] using integral_re hf
  have h_norm : ∫ s, ‖f s‖ ∂ν ≤ k * ‖∫ s, f s ∂ν‖ + c * ∫ s, G s ∂ν :=
    calc ∫ s, ‖f s‖ ∂ν ≤ ∫ s, k * (f s).re + c * G s ∂ν :=
          integral_mono hf.norm ((h_re.const_mul k).add (hG.const_mul c)) h_le
      _ = k * (∫ s, f s ∂ν).re + c * ∫ s, G s ∂ν := by
          rw [integral_add (h_re.const_mul k) (hG.const_mul c), integral_const_mul,
            integral_const_mul, h_integral_re]
      _ ≤ k * ‖∫ s, f s ∂ν‖ + c * ∫ s, G s ∂ν := by
          gcongr
          exact Complex.re_le_norm _
  refine le_trans ?_ h_norm
  rcases le_or_gt a 0 with ha | ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha measureReal_nonneg).trans
      (integral_nonneg fun s ↦ norm_nonneg _)
  calc a * ν.real A ≤ a * ν.real {s | a ≤ ‖f s‖} := by
        gcongr
        exacts [(hf.measure_norm_ge_lt_top ha).ne, hA]
    _ ≤ ∫ s, ‖f s‖ ∂ν :=
        mul_meas_ge_le_integral_of_nonneg (.of_forall fun s ↦ norm_nonneg _) hf.norm a

end MeasureTheory
