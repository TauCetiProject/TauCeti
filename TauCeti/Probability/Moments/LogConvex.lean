/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Log-convexity of the absolute moments of integer order

For a function `f` with values in a normed group whose moments of orders `n` and `n + 2` are
finite, the Cauchy–Schwarz inequality gives
`(∫ ‖f‖ ^ (n + 1) ∂μ) ^ 2 ≤ (∫ ‖f‖ ^ n ∂μ) * ∫ ‖f‖ ^ (n + 2) ∂μ`. So the ratios of consecutive
absolute moments are monotone in `n`.

## Main results

* `MeasureTheory.sq_integral_norm_pow_succ_le`: the inequality above.
-/

public section

namespace MeasureTheory

/-- **Log-convexity of absolute moments.** If the moments of `‖f‖` of orders `n` and `n + 2` are
finite, then `(∫ ‖f‖ ^ (n + 1)) ^ 2 ≤ (∫ ‖f‖ ^ n) * ∫ ‖f‖ ^ (n + 2)`. -/
theorem sq_integral_norm_pow_succ_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {n : ℕ} (hn : Integrable (fun x ↦ ‖f x‖ ^ n) μ)
    (hn2 : Integrable (fun x ↦ ‖f x‖ ^ (n + 2)) μ) :
    (∫ x, ‖f x‖ ^ (n + 1) ∂μ) ^ 2 ≤ (∫ x, ‖f x‖ ^ n ∂μ) * ∫ x, ‖f x‖ ^ (n + 2) ∂μ := by
  have hsq (k : ℕ) (x : α) : √(‖f x‖ ^ k) ^ 2 = ‖f x‖ ^ k := Real.sq_sqrt (by positivity)
  have hmem {k : ℕ} (hk : Integrable (fun x ↦ ‖f x‖ ^ k) μ) :
      MemLp (fun x ↦ √(‖f x‖ ^ k)) 2 μ :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hk.aestronglyMeasurable)).2 (by simpa [hsq])
  have hmul (x : α) : √(‖f x‖ ^ n) * √(‖f x‖ ^ (n + 2)) = ‖f x‖ ^ (n + 1) := by
    rw [← Real.sqrt_mul (by positivity), ← pow_add, show n + (n + 2) = (n + 1) * 2 by ring,
      pow_mul, Real.sqrt_sq (by positivity)]
  simpa only [hmul, hsq] using TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (hmem hn) (hmem hn2)

end MeasureTheory
